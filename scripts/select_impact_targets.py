#!/usr/bin/env python3
"""
Select highest-impact unsolved open-access mathematical biomedical problems from live bioproblems.org D1
across user priority domains (drug discovery, AI drug discovery, neuroscience, Alzheimer's/dementia,
stem cells, hair follicle stem cells, dermatology/atopic dermatitis/psoriasis) using real NIH iCite
RCR / citation_count / clinical-citation metrics + NCBI PMC / arXiv open-access availability.
"""
from __future__ import annotations

import argparse
import glob
import json
import math
import re
import time
import urllib.parse
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BASE_API = "https://bioproblems.org/api/problems"
HDR = {"User-Agent": "BioProblemsImpactSelector/1.0 (mailto:admin@bioproblems.org)"}

DOMAIN_QUERIES = [
    ("dementia_alz", "Alzheimer mathematical model"),
    ("dementia_alz", "Alzheimer differential equation"),
    ("dementia_alz", "Alzheimer tau amyloid bifurcation"),
    ("dementia_alz", "Alzheimer compartmental kinetic model"),
    ("dementia_alz", "dementia neurodegeneration mathematical"),
    ("dementia_alz", "Parkinson alpha-synuclein mathematical"),
    ("dementia_alz", "amyloid aggregation kinetic differential"),
    ("drug_pharma", "pharmacokinetic pharmacodynamic stability"),
    ("drug_pharma", "pharmacokinetic mathematical"),
    ("drug_pharma", "drug resistance mathematical model"),
    ("drug_pharma", "drug resistance bifurcation"),
    ("drug_pharma", "drug combination synergy optimal control"),
    ("drug_pharma", "CAR-T pharmacokinetic mathematical model"),
    ("drug_pharma", "chemotherapy optimal control bifurcation"),
    ("drug_pharma", "antibiotic resistance differential equation"),
    ("drug_pharma", "receptor ligand kinetics bifurcation"),
    ("drug_pharma", "tumor immune mathematical model bifurcation"),
    ("drug_pharma", "cancer therapy optimal control ODE"),
    ("drug_pharma", "pharmacodynamic Hill equation stability"),
    ("drug_pharma", "immunotherapy mathematical model equilibrium"),
    ("ai_drug", "protein ligand binding affinity"),
    ("ai_drug", "binding affinity neural"),
    ("ai_drug", "molecular docking diffusion graph neural"),
    ("ai_drug", "drug target interaction physics-informed"),
    ("ai_drug", "drug synergy graph neural network"),
    ("ai_drug", "drug discovery graph neural equation"),
    ("ai_drug", "molecular generation diffusion score"),
    ("neuroscience", "neural dynamics bifurcation"),
    ("neuroscience", "brain criticality phase transition"),
    ("neuroscience", "epilepsy seizure bifurcation"),
    ("neuroscience", "synaptic plasticity Wilson Cowan Hodgkin"),
    ("neuroscience", "FitzHugh Nagumo bifurcation"),
    ("neuroscience", "neural field differential equation"),
    ("neuroscience", "Kuramoto neural synchronization stability"),
    ("stem_cell", "stem cell niche mathematical model"),
    ("stem_cell", "stem cell differentiation bifurcation"),
    ("stem_cell", "stem cell differential equation"),
    ("stem_cell", "hematopoietic stem cell kinetics"),
    ("stem_cell", "hematopoietic stem cell mathematical"),
    ("stem_cell", "organoid morphogenesis mathematical"),
    ("stem_cell", "crypt stem cell mathematical model"),
    ("hair_follicle", "hair follicle mathematical"),
    ("hair_follicle", "hair follicle stem cell model"),
    ("hair_follicle", "hair follicle cycle oscillator"),
    ("hair_follicle", "hair follicle reaction diffusion"),
    ("hair_follicle", "hair follicle Turing pattern"),
    ("skin_derm", "atopic dermatitis mathematical model"),
    ("skin_derm", "atopic dermatitis model"),
    ("skin_derm", "psoriasis mathematical"),
    ("skin_derm", "psoriasis optimal control"),
    ("skin_derm", "epidermal homeostasis stemness keratinocyte"),
    ("skin_derm", "keratinocyte mathematical model"),
    ("skin_derm", "psoriasis cytokine model"),
    ("skin_derm", "skin barrier mathematical model"),
]

STRONG_MATH_KWS = (
    "mathematical", "bifurcation", "differential", "equation", "stability",
    "optimal control", "stochastic", "compartmental", "pharmacokinetic",
    "pharmacodynamic", "laplacian", "hamiltonian", "markov", "reaction-diffusion",
    "reaction diffusion", "oscillator", "mean-field", "graph neural", "turing",
    "lyapunov", "hopf", "multistability", "equilibrium", "dynamical", "kinetics",
    "fokker-planck", "ode", "pde", "dde", "wilson-cowan", "fitzhugh", "hodgkin",
    "tsodyks", "kuramoto", "delay", "asymptotic", "phase transition", "criticality",
)
MATH_KWS = STRONG_MATH_KWS + (
    "model", "optimal", "optimality", "kinetic", "dynamics", "critical",
    "transition", "feedback", "propagation", "control", "synergy",
    "physics-informed", "diffusion", "euler", "quantifying", "threshold",
    "network", "scaling", "scoring", "affinity", "binding", "entropy",
)
QUANT_JOURNALS = (
    "bull math biol", "j math biol", "j theor biol", "math biosci",
    "plos comput biol", "siam", "biol cybern", "front comput neurosci",
    "math med biol", "biophys j", "chaos", "phys rev", "j pharmacokinet",
    "cpt pharmacometrics", "npj syst biol", "arxiv", "j r soc interface",
    "interface focus", "entropy", "nonlinear dyn", "neural comput",
    "ieee control", "ieee trans", "j chem theory", "j phys chem",
    "comput struct biotechnol", "comput biol med", "math comput",
    "j biol dyn", "discrete contin dyn", "proc natl acad sci",
)
WETLAB_TITLE_KWS = (
    "mouse model", "mice", "rat model", "organotypic", "transgenic",
    "brain-chip", "clinical trial", "patients", "cohort", "western blot",
    "c57bl/6", "knockout", "sh-sy5y", "tendon repair", "in vivo",
)
EXCLUDE_KWS = (
    "systematic review", "meta-analysis", "case report", "managing patients",
    "guideline", "study protocol", "editorial", "commentary", "erratum",
)


def classify_bucket(title: str, bio_ctx: str, hint: str) -> str:
    txt = f"{title} {bio_ctx}".lower()
    if any(k in txt for k in ("hair follicle", "alopecia", "anagen", "telogen", "hair cycle")):
        return "hair_follicle"
    if any(k in txt for k in ("atopic dermatitis", "psoriasis", "eczema", "epidermal", "keratinocyte", "skin barrier", "dermatitis")):
        return "skin_derm"
    if any(k in txt for k in ("alzheimer", "amyloid", "tau ", "tau-", "dementia", "parkinson", "neurodegenerat")):
        return "dementia_alz"
    if any(k in txt for k in ("protein-ligand", "protein ligand", "binding affinity", "docking", "drug-target", "drug target", "deep learning", "graph neural", "diffusion", "physics-informed", "generative")) and any(k in txt for k in ("drug", "ligand", "molecule", "compound", "binding", "protein", "pharma", "target")):
        return "ai_drug"
    if any(k in txt for k in ("stem cell", "organoid", "reprogramming", "pluripotent", "hematopoie", "haematopoie", "crypt")):
        return "stem_cell"
    if any(k in txt for k in ("pharmacokinet", "pharmacodynam", "drug resistance", "antibiotic", "chemotherap", "immunotherap", "car-t", "car t", "dosing", "synergy")):
        return "drug_pharma"
    if any(k in txt for k in ("neural", "brain", "cortex", "cortical", "synap", "neuron", "epilep", "seizure", "hodgkin", "wilson-cowan", "hippocamp")):
        return "neuroscience"
    return hint


def load_already_promoted() -> set[str]:
    done = set()
    for fp in (ROOT / "problems").glob("*.json"):
        try:
            d = json.loads(fp.read_text(encoding="utf-8"))
            if d.get("verification_tier") in ("L1-lean", "L2-certified") or d.get("status") != "open":
                done.add(d["id"])
        except Exception:
            pass
    claims_fp = Path("/Users/kang/OpenBot/Shared/bioproblems_coord/claims.json")
    if claims_fp.exists():
        try:
            cdata = json.loads(claims_fp.read_text(encoding="utf-8"))
            now = time.time()
            for pid in (cdata.get("done") or {}):
                done.add(pid)
            for pid, rec in (cdata.get("active") or {}).items():
                if rec.get("expires_at", 0) >= now:
                    done.add(pid)
        except Exception:
            pass
    return done


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--top", type=int, default=20)
    ap.add_argument("--per-domain", type=int, default=3)
    ap.add_argument("--limit", type=int, default=50)
    ap.add_argument("--buckets", type=str, default="", help="Comma-separated domain buckets to restrict to (e.g. dementia_alz,neuroscience,ai_drug)")
    ap.add_argument("--json-out", type=str, default="")
    args = ap.parse_args()
    allowed_buckets = {b.strip() for b in args.buckets.split(",") if b.strip()} if args.buckets else set()

    promoted = load_already_promoted()
    seen: dict[str, dict] = {}

    for hint, q in DOMAIN_QUERIES:
        if allowed_buckets and hint not in allowed_buckets:
            continue
        url = f"{BASE_API}?q={urllib.parse.quote(q)}&status=open&limit={args.limit}&offset=0"
        try:
            req = urllib.request.Request(url, headers=HDR)
            with urllib.request.urlopen(req, timeout=15) as r:
                items = json.loads(r.read().decode()).get("items", [])
            for it in items:
                pid = it["id"]
                if pid in promoted or it.get("status") != "open" or it.get("verification_tier") != "open":
                    continue
                if pid in seen:
                    continue
                title = it.get("title", "")
                tl = title.lower()
                if any(ex in tl for ex in EXCLUDE_KWS):
                    continue
                math_hits = sum(1 for kw in MATH_KWS if kw in tl)
                strong_math_hits = sum(1 for kw in STRONG_MATH_KWS if kw in tl)
                if math_hits == 0:
                    continue
                src = it.get("source") or {}
                tref = src.get("target_ref") or ""
                m_pmid = re.search(r"PMID:(\d+)", tref)
                m_pmc = re.search(r"(PMC\d+)", tref)
                seen[pid] = {
                    "id": pid,
                    "bucket": classify_bucket(title, it.get("biological_context", ""), hint),
                    "title": title,
                    "discipline": it.get("discipline", ""),
                    "year": int(src.get("year") or 2020),
                    "doi": (src.get("doi") or "").strip().lower(),
                    "arxiv": (src.get("arxiv") or "").strip(),
                    "pmid": m_pmid.group(1) if m_pmid else "",
                    "pmcid": m_pmc.group(1) if m_pmc else "",
                    "citation": src.get("citation", ""),
                    "math_hits": math_hits,
                    "strong_math_hits": strong_math_hits,
                }
        except Exception:
            pass
        time.sleep(0.03)

    # Batch NIH iCite lookup
    pmids = sorted({r["pmid"] for r in seen.values() if r["pmid"]})
    icite: dict[str, dict] = {}
    for i in range(0, len(pmids), 180):
        batch = pmids[i : i + 180]
        url = f"https://icite.od.nih.gov/api/pubs?pmids={','.join(batch)}&format=json"
        try:
            with urllib.request.urlopen(urllib.request.Request(url, headers=HDR), timeout=20) as r:
                for row in json.loads(r.read().decode()).get("data", []):
                    icite[str(row["pmid"])] = row
        except Exception:
            pass
        time.sleep(0.08)

    # Convert top PMIDs to PMCIDs via NCBI idconv
    pmid_ranked = sorted(
        pmids,
        key=lambda p: (int(icite.get(p, {}).get("citation_count") or 0), float(icite.get(p, {}).get("relative_citation_ratio") or 0.0)),
        reverse=True,
    )
    pmid2pmc: dict[str, str] = {}
    for i in range(0, min(len(pmid_ranked), 400), 100):
        batch = pmid_ranked[i : i + 100]
        url = f"https://www.ncbi.nlm.nih.gov/pmc/utils/idconv/v1.0/?ids={','.join(batch)}&format=json&tool=bioproblems&email=admin@bioproblems.org"
        try:
            with urllib.request.urlopen(urllib.request.Request(url, headers=HDR), timeout=15) as r:
                for rec in json.loads(r.read().decode()).get("records", []):
                    if rec.get("pmid") and rec.get("pmcid"):
                        pmid2pmc[str(rec["pmid"])] = rec["pmcid"]
        except Exception:
            pass

    ranked = []
    for r in seen.values():
        if allowed_buckets and r["bucket"] not in allowed_buckets:
            continue
        ic = icite.get(r["pmid"], {})
        cites = int(ic.get("citation_count") or 0)
        rcr = float(ic.get("relative_citation_ratio") or 0.0)
        pct = float(ic.get("nih_percentile") or 0.0)
        clin = len(ic.get("cited_by_clin") or [])
        pmcid = r["pmcid"] or pmid2pmc.get(r["pmid"], "")
        oa_ok = bool(pmcid or r["arxiv"])
        if not oa_ok:
            continue
        journal = str(ic.get("journal") or r["citation"][:28])
        jl = f"{journal} {r['citation']}".lower()
        tl = r["title"].lower()
        quant_bonus = 14.0 if (r["arxiv"] or any(qj in jl for qj in QUANT_JOURNALS)) else 0.0
        strong_bonus = min(r["strong_math_hits"], 3) * 6.0
        wetlab_penalty = -22.0 if (any(w in tl for w in WETLAB_TITLE_KWS) and r["strong_math_hits"] == 0) else 0.0
        # Composite impact score: NIH citations + RCR + clinical impact + math/journal specificity
        score = round(
            math.log10(1 + cites) * 26.0
            + min(rcr, 25.0) * 2.2
            + clin * 2.5
            + min(r["math_hits"], 4) * 3.0
            + strong_bonus
            + quant_bonus
            + wetlab_penalty
            + (8.0 if r["arxiv"] and cites == 0 else 0.0),
            1,
        )
        ranked.append({
            **r,
            "pmcid": pmcid,
            "cites": cites,
            "rcr": round(rcr, 2),
            "nih_pct": round(pct, 1),
            "clin_cites": clin,
            "journal": journal,
            "impact_score": score,
        })

    ranked.sort(key=lambda x: (x["impact_score"], x["cites"], x["rcr"]), reverse=True)

    print(f"Open-access mathematical candidates ranked: {len(ranked)} (excluding {len(promoted)} promoted)")
    print("\n=== TOP OVERALL HIGHEST-IMPACT NEXT TARGETS ===")
    for i, x in enumerate(ranked[: args.top], 1):
        src = x["pmcid"] if x["pmcid"] else f"arXiv:{x['arxiv']}"
        print(
            f"{i:2d}. [score={x['impact_score']:5.1f} | cites={x['cites']:4d} | RCR={x['rcr']:5.1f} | pct={x['nih_pct']:4.1f} | {x['year']} | {src:14s}] "
            f"({x['bucket']:13s}) {x['journal'][:24]:24s} :: {x['title'][:80]}  [{x['id']}]"
        )

    print("\n=== TOP PER USER PRIORITY DOMAIN ===")
    for b in ("dementia_alz", "drug_pharma", "ai_drug", "neuroscience", "stem_cell", "hair_follicle", "skin_derm"):
        sub = [x for x in ranked if x["bucket"] == b][: args.per_domain]
        print(f"\n[{b}]")
        for x in sub:
            src = x["pmcid"] if x["pmcid"] else f"arXiv:{x['arxiv']}"
            print(f"  score={x['impact_score']:5.1f} | cites={x['cites']:4d} | RCR={x['rcr']:5.1f} | {src:14s} | {x['title'][:80]}  [{x['id']}]")

    if args.json_out:
        Path(args.json_out).write_text(json.dumps(ranked[:120], indent=2), encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
