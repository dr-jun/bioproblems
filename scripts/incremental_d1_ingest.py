#!/usr/bin/env python3
"""
Self-contained daily incremental biomedical paper ingester for BioProblems Cloudflare D1 (bioproblems-db).

Queries recently published/indexed biomedical open-question papers (default: last 7 days) from:
  1. Europe PMC REST API (PubMed, PMC, bioRxiv, medRxiv) across all 12 equal biomedical disciplines
  2. Official arXiv Atom API (recent q-bio.* submissions)

Deduplicates strictly against live Cloudflare D1 (checking only candidate IDs/DOIs — O(batch), never
downloading the 100k+ corpus), inserts genuinely new records, updates FTS5 incrementally for the
exact inserted IDs, refreshes precomputed meta stats, verifies https://bioproblems.org/api/stats,
and writes a concise JSON status report to last_run.json.
"""
from __future__ import annotations

import argparse
import html
import json
import re
import shutil
import subprocess
import sys
import tempfile
import time
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from datetime import datetime, timedelta, timezone
from pathlib import Path

BASE_DIR = Path(__file__).resolve().parent
SITE_JSON = BASE_DIR / "site.json"
TAX_JSON = BASE_DIR / "disciplines.json"
LAST_RUN_JSON = BASE_DIR / "last_run.json"
ATOM_NS = {"a": "http://www.w3.org/2005/Atom", "arxiv": "http://arxiv.org/schemas/atom"}

WRANGLER_CANDIDATES = [
    "/Users/kang/.npm/_npx/342fab060b92676f/node_modules/.bin/wrangler",
    shutil.which("wrangler") or "",
]

BROAD_OPEN_RE = re.compile(
    r"\b("
    r"open problem|open question|open challenge|unanswered question|remains open|still open|"
    r"remains unknown|still unknown|remains unclear|still unclear|remains elusive|"
    r"remains poorly understood|poorly understood|not yet understood|not fully understood|"
    r"remains to be determined|remains to be elucidated|remains unresolved|unresolved|"
    r"unsolved|conjecture|long-?standing question|fundamental question|major challenge|"
    r"central challenge|key challenge|remains a challenge|elusive|unknown mechanism|"
    r"mechanisms remain unclear|mechanisms remain unknown"
    r")\b",
    re.I,
)

MATH_BONUS_RE = re.compile(
    r"\b(mathematical model|differential equation|ode|pde|stochastic|bifurcation|"
    r"global stability|optimal control|identifiability|dynamical system|branching process|"
    r"bayesian|markov|theorem|conjecture|asymptotic|minimax|reaction-diffusion|kinetics)\b",
    re.I,
)

NON_BIO_REJECT_RE = re.compile(
    r"\b("
    r"cryptocurrency|bitcoin|blockchain|stock market|portfolio|financial market|"
    r"viral marketing|fake news|rumor spreading|autonomous driving|traffic flow|"
    r"black hole|dark matter|cosmology|string theory|quantum gravity|superconductor|"
    r"inflationary universe|terraforming|upper mantle|exoplanet|astrophysics|"
    r"zonal flow|tokamak|plasma physics|magnetohydrodynamic|r-process nucleosynthesis|"
    r"star clusters|supernova|supernovae|neutrino|semiconductor laser|optical dromion|"
    r"photonic crystal|ferromagnet|spin glass|qubit|quantum dot|lithium-ion|battery cathode|"
    r"photovoltaic|solar cell|wind turbine|earthquake|seismic|tectonic|pulsar|quasar|"
    r"gravitational wave|bioss®|bioss lim|software package|python package|r package|web server"
    r")\b",
    re.I,
)

META_PAPER_REJECT_RE = re.compile(
    r"^(erratum|corrigendum|retraction|retracted|correction|editorial|comment on|reply to|"
    r"response to|letter to|author correction|publisher correction|book review|obituary|"
    r"in memoriam|preface|foreword|abstracts of|proceedings of|meeting report|highlights from|"
    r"news in brief|research highlights|in this issue|clinical trial protocol)\b",
    re.I,
)

BIO_ANCHOR_RE = re.compile(
    r"\b("
    r"cancer|tumou?r|oncolog|metastat|carcinoma|glioma|glioblastoma|leukemia|melanoma|sarcoma|lymphoma|chemotherapy|radiotherapy|angiogenesis|"
    r"stem cell|pluripotent|progenitor|hematopoie|differentiation|organoid|niche|crypt|self-renewal|reprogramming|regenerat|"
    r"pharmacokinet|pharmacodynam|drug|ligand|receptor|dosing|dosage|antimicrobial|antibiotic|therapeutic|toxicity|protein folding|molecular docking|binding affinity|inhibitor|"
    r"neuron|neural|synap|cortex|cortical|hippocamp|spike|epilep|brain|connectome|axon|dendrit|neuro|alzheimer|parkinson|stroke|glial|microglia|astrocyte|"
    r"enzyme|phosphorylation|metabol|glycolysis|reaction network|allosteric|biochem|catalys|signaling pathway|autophagy|protein|peptide|kinase|lipid|proteasome|mitochondri|"
    r"genome|genomic|dna|rna|mrna|codon|phylogen|transcript|gene regulatory|chromatin|haplotype|crispr|methylation|proteom|epigenet|allele|locus|gene|splicing|ribosom|"
    r"morphogen|chemotaxis|embryo|gastrulation|somitogenesis|epithelial|tissue growth|organogenesis|polarity|cell migration|wound healing|morphogenesis|developmental|"
    r"immun|t-?cell|b-?cell|antibod|antigen|cytokine|macrophage|lymphocyte|germinal center|autoimmun|viral|virus|hiv|hepatitis|vaccine|vaccination|tcr|mhc|sepsis|inflammat|"
    r"cardiac|myocardi|arrhythmia|heart|circadian|hemodynamic|blood flow|respirat|pulmonary|insulin|glucose|diabetes|endocrine|homeostasis|calcium|physiology|renal|kidney|hepatic|liver|muscle|bone|"
    r"clinical trial|survival|biomarker|diagnostic|patient|patients|hospital|cohort|prognos|medical imaging|mri|treatment|therapy|disease|disorder|syndrome|mortality|icu|"
    r"epidemic|epidemiol|pandemic|infection|infectious|pathogen|reproduction number|herd immunity|outbreak|transmission|malaria|influenza|covid|sars-cov|ebola|dengue|tuberculosis|endemic|"
    r"evolution|evolutionary|wright-?fisher|moran|coalescent|fitness landscape|speciation|natural selection|mutation|gene drive|ecolog|predator-?prey|biodivers|microbiome|bacteria|bacterial|yeast|cell|cells|tissue|organism"
    r")\b",
    re.I,
)

DISC_RULES: list[tuple[str, str, list[str]]] = [
    ("oncology", "종양", ["cancer", "tumour", "tumor", "oncolog", "metastat", "glioma", "glioblastoma", "leukemia", "melanoma", "chemotherapy", "radiotherapy", "angiogenesis", "carcinoma", "lymphoma"]),
    ("stem-cells", "줄기세포", ["stem cell", "pluripotent", "progenitor", "self-renewal", "cell fate", "lineage", "differentiation", "reprogramming", "organoid", "hematopoietic stem", "regenerat", "ipsc"]),
    ("pharmacology", "약리", ["pharmacokinet", "pharmacodynam", "pk/pd", "drug", "dosing", "dosage", "ligand", "binding affinity", "docking", "antimicrobial resistance", "antibiotic", "therapeutic", "toxicity", "inhibitor"]),
    ("neuroscience", "뇌과학", ["neuron", "neuronal", "synap", "cortex", "cortical", "hippocamp", "brain", "spiking", "connectome", "epilep", "alzheimer", "parkinson", "plasticity", "eeg", "fmri", "astrocyte", "neurodegenerat"]),
    ("biochemistry", "생화학", ["reaction network", "enzyme", "michaelis", "phosphorylation", "metabolic", "metabolism", "glycolysis", "allosteric", "signaling cascade", "biochemical", "kinetics", "catalysis", "protein folding", "mitochondri", "autophagy"]),
    ("genomics", "유전체", ["genome", "genomic", "dna", "rna", "mrna", "phylogen", "gene regulatory", "transcript", "single-cell", "scrna", "chromatin", "haplotype", "sequencing", "crispr", "epigenet", "methylation", "splicing", "gwas", "proteom"]),
    ("development", "발달", ["morphogen", "turing", "chemotaxis", "embryo", "gastrulation", "pattern formation", "somitogenesis", "epithelial", "tissue growth", "cell migration", "wound healing", "mechanobiology", "organogenesis", "developmental", "polarity"]),
    ("immunology", "면역", ["immune", "immunolog", "t-cell", "t cell", "b-cell", "b cell", "antibody", "antigen", "cytokine", "macrophage", "microglia", "germinal center", "autoimmune", "viral", "virus", "hiv", "vaccine", "tcr", "mhc", "car-t", "lymphocyte"]),
    ("physiology", "생리", ["cardiac", "myocardi", "arrhythmia", "heart", "circadian", "hemodynamic", "blood flow", "respirat", "pulmonary", "insulin", "glucose", "diabetes", "endocrine", "homeostasis", "calcium", "hematopoiesis", "physiology", "muscle", "renal", "hepatic"]),
    ("clinical", "임상", ["clinical trial", "survival", "biomarker", "diagnostic", "patient", "patients", "cohort", "treatment", "prognosis", "electronic health", "precision medicine", "hospital", "icu", "sepsis", "randomized", "mortality"]),
    ("epidemiology", "역학", ["epidemic", "epidemiol", "pandemic", "seir", "vaccination", "herd immunity", "reproduction number", "outbreak", "transmission", "quarantine", "infectious disease", "endemic", "malaria", "influenza", "covid", "sars-cov", "dengue", "tuberculosis"]),
    ("evolution", "진화", ["evolution", "evolutionary", "wright-fisher", "moran", "coalescent", "fitness landscape", "speciation", "natural selection", "fixation", "gene drive", "adaptive dynamics", "mutation", "population genetics", "ecology", "biodiversity", "microbiome"]),
]
DISC_KO = {d_id: d_ko for d_id, d_ko, _ in DISC_RULES}

EPMC_OPEN_CLAUSE = (
    '("open question" OR "open problem" OR "unanswered question" OR "remains unknown" '
    'OR "remains unclear" OR "remains elusive" OR "poorly understood" '
    'OR "remains unresolved" OR "remains to be determined" OR "fundamental question")'
)


def find_wrangler() -> str:
    for c in WRANGLER_CANDIDATES:
        if c and Path(c).exists():
            return c
    raise RuntimeError("wrangler CLI not found")


def sql_str(val: str | None) -> str:
    if val is None:
        return "NULL"
    return "'" + str(val).replace("\x00", "").replace("'", "''") + "'"


def clean_ws(text: str) -> str:
    if not text:
        return ""
    text = html.unescape(text)
    text = re.sub(r"<[^>]+>", " ", text)
    return re.sub(r"\s+", " ", text).strip()


def norm_title(title: str) -> str:
    return re.sub(r"[^a-z0-9]+", "", (title or "").lower())


def trunc(text: str, limit: int) -> str:
    text = (text or "").strip()
    if len(text) <= limit:
        return text
    return text[: limit - 1].rsplit(" ", 1)[0] + "…"


def split_sentences(text: str) -> list[str]:
    text = clean_ws(text)
    parts = re.split(r"(?<=[.!?])\s+(?=[A-Z($\\])", text)
    return [p.strip() for p in parts if len(p.strip()) > 15]


def make_slug(source_key: str, title: str) -> str:
    words = re.findall(r"[a-z0-9]+", title.lower())
    stop = {"a", "an", "the", "of", "in", "on", "for", "and", "or", "to", "with", "by", "from", "at", "as", "via", "using", "under", "into", "between", "study", "analysis", "role", "effect", "effects", "new", "novel", "review", "human", "cells", "cell"}
    picked = [w for w in words if w not in stop and len(w) > 1][:4]
    if not picked:
        picked = words[:4] or ["bio", "problem"]
    key_clean = re.sub(r"[^a-z0-9]+", "", source_key.lower())[-14:] or "ref"
    base = "-".join(picked)[:38].strip("-")
    slug = f"{base}-{key_clean}"
    return re.sub(r"-+", "-", slug).strip("-")


def classify_discipline(title: str, abstract: str) -> tuple[str, list[str]]:
    t_low = title.lower()
    text = f"{t_low} {t_low} {abstract.lower()}"
    scores: dict[str, int] = {}
    for d_id, _, kws in DISC_RULES:
        sc = 0
        for kw in kws:
            if kw in text:
                sc += 3 if kw in t_low else 1
        scores[d_id] = sc
    ranked = sorted(scores.items(), key=lambda kv: (-kv[1], kv[0]))
    primary = ranked[0][0] if ranked[0][1] > 0 else "clinical"
    cross = [d for d, sc in ranked if d != primary and sc >= 3][:2]
    return primary, cross


def estimate_difficulty(title: str, abstract: str) -> int:
    text = f"{title} {abstract}".lower()
    score = 54
    if MATH_BONUS_RE.search(text):
        score += 12
    if any(k in text for k in ("pde", "free boundary", "nonlocal", "reaction-diffusion", "spde")):
        score += 10
    if any(k in text for k in ("conjecture", "open problem", "long-standing", "unsolved")):
        score += 8
    if any(k in text for k in ("clinical trial", "mechanism", "heterogeneity", "resistance", "single-cell")):
        score += 5
    return max(48, min(92, score))


def run_d1_file(wrangler: str, db_name: str, sql_path: Path) -> None:
    cmd = [wrangler, "d1", "execute", db_name, "--remote", "--yes", f"--file={sql_path}"]
    res = subprocess.run(cmd, cwd=str(BASE_DIR), capture_output=True, text=True)
    if res.returncode != 0:
        raise RuntimeError(f"wrangler d1 execute failed:\n{res.stdout}\n{res.stderr}")


def run_d1_json(wrangler: str, db_name: str, sql: str) -> list[dict]:
    cmd = [wrangler, "d1", "execute", db_name, "--remote", "--yes", "--json", "--command", sql]
    res = subprocess.run(cmd, cwd=str(BASE_DIR), capture_output=True, text=True)
    if res.returncode != 0:
        raise RuntimeError(f"wrangler d1 query failed:\n{res.stdout}\n{res.stderr}")
    payload = json.loads(res.stdout)
    if isinstance(payload, list) and payload and "results" in payload[0]:
        return payload[0]["results"]
    return []


def fetch_recent_epmc(date_from: str, date_to: str, max_pages: int = 4) -> list[dict]:
    query = f"TITLE_ABS:{EPMC_OPEN_CLAUSE} AND HAS_ABSTRACT:Y AND FIRST_PDATE:[{date_from} TO {date_to}]"
    results: list[dict] = []
    cursor: str | None = "*"
    for page in range(1, max_pages + 1):
        if not cursor:
            break
        params = urllib.parse.urlencode({
            "query": query,
            "format": "json",
            "resultType": "core",
            "pageSize": 500,
            "cursorMark": cursor,
        })
        url = f"https://www.ebi.ac.uk/europepmc/webservices/rest/search?{params}"
        last_exc: Exception | None = None
        data = None
        for attempt in range(4):
            try:
                req = urllib.request.Request(url, headers={"User-Agent": "BioProblemsDailySync/1.0 (https://bioproblems.org)"})
                with urllib.request.urlopen(req, timeout=45) as resp:
                    data = json.loads(resp.read().decode("utf-8"))
                break
            except Exception as exc:
                last_exc = exc
                time.sleep(2.0 * (attempt + 1))
        if data is None:
            print(f"WARN Europe PMC p{page}: {last_exc}", file=sys.stderr, flush=True)
            break
        rows = data.get("resultList", {}).get("result", []) or []
        results.extend(rows)
        nxt = data.get("nextCursorMark")
        if not nxt or nxt == cursor or len(rows) < 500:
            break
        cursor = nxt
        time.sleep(0.5)
    return results


def fetch_recent_arxiv(max_results: int = 120) -> list[dict]:
    params = urllib.parse.urlencode({
        "search_query": "cat:q-bio.*",
        "start": 0,
        "max_results": max_results,
        "sortBy": "submittedDate",
        "sortOrder": "descending",
    })
    url = f"https://export.arxiv.org/api/query?{params}"
    try:
        req = urllib.request.Request(url, headers={"User-Agent": "BioProblemsDailySync/1.0 (https://bioproblems.org)"})
        with urllib.request.urlopen(req, timeout=35) as resp:
            root = ET.fromstring(resp.read())
    except Exception as exc:
        print(f"WARN arXiv fetch: {exc}", file=sys.stderr, flush=True)
        return []

    out = []
    for entry in root.findall("a:entry", ATOM_NS):
        id_text = clean_ws(entry.findtext("a:id", "", ATOM_NS))
        m = re.search(r"arxiv\.org/abs/([^\s]+)$", id_text)
        if not m:
            continue
        base_id = re.sub(r"v\d+$", "", m.group(1))
        title = clean_ws(entry.findtext("a:title", "", ATOM_NS)).rstrip(".")
        abstract = clean_ws(entry.findtext("a:summary", "", ATOM_NS))
        published = clean_ws(entry.findtext("a:published", "", ATOM_NS))
        year = int(published[:4]) if len(published) >= 4 and published[:4].isdigit() else datetime.now(timezone.utc).year
        authors = [clean_ws(a.findtext("a:name", "", ATOM_NS)) for a in entry.findall("a:author", ATOM_NS)]
        authors = [a for a in authors if a][:6] or ["arXiv Contributors"]
        cats = [c.attrib.get("term", "") for c in entry.findall("a:category", ATOM_NS)]
        doi = clean_ws(entry.findtext("arxiv:doi", "", ATOM_NS)) or None
        out.append({
            "upstream_source": "arxiv",
            "title": title,
            "abstract": abstract,
            "year": year,
            "authors": authors,
            "doi": doi,
            "arxiv": base_id,
            "pmid": None,
            "pmcid": None,
            "journal": f"arXiv ({', '.join(cats[:2]) or 'q-bio'})",
            "url": f"https://arxiv.org/abs/{base_id}",
            "source_key": base_id,
            "upstream_id": f"arXiv:{base_id}",
            "target_ref": f"arXiv:{base_id} ({', '.join(cats[:2]) or 'q-bio'})",
        })
    return out


def parse_epmc_candidate(row: dict) -> dict | None:
    title = clean_ws(row.get("title", "")).rstrip(".")
    abstract = clean_ws(row.get("abstractText", ""))
    doi = (row.get("doi") or "").strip() or None
    pmid = (row.get("pmid") or "").strip() or None
    pmcid = (row.get("pmcid") or "").strip() or None
    if not (doi or pmid or pmcid):
        return None
    year_raw = str(row.get("pubYear") or "")
    year = int(year_raw[:4]) if len(year_raw) >= 4 and year_raw[:4].isdigit() else datetime.now(timezone.utc).year
    authors: list[str] = []
    for a in ((row.get("authorList") or {}).get("author") or [])[:6]:
        name = clean_ws(a.get("fullName") or f"{a.get('firstName', '')} {a.get('lastName', '')}")
        if name:
            authors.append(name)
    if not authors:
        astr = clean_ws(row.get("authorString") or "")
        authors = [p.strip().rstrip(".") for p in astr.split(",")[:5] if p.strip()] or ["Europe PMC Contributors"]
    journal = clean_ws(
        (row.get("journalInfo") or {}).get("journal", {}).get("title")
        or row.get("journalTitle")
        or ("bioRxiv/medRxiv" if row.get("source") == "PPR" else "Europe PMC")
    )
    if doi:
        url, source_key, upstream_id = f"https://doi.org/{doi}", f"doi-{doi}", f"DOI:{doi}"
    elif pmid:
        url, source_key, upstream_id = f"https://europepmc.org/article/MED/{pmid}", f"pmid-{pmid}", f"PMID:{pmid}"
    else:
        url, source_key, upstream_id = f"https://europepmc.org/article/PMC/{pmcid}", f"pmc-{pmcid}", f"PMCID:{pmcid}"
    return {
        "upstream_source": "europepmc",
        "title": title,
        "abstract": abstract,
        "year": year,
        "authors": authors,
        "doi": doi,
        "arxiv": None,
        "pmid": pmid,
        "pmcid": pmcid,
        "journal": journal,
        "url": url,
        "source_key": source_key,
        "upstream_id": upstream_id,
        "target_ref": f"{journal} · {f'PMID:{pmid}' if pmid else (pmcid or f'DOI:{doi}')}"[:96],
    }


def filter_and_build(cands: list[dict], today: str, max_new: int) -> list[dict]:
    seen_slugs: set[str] = set()
    seen_dois: set[str] = set()
    seen_titles: set[str] = set()
    accepted: list[dict] = []

    for c in cands:
        if len(accepted) >= max_new:
            break
        title, abstract = c["title"], c["abstract"]
        if len(title) < 12 or len(abstract) < 180 or META_PAPER_REJECT_RE.search(title):
            continue
        blob = f"{title} {abstract}"
        if NON_BIO_REJECT_RE.search(blob):
            continue
        if not BIO_ANCHOR_RE.search(blob) or not BROAD_OPEN_RE.search(abstract):
            continue
        tnorm = norm_title(title)
        doi_low = (c["doi"] or "").lower()
        slug = make_slug(c["source_key"], title)
        if not tnorm or tnorm in seen_titles or slug in seen_slugs or (doi_low and doi_low in seen_dois):
            continue
        seen_titles.add(tnorm)
        seen_slugs.add(slug)
        if doi_low:
            seen_dois.add(doi_low)

        disc, cross = classify_discipline(title, abstract)
        disc_ko = DISC_KO[disc]
        diff = estimate_difficulty(title, abstract)
        first_author = c["authors"][0]
        author_short = f"{first_author} et al." if len(c["authors"]) > 2 else " & ".join(c["authors"])
        citation = f"{author_short} ({c['year']}), {title}, {c['journal']}"[:240]

        sents = split_sentences(abstract)
        bio_en = trunc(" ".join(sents[:2]) if sents else abstract, 460)
        open_en = next((s for s in sents if BROAD_OPEN_RE.search(s)), sents[-1] if sents else title)
        open_en = trunc(open_en, 340)
        math_en = next((s[:360] for s in sents if MATH_BONUS_RE.search(s)), open_en)

        detail_rec = {
            "id": slug,
            "title": title,
            "title_ko": f"[{disc_ko}] {title}",
            "discipline": disc,
            "cross_disciplines": cross,
            "status": "open",
            "verification_tier": "open",
            "difficulty": diff,
            "source": {
                "citation": citation,
                "authors": c["authors"][:5],
                "year": c["year"],
                "doi": c["doi"],
                "arxiv": c["arxiv"],
                "url": c["url"],
                "target_ref": c["target_ref"],
            },
            "biological_context": bio_en,
            "biological_context_ko": f"[{disc_ko}] 원논문({author_short}, {c['year']}) 생물학·임상 맥락: {bio_en}",
            "mathematical_statement": math_en,
            "equations": [],
            "open_question": open_en,
            "open_question_ko": f"원 논문 미해결 질문: {open_en}",
            "non_vacuity": {
                "checked": False,
                "witness_summary": "Primary biomedical literature open question; formalization and explicit positive parameter witness pending L1/L2 contribution.",
            },
            "artifacts": {"lean_statement": None, "lean_reductions": [], "lean_proofs": [], "certificate_script": None, "certificate_json": None},
            "reduction_tree": [{
                "id": "root",
                "parent": None,
                "label": open_en[:180],
                "label_ko": f"[{disc_ko}] 미해결 목표: {open_en[:140]}",
                "status": "open",
                "tier": "open",
                "artifact": None,
                "note": f"Harvested from {c['url']} ({c['target_ref']}). Ready for L3 reduction, L2 certificate, or L1 Lean 4 formalization.",
            }],
            "contributors": [{"handle": "dr-jun", "role": "curator"}],
            "provenance": {
                "kind": "seed_open",
                "upstream_source": c["upstream_source"],
                "upstream_id": c["upstream_id"],
                "upstream_url": c["url"],
                "note": "Daily incremental primary biomedical open question indexed from Europe PMC / arXiv.",
            },
            "created_at": today,
            "updated_at": today,
            "embedded_artifacts": {"lean_statement_code": None, "lean_proof_codes": [], "certificate_code": None, "certificate_payload": None},
        }
        accepted.append({
            "slug": slug,
            "doi": c["doi"],
            "arxiv": c["arxiv"],
            "discipline": disc,
            "cross": cross,
            "title": title,
            "year": c["year"],
            "diff": diff,
            "url": c["url"],
            "target_ref": c["target_ref"],
            "citation": citation,
            "authors": c["authors"][:2],
            "bio_en": trunc(bio_en, 210),
            "open_en": trunc(open_en, 210),
            "detail_json": json.dumps(detail_rec, separators=(",", ":"), ensure_ascii=False),
        })
    return accepted


def filter_existing_in_d1(wrangler: str, db_name: str, items: list[dict]) -> list[dict]:
    """Check candidate slugs, DOIs, and arXiv IDs in small O(batch) queries against live D1."""
    if not items:
        return []
    existing_ids: set[str] = set()
    existing_dois: set[str] = set()
    existing_arxiv: set[str] = set()

    for i in range(0, len(items), 150):
        chunk = items[i : i + 150]
        id_list = ",".join(sql_str(x["slug"]) for x in chunk)
        rows = run_d1_json(wrangler, db_name, f"SELECT id FROM problems WHERE id IN ({id_list});")
        for r in rows:
            existing_ids.add(r["id"])

        dois = [x["doi"] for x in chunk if x["doi"]]
        if dois:
            doi_list = ",".join(sql_str(d) for d in dois)
            drows = run_d1_json(wrangler, db_name, f"SELECT doi FROM problems WHERE doi IN ({doi_list});")
            for r in drows:
                if r.get("doi"):
                    existing_dois.add(str(r["doi"]).lower())

        ax_ids = [x["arxiv"] for x in chunk if x["arxiv"]]
        if ax_ids:
            ax_list = ",".join(sql_str(a) for a in ax_ids)
            arows = run_d1_json(wrangler, db_name, f"SELECT arxiv FROM problems WHERE arxiv IN ({ax_list});")
            for r in arows:
                if r.get("arxiv"):
                    existing_arxiv.add(str(r["arxiv"]).lower())

    fresh = []
    for x in items:
        if x["slug"] in existing_ids:
            continue
        if x["doi"] and x["doi"].lower() in existing_dois:
            continue
        if x["arxiv"] and x["arxiv"].lower() in existing_arxiv:
            continue
        fresh.append(x)
    return fresh


def refresh_meta(wrangler: str, db_name: str) -> dict:
    site_cfg = json.loads(SITE_JSON.read_text(encoding="utf-8"))
    tax = json.loads(TAX_JSON.read_text(encoding="utf-8"))
    built_at = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

    disc_rows = run_d1_json(
        wrangler, db_name,
        "SELECT discipline, COUNT(*) AS total, "
        "SUM(CASE WHEN verification_tier='L1-lean' THEN 1 ELSE 0 END) AS l1, "
        "SUM(CASE WHEN verification_tier='L2-certified' THEN 1 ELSE 0 END) AS l2, "
        "SUM(CASE WHEN verification_tier='L3-reduction' THEN 1 ELSE 0 END) AS l3, "
        "SUM(CASE WHEN verification_tier='open' THEN 1 ELSE 0 END) AS open_cnt, "
        "ROUND(AVG(difficulty)) AS avg_diff "
        "FROM problems GROUP BY discipline;",
    )
    cross_rows = run_d1_json(wrangler, db_name, "SELECT discipline, COUNT(*) AS cross_cnt FROM problem_cross_disciplines GROUP BY discipline;")
    status_rows = run_d1_json(wrangler, db_name, "SELECT status, COUNT(*) AS cnt FROM problems GROUP BY status;")
    prov_rows = run_d1_json(wrangler, db_name, "SELECT provenance_kind, COUNT(*) AS cnt FROM problems GROUP BY provenance_kind;")

    disc_map = {r["discipline"]: r for r in disc_rows}
    cross_map = {r["discipline"]: int(r["cross_cnt"]) for r in cross_rows}
    by_discipline: dict[str, int] = {}
    by_tier = {"L1-lean": 0, "L2-certified": 0, "L3-reduction": 0, "open": 0}
    by_status = {"open": 0, "partial": 0, "verified": 0, "disproved": 0}
    by_provenance = {"original": 0, "independent_verification": 0, "seed_open": 0}
    matrix = []
    total = 0

    for d in tax["disciplines"]:
        did = d["id"]
        row = disc_map.get(did, {})
        cnt = int(row.get("total") or 0)
        l1, l2, l3, op = int(row.get("l1") or 0), int(row.get("l2") or 0), int(row.get("l3") or 0), int(row.get("open_cnt") or 0)
        total += cnt
        by_discipline[did] = cnt
        by_tier["L1-lean"] += l1
        by_tier["L2-certified"] += l2
        by_tier["L3-reduction"] += l3
        by_tier["open"] += op
        matrix.append({"id": did, "total": cnt, "cross_count": cross_map.get(did, 0), "l1": l1, "l2": l2, "l3": l3, "open": op, "avg_difficulty": int(row.get("avg_diff") or 0)})

    for r in status_rows:
        by_status[r["status"]] = int(r["cnt"])
    for r in prov_rows:
        by_provenance[r["provenance_kind"]] = int(r["cnt"])

    stats_payload = {
        "site": site_cfg,
        "built_at": built_at,
        "disciplines": tax["disciplines"],
        "stats": {
            "total": total,
            "by_discipline": by_discipline,
            "by_status": by_status,
            "by_tier": by_tier,
            "by_provenance": by_provenance,
            "discipline_matrix": matrix,
        },
    }
    with tempfile.TemporaryDirectory(prefix="bp-inc-meta-") as tmp:
        fp = Path(tmp) / "meta.sql"
        fp.write_text(
            f"INSERT OR REPLACE INTO meta (key, value) VALUES ('stats', {sql_str(json.dumps(stats_payload, separators=(',', ':'), ensure_ascii=False))});\n",
            encoding="utf-8",
        )
        run_d1_file(wrangler, db_name, fp)
    return stats_payload


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--db", default="bioproblems-db")
    parser.add_argument("--lookback-days", type=int, default=7, help="Days back to query Europe PMC FIRST_PDATE")
    parser.add_argument("--epmc-pages", type=int, default=4, help="Max 500-row pages from Europe PMC")
    parser.add_argument("--arxiv-max", type=int, default=120, help="Recent arXiv q-bio submissions to scan")
    parser.add_argument("--max-new", type=int, default=1500, help="Max new papers per scheduled run")
    parser.add_argument("--dry-run", action="store_true", help="Fetch & deduplicate without writing to D1")
    args = parser.parse_args()

    wrangler = find_wrangler()
    now = datetime.now(timezone.utc)
    today = now.strftime("%Y-%m-%d")
    date_from = (now - timedelta(days=args.lookback_days)).strftime("%Y-%m-%d")

    epmc_rows = fetch_recent_epmc(date_from, today, max_pages=args.epmc_pages)
    epmc_cands = [p for p in (parse_epmc_candidate(r) for r in epmc_rows) if p]
    arxiv_cands = fetch_recent_arxiv(max_results=args.arxiv_max)
    filtered = filter_and_build(epmc_cands + arxiv_cands, today=today, max_new=args.max_new)
    fresh = filter_existing_in_d1(wrangler, args.db, filtered)

    by_disc_new: dict[str, int] = {}
    for x in fresh:
        by_disc_new[x["discipline"]] = by_disc_new.get(x["discipline"], 0) + 1

    summary: dict = {
        "ran_at": now.strftime("%Y-%m-%dT%H:%M:%SZ"),
        "window": f"{date_from}..{today}",
        "dry_run": args.dry_run,
        "epmc_fetched": len(epmc_rows),
        "arxiv_fetched": len(arxiv_cands),
        "filtered_candidates": len(filtered),
        "new_unique_count": len(fresh),
        "new_by_discipline": by_disc_new,
    }

    if args.dry_run or not fresh:
        # Still confirm live API health
        with urllib.request.urlopen(urllib.request.Request("https://bioproblems.org/api/stats", headers={"User-Agent": "BioProblemsDailySync/1.0"}), timeout=20) as resp:
            live = json.loads(resp.read().decode("utf-8"))
        summary["live_total"] = live["stats"]["total"]
        if not args.dry_run:
            LAST_RUN_JSON.write_text(json.dumps(summary, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        print(json.dumps(summary, indent=2, ensure_ascii=False))
        return 0

    # Insert new problems + cross links + incremental FTS5 rows in clean SQL batches
    stmts: list[str] = []
    for x in fresh:
        stmts.append(
            "INSERT OR IGNORE INTO problems ("
            "id,title,title_ko,discipline,cross_disciplines,status,verification_tier,"
            "provenance_kind,difficulty,year,doi,arxiv,url,target_ref,citation,authors,"
            "biological_context,biological_context_ko,open_question,open_question_ko,"
            "non_vacuity_checked,reduction_statuses,reduction_count,has_lean_proof,"
            "tier_rank,status_rank,detail_json"
            ") VALUES ("
            f"{sql_str(x['slug'])},{sql_str(x['title'])},'',"
            f"{sql_str(x['discipline'])},{sql_str(json.dumps(x['cross'], separators=(',', ':')))},"
            "'open','open','seed_open',"
            f"{x['diff']},{x['year']},{sql_str(x['doi'])},{sql_str(x['arxiv'])},{sql_str(x['url'])},"
            f"{sql_str(x['target_ref'])},{sql_str(x['citation'])},"
            f"{sql_str(json.dumps(x['authors'], separators=(',', ':'), ensure_ascii=False))},"
            f"{sql_str(x['bio_en'])},'',{sql_str(x['open_en'])},'',"
            "0,'[\"open\"]',1,0,3,3,"
            f"{sql_str(x['detail_json'])});"
        )
        for cd in x["cross"]:
            stmts.append(
                f"INSERT OR IGNORE INTO problem_cross_disciplines (discipline, problem_id) VALUES ({sql_str(cd)}, {sql_str(x['slug'])});"
            )
        stmts.append(
            "INSERT INTO problems_fts(id, title, title_ko, biological_context, open_question, citation, doi, arxiv, discipline) VALUES ("
            f"{sql_str(x['slug'])},{sql_str(x['title'])},'',{sql_str(x['bio_en'])},{sql_str(x['open_en'])},"
            f"{sql_str(x['citation'])},{sql_str(x['doi'] or '')},{sql_str(x['arxiv'] or '')},{sql_str(x['discipline'])});"
        )

    with tempfile.TemporaryDirectory(prefix="bp-inc-sql-") as tmp:
        tmp_dir = Path(tmp)
        chunk_size = 1500
        for idx in range(0, len(stmts), chunk_size):
            fp = tmp_dir / f"inc_{idx // chunk_size + 1:03d}.sql"
            fp.write_text("\n".join(stmts[idx : idx + chunk_size]) + "\n", encoding="utf-8")
            run_d1_file(wrangler, args.db, fp)

    refreshed = refresh_meta(wrangler, args.db)
    summary["d1_total_after"] = refreshed["stats"]["total"]

    # Live endpoint check
    with urllib.request.urlopen(urllib.request.Request("https://bioproblems.org/api/stats", headers={"User-Agent": "BioProblemsDailySync/1.0"}), timeout=20) as resp:
        live = json.loads(resp.read().decode("utf-8"))
    summary["live_api_total"] = live["stats"]["total"]
    LAST_RUN_JSON.write_text(json.dumps(summary, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    sys.exit(main())
