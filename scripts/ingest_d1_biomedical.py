#!/usr/bin/env python3
"""
High-throughput, resumable biomedical open-question bulk ingester for Cloudflare D1 (bioproblems-db).

Streams primary peer-reviewed & preprint biomedical papers stating explicit open, unanswered,
poorly understood, or unresolved scientific/clinical questions from Europe PMC (PubMed, PMC,
bioRxiv, medRxiv) across all 12 flat equal biomedical disciplines directly into Cloudflare D1
in overlapped bulk SQL batches, then rebuilds the FTS5 search index and precomputed meta stats.
"""
from __future__ import annotations

import argparse
import concurrent.futures
import html
import json
import queue
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import urllib.parse
import urllib.request
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import sync_d1  # noqa: E402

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

EXPLICIT_MATH_BONUS_RE = re.compile(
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
    ("oncology", "종양", [
        "cancer", "tumour", "tumor", "oncolog", "metastat", "carcinogenesis",
        "glioma", "glioblastoma", "leukemia", "melanoma", "chemotherapy",
        "radiotherapy", "angiogenesis", "oncogene", "carcinoma", "sarcoma", "lymphoma",
    ]),
    ("stem-cells", "줄기세포", [
        "stem cell", "pluripotent", "progenitor", "self-renewal", "asymmetric division",
        "cell fate", "lineage", "differentiation", "reprogramming", "organoid",
        "intestinal crypt", "hematopoietic stem", "regenerat", "ipsc", "mesenchymal stem",
    ]),
    ("pharmacology", "약리", [
        "pharmacokinet", "pharmacodynam", "pk/pd", "drug", "dosing", "dosage",
        "ligand", "binding affinity", "docking", "antimicrobial resistance", "antibiotic",
        "therapeutic", "toxicity", "inhibitor", "bioavailability", "adme", "small molecule",
    ]),
    ("neuroscience", "뇌과학", [
        "neuron", "neuronal", "synap", "cortex", "cortical", "hippocamp", "brain",
        "spiking", "connectome", "epilep", "alzheimer", "parkinson", "plasticity",
        "eeg", "fmri", "dendrit", "axon", "astrocyte", "neurodegenerat", "glioblastoma",
    ]),
    ("biochemistry", "생화학", [
        "reaction network", "enzyme", "michaelis", "phosphorylation", "metabolic",
        "metabolism", "glycolysis", "allosteric", "signaling cascade", "biochemical",
        "kinetics", "catalysis", "protein folding", "mitochondri", "autophagy", "lipid",
    ]),
    ("genomics", "유전체", [
        "genome", "genomic", "dna", "rna", "mrna", "phylogen", "gene regulatory",
        "transcript", "single-cell", "scrna", "chromatin", "haplotype", "sequencing",
        "crispr", "epigenet", "methylation", "codon", "splicing", "gwas", "proteom",
    ]),
    ("development", "발달", [
        "morphogen", "turing", "chemotaxis", "embryo", "gastrulation", "pattern formation",
        "somitogenesis", "epithelial", "tissue growth", "cell migration", "wound healing",
        "mechanobiology", "organogenesis", "developmental", "polarity", "placenta",
    ]),
    ("immunology", "면역", [
        "immune", "immunolog", "t-cell", "t cell", "b-cell", "b cell", "antibody",
        "antigen", "cytokine", "macrophage", "microglia", "germinal center", "autoimmune",
        "viral", "virus", "hiv", "hepatitis", "vaccine", "tcr", "mhc", "car-t", "lymphocyte",
    ]),
    ("physiology", "생리", [
        "cardiac", "myocardi", "arrhythmia", "heart", "circadian", "hemodynamic",
        "blood flow", "respirat", "pulmonary", "insulin", "glucose", "diabetes",
        "endocrine", "homeostasis", "calcium", "hematopoiesis", "bone", "sleep",
        "physiology", "physiological", "muscle", "renal", "kidney", "hepatic", "liver",
    ]),
    ("clinical", "임상", [
        "clinical trial", "survival", "biomarker", "diagnostic", "patient", "patients",
        "cohort", "treatment", "prognosis", "electronic health", "precision medicine",
        "hospital", "icu", "sepsis", "randomized", "screening", "therapy", "mortality",
    ]),
    ("epidemiology", "역학", [
        "epidemic", "epidemiol", "pandemic", "seir", "vaccination", "herd immunity",
        "reproduction number", "outbreak", "transmission", "quarantine", "infectious disease",
        "endemic", "malaria", "influenza", "covid", "sars-cov", "dengue", "tuberculosis",
    ]),
    ("evolution", "진화", [
        "evolution", "evolutionary", "wright-fisher", "moran", "coalescent",
        "fitness landscape", "speciation", "natural selection", "fixation", "gene drive",
        "adaptive dynamics", "mutation", "population genetics", "ecology", "ecological",
        "predator-prey", "coexistence", "biodiversity", "extinction", "microbiome",
    ]),
]

DISC_KO = {d_id: d_ko for d_id, d_ko, _ in DISC_RULES}

EPMC_BROAD_OPEN = (
    '("open question" OR "open problem" OR "unanswered question" OR "remains unknown" '
    'OR "remains unclear" OR "remains elusive" OR "poorly understood" '
    'OR "remains unresolved" OR "remains to be determined" OR "fundamental question")'
)

EPMC_DISC_QUERIES: list[tuple[str, str]] = [
    ("oncology", '(tumor OR tumour OR cancer OR carcinoma OR glioma OR leukemia OR metastasis OR oncology)'),
    ("stem-cells", '("stem cell" OR "stem cells" OR pluripotent OR organoid OR hematopoietic OR reprogramming OR progenitor OR differentiation)'),
    ("pharmacology", '(pharmacokinetic OR pharmacodynamic OR "drug resistance" OR "drug discovery" OR antibiotic OR inhibitor OR dosing OR chemotherapy OR toxicity)'),
    ("neuroscience", '(neuron OR neuronal OR cortex OR synaptic OR brain OR hippocampus OR epilepsy OR alzheimer OR parkinson OR neurodegeneration)'),
    ("biochemistry", '(enzyme OR phosphorylation OR metabolic OR metabolism OR "signaling pathway" OR autophagy OR mitochondria OR "protein folding" OR biochemical)'),
    ("genomics", '(genome OR genomic OR transcriptomic OR chromatin OR CRISPR OR epigenetics OR methylation OR splicing OR sequencing OR "single-cell")'),
    ("development", '(morphogenesis OR morphogen OR embryo OR embryonic OR gastrulation OR epithelial OR organogenesis OR "cell migration" OR "wound healing")'),
    ("immunology", '(immune OR "T cell" OR "B cell" OR antibody OR antigen OR cytokine OR macrophage OR autoimmune OR immunotherapy OR inflammation)'),
    ("physiology", '(cardiac OR myocardial OR arrhythmia OR circadian OR hemodynamic OR insulin OR glucose OR renal OR hepatic OR pulmonary OR homeostasis)'),
    ("clinical", '("clinical trial" OR biomarker OR prognosis OR diagnosis OR patient OR cohort OR "precision medicine" OR sepsis OR mortality OR survival)'),
    ("epidemiology", '(epidemic OR epidemiological OR pandemic OR outbreak OR transmission OR vaccination OR "infectious disease" OR malaria OR influenza OR tuberculosis)'),
    ("evolution", '(evolutionary OR speciation OR "natural selection" OR phylogenetic OR "population genetics" OR biodiversity OR ecology OR microbiome OR mutation)'),
]


def clean_ws(text: str) -> str:
    if not text:
        return ""
    text = html.unescape(text)
    text = re.sub(r"<[^>]+>", " ", text)
    return re.sub(r"\s+", " ", text).strip()


def norm_title(title: str) -> str:
    return re.sub(r"[^a-z0-9]+", "", (title or "").lower())


def split_sentences(text: str) -> list[str]:
    text = clean_ws(text)
    parts = re.split(r"(?<=[.!?])\s+(?=[A-Z($\\])", text)
    return [p.strip() for p in parts if len(p.strip()) > 15]


def make_slug(source_key: str, title: str, existing: set[str]) -> str:
    words = re.findall(r"[a-z0-9]+", title.lower())
    stop = {
        "a", "an", "the", "of", "in", "on", "for", "and", "or", "to", "with",
        "by", "from", "at", "as", "via", "using", "under", "into", "between",
        "toward", "towards", "study", "analysis", "role", "effect", "effects",
        "new", "novel", "review", "human", "cells", "cell",
    }
    picked = [w for w in words if w not in stop and len(w) > 1][:4]
    if not picked:
        picked = words[:4] or ["bio", "problem"]
    key_clean = re.sub(r"[^a-z0-9]+", "", source_key.lower())[-14:] or "ref"
    base = "-".join(picked)[:38].strip("-")
    slug = f"{base}-{key_clean}"
    slug = re.sub(r"-+", "-", slug).strip("-")
    if slug not in existing:
        return slug
    idx = 2
    while f"{slug}-{idx}" in existing:
        idx += 1
    return f"{slug}-{idx}"


def classify_discipline(title: str, abstract: str, hint: str) -> tuple[str, list[str]]:
    t_low = title.lower()
    text = f"{t_low} {t_low} {abstract.lower()}"
    scores: dict[str, int] = {}
    for d_id, _, kws in DISC_RULES:
        sc = 0
        for kw in kws:
            if kw in text:
                sc += 3 if kw in t_low else 1
        scores[d_id] = sc
    if scores.get(hint, 0) > 0:
        scores[hint] += 2
    ranked = sorted(scores.items(), key=lambda kv: (-kv[1], kv[0]))
    primary = ranked[0][0] if ranked[0][1] > 0 else hint
    cross = [d for d, sc in ranked if d != primary and sc >= 3][:2]
    return primary, cross


def fetch_epmc_page(query: str, page_size: int = 1000, cursor: str = "*") -> tuple[list[dict], str | None, int]:
    params = urllib.parse.urlencode({
        "query": query,
        "format": "json",
        "resultType": "core",
        "pageSize": page_size,
        "cursorMark": cursor,
    })
    url = f"https://www.ebi.ac.uk/europepmc/webservices/rest/search?{params}"
    last_exc: Exception | None = None
    for attempt in range(4):
        try:
            req = urllib.request.Request(
                url,
                headers={"User-Agent": "BioProblemsWorkbench/1.0 (https://bioproblems.org; mailto:dr-jun@users.noreply.github.com)"},
            )
            with urllib.request.urlopen(req, timeout=60) as resp:
                data = json.loads(resp.read().decode("utf-8"))
            rows = data.get("resultList", {}).get("result", []) or []
            next_cursor = data.get("nextCursorMark")
            if next_cursor == cursor:
                next_cursor = None
            return rows, next_cursor, int(data.get("hitCount", 0))
        except Exception as exc:
            last_exc = exc
            if attempt < 3:
                time.sleep(2.5 * (attempt + 1))
    assert last_exc is not None
    raise last_exc


def estimate_difficulty(title: str, abstract: str) -> int:
    text = f"{title} {abstract}".lower()
    score = 54
    if EXPLICIT_MATH_BONUS_RE.search(text):
        score += 12
    if any(k in text for k in ("pde", "free boundary", "nonlocal", "reaction-diffusion", "spde")):
        score += 10
    if any(k in text for k in ("conjecture", "open problem", "long-standing", "unsolved")):
        score += 8
    if any(k in text for k in ("clinical trial", "mechanism", "heterogeneity", "resistance", "single-cell")):
        score += 5
    return max(48, min(92, score))


def build_sql_pair(row: dict, hint: str, existing_ids: set[str], today: str) -> tuple[str, list[str], str] | None:
    title = clean_ws(row.get("title", "")).rstrip(".")
    abstract = clean_ws(row.get("abstractText", ""))
    if len(title) < 12 or len(abstract) < 180:
        return None
    if META_PAPER_REJECT_RE.search(title):
        return None
    blob = f"{title} {abstract}"
    if NON_BIO_REJECT_RE.search(blob):
        return None
    if not BIO_ANCHOR_RE.search(blob) or not BROAD_OPEN_RE.search(abstract):
        return None

    doi = (row.get("doi") or "").strip() or None
    pmid = (row.get("pmid") or "").strip() or None
    pmcid = (row.get("pmcid") or "").strip() or None
    if not (doi or pmid or pmcid):
        return None

    year_raw = str(row.get("pubYear") or "")
    year = int(year_raw[:4]) if len(year_raw) >= 4 and year_raw[:4].isdigit() else 2024
    if year < 2000 or year > 2027:
        return None

    authors: list[str] = []
    al = (row.get("authorList") or {}).get("author") or []
    for a in al[:6]:
        name = clean_ws(a.get("fullName") or f"{a.get('firstName', '')} {a.get('lastName', '')}")
        if name:
            authors.append(name)
    if not authors:
        astr = clean_ws(row.get("authorString") or "")
        if astr:
            authors = [p.strip().rstrip(".") for p in astr.split(",")[:5] if p.strip()]
    if not authors:
        authors = ["Europe PMC Contributors"]

    journal = clean_ws(
        (row.get("journalInfo") or {}).get("journal", {}).get("title")
        or row.get("journalTitle")
        or ("bioRxiv/medRxiv" if row.get("source") == "PPR" else "Europe PMC")
    )

    if doi:
        url = f"https://doi.org/{doi}"
        source_key = f"doi-{doi}"
        upstream_id = f"DOI:{doi}"
    elif pmid:
        url = f"https://europepmc.org/article/MED/{pmid}"
        source_key = f"pmid-{pmid}"
        upstream_id = f"PMID:{pmid}"
    else:
        url = f"https://europepmc.org/article/PMC/{pmcid}"
        source_key = f"pmc-{pmcid}"
        upstream_id = f"PMCID:{pmcid}"

    disc, cross = classify_discipline(title, abstract, hint)
    slug = make_slug(source_key, title, existing_ids)
    existing_ids.add(slug)

    first_author = authors[0]
    author_short = f"{first_author} et al." if len(authors) > 2 else " & ".join(authors)
    citation = f"{author_short} ({year}), {title}, {journal}"
    target_ref = f"{journal} · {f'PMID:{pmid}' if pmid else (pmcid or f'DOI:{doi}')}"[:96]

    sents = split_sentences(abstract)
    bio_en = " ".join(sents[:2]) if sents else abstract[:400]
    if len(bio_en) > 460:
        bio_en = bio_en[:457].rsplit(" ", 1)[0] + "..."

    open_en = ""
    for s in sents:
        if BROAD_OPEN_RE.search(s):
            open_en = s
            break
    if not open_en:
        open_en = sents[-1] if sents else f"Resolve the open biomedical mechanism posed in {title}."
    if len(open_en) > 340:
        open_en = open_en[:337].rsplit(" ", 1)[0] + "..."

    math_en = open_en
    for s in sents:
        if EXPLICIT_MATH_BONUS_RE.search(s):
            math_en = s[:360]
            break

    disc_ko = DISC_KO[disc]
    diff = estimate_difficulty(title, abstract)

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
            "citation": citation[:240],
            "authors": authors[:5],
            "year": year,
            "doi": doi,
            "arxiv": None,
            "url": url,
            "target_ref": target_ref,
        },
        "biological_context": bio_en,
        "biological_context_ko": f"[{disc_ko}] 원논문({author_short}, {year}) 생물학·임상 맥락: {bio_en}",
        "mathematical_statement": math_en,
        "equations": [],
        "open_question": open_en,
        "open_question_ko": f"원 논문 미해결 질문: {open_en}",
        "non_vacuity": {
            "checked": False,
            "witness_summary": "Primary biomedical literature open question; formalization and explicit positive parameter witness pending L1/L2 contribution.",
        },
        "artifacts": {
            "lean_statement": None,
            "lean_reductions": [],
            "lean_proofs": [],
            "certificate_script": None,
            "certificate_json": None,
        },
        "reduction_tree": [
            {
                "id": "root",
                "parent": None,
                "label": open_en[:180],
                "label_ko": f"[{disc_ko}] 미해결 목표: {open_en[:140]}",
                "status": "open",
                "tier": "open",
                "artifact": None,
                "note": f"Harvested from {url} ({target_ref}). Ready for L3 reduction, L2 certificate, or L1 Lean 4 formalization.",
            }
        ],
        "contributors": [{"handle": "dr-jun", "role": "curator"}],
        "provenance": {
            "kind": "seed_open",
            "upstream_source": "europepmc",
            "upstream_id": upstream_id,
            "upstream_url": url,
            "note": "Primary peer-reviewed / preprint biomedical open question indexed from Europe PMC (PubMed/PMC/bioRxiv/medRxiv).",
        },
        "created_at": today,
        "updated_at": today,
        "embedded_artifacts": {
            "lean_statement_code": None,
            "lean_proof_codes": [],
            "certificate_code": None,
            "certificate_payload": None,
        },
    }
    detail_json = json.dumps(detail_rec, separators=(",", ":"), ensure_ascii=False)

    prob_sql = (
        "INSERT OR IGNORE INTO problems ("
        "id,title,title_ko,discipline,cross_disciplines,status,verification_tier,"
        "provenance_kind,difficulty,year,doi,arxiv,url,target_ref,citation,authors,"
        "biological_context,biological_context_ko,open_question,open_question_ko,"
        "non_vacuity_checked,reduction_statuses,reduction_count,has_lean_proof,"
        "tier_rank,status_rank,detail_json"
        ") VALUES ("
        f"{sync_d1.sql_str(slug)},{sync_d1.sql_str(title)},'',"
        f"{sync_d1.sql_str(disc)},{sync_d1.sql_str(json.dumps(cross, separators=(',', ':')))},"
        "'open','open','seed_open',"
        f"{diff},{year},{sync_d1.sql_str(doi)},NULL,{sync_d1.sql_str(url)},"
        f"{sync_d1.sql_str(target_ref)},{sync_d1.sql_str(citation[:240])},"
        f"{sync_d1.sql_str(json.dumps(authors[:2], separators=(',', ':'), ensure_ascii=False))},"
        f"{sync_d1.sql_str(sync_d1.trunc(bio_en, 210))},'',"
        f"{sync_d1.sql_str(sync_d1.trunc(open_en, 210))},'',"
        "0,'[\"open\"]',1,0,3,3,"
        f"{sync_d1.sql_str(detail_json)}"
        ");"
    )
    cross_sqls = [
        f"INSERT OR IGNORE INTO problem_cross_disciplines (discipline, problem_id) VALUES ({sync_d1.sql_str(cd)}, {sync_d1.sql_str(slug)});"
        for cd in cross
    ]
    return prob_sql, cross_sqls, disc


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--db", default="bioproblems-db")
    parser.add_argument("--target", type=int, default=110000, help="Target total live problems in D1")
    parser.add_argument("--per-discipline-cap", type=int, default=10000, help="Max total problems per discipline")
    parser.add_argument("--pages-per-disc", type=int, default=12, help="Max 1000-row Europe PMC cursor pages per discipline")
    parser.add_argument("--workers", type=int, default=4, help="Concurrent Europe PMC discipline fetch workers")
    parser.add_argument("--batch-size", type=int, default=2500, help="Rows per D1 bulk SQL upload file")
    parser.add_argument("--only-discs", type=str, default="", help="Comma-separated discipline subset")
    parser.add_argument("--year-min", type=int, default=2010, help="Minimum publication year")
    parser.add_argument("--year-max", type=int, default=2026, help="Maximum publication year")
    parser.add_argument("--skip-d1-dedup", action="store_true", help="Rely on D1 INSERT OR IGNORE primary key dedup for fast top-ups")
    args = parser.parse_args()
    disc_filter = {d.strip() for d in args.only_discs.split(",") if d.strip()}

    wrangler = sync_d1.find_wrangler()
    today = datetime.now(timezone.utc).strftime("%Y-%m-%d")

    # Fetch existing IDs & counts from live D1 so runs are 100% resumable and duplicate-free
    print("Querying current live D1 state for deduplication...", flush=True)
    disc_rows = sync_d1.run_d1_json(
        wrangler, args.db, "SELECT discipline, COUNT(*) AS cnt FROM problems GROUP BY discipline;", remote=True
    )
    disc_counts: dict[str, int] = {d_id: 0 for d_id, _, _ in DISC_RULES}
    for r in disc_rows:
        disc_counts[r["discipline"]] = int(r["cnt"])
    start_total = sum(disc_counts.values())
    print(f"Live D1 starting total: {start_total:,d} | target: {args.target:,d}", flush=True)
    if start_total >= args.target:
        print("Target already reached.")
        return 0

    existing_ids: set[str] = set()
    seen_dois: set[str] = set()
    seen_titles: set[str] = set()
    # Seed dedup sets from local files quickly + existing D1 IDs/DOIs
    for rec in sync_d1.load_local_records():
        existing_ids.add(rec["id"])
        seen_titles.add(norm_title(rec.get("title", "")))
        if rec.get("source", {}).get("doi"):
            seen_dois.add(rec["source"]["doi"].strip().lower())

    # Also query existing D1 DOIs/IDs if D1 has extra rows beyond local files
    if not args.skip_d1_dedup and start_total > len(existing_ids):
        offset = 0
        while True:
            rows = sync_d1.run_d1_json(
                wrangler, args.db, f"SELECT id, doi, title FROM problems LIMIT 15000 OFFSET {offset};", remote=True
            )
            if not rows:
                break
            for r in rows:
                existing_ids.add(r["id"])
                if r.get("doi"):
                    seen_dois.add(str(r["doi"]).strip().lower())
                if r.get("title"):
                    seen_titles.add(norm_title(str(r["title"])))
            offset += len(rows)
            if len(rows) < 15000:
                break

    lock = threading.Lock()
    upload_q: queue.Queue[tuple[list[str], list[str]] | None] = queue.Queue(maxsize=6)
    buf_probs: list[str] = []
    buf_cross: list[str] = []
    stats = {"accepted": 0, "uploaded": 0, "batches": 0, "errors": 0}
    stop_event = threading.Event()

    def uploader_worker(tmpdir: Path) -> None:
        batch_num = 0
        while True:
            item = upload_q.get()
            if item is None:
                upload_q.task_done()
                break
            probs, crosses = item
            batch_num += 1
            fp = tmpdir / f"ingest_{batch_num:04d}.sql"
            fp.write_text("\n".join(probs + crosses) + "\n", encoding="utf-8")
            mb = fp.stat().st_size / 1024 / 1024
            try:
                t0 = time.time()
                sync_d1.run_d1_file(wrangler, args.db, fp, remote=True)
                dt = time.time() - t0
                stats["uploaded"] += len(probs)
                stats["batches"] += 1
                print(
                    f"  [D1 UPLOAD #{batch_num:03d}] +{len(probs):,d} rows ({mb:.2f} MB) in {dt:.1f}s | live_est={start_total + stats['uploaded']:,d}",
                    flush=True,
                )
            except Exception as exc:
                stats["errors"] += 1
                print(f"  [D1 UPLOAD #{batch_num:03d}] WARN: {exc}", file=sys.stderr, flush=True)
            finally:
                try:
                    fp.unlink()
                except OSError:
                    pass
                upload_q.task_done()

    def flush_locked(force: bool = False) -> None:
        if len(buf_probs) >= args.batch_size or (force and buf_probs):
            batch_p = list(buf_probs)
            batch_c = list(buf_cross)
            buf_probs.clear()
            buf_cross.clear()
            upload_q.put((batch_p, batch_c))

    def fetch_discipline(disc: str, d_clause: str) -> None:
        query = f"TITLE_ABS:{EPMC_BROAD_OPEN} AND TITLE_ABS:{d_clause} AND HAS_ABSTRACT:Y AND PUB_YEAR:[{args.year_min} TO {args.year_max}]"
        cursor: str | None = "*"
        disc_added = 0
        for page in range(1, args.pages_per_disc + 1):
            if stop_event.is_set() or not cursor:
                break
            with lock:
                if start_total + stats["accepted"] >= args.target:
                    stop_event.set()
                    break
                if disc_counts[disc] >= args.per_discipline_cap:
                    break
            try:
                rows, cursor, hit_count = fetch_epmc_page(query, page_size=1000, cursor=cursor)
            except Exception as exc:
                print(f"  [EPMC {disc:13s} p{page:02d}] WARN: {exc}", file=sys.stderr, flush=True)
                break
            if not rows:
                break

            page_kept = 0
            for row in rows:
                if stop_event.is_set():
                    break
                doi = (row.get("doi") or "").strip().lower()
                tnorm = norm_title(clean_ws(row.get("title", "")).rstrip("."))
                if not tnorm:
                    continue
                with lock:
                    if start_total + stats["accepted"] >= args.target:
                        stop_event.set()
                        break
                    if tnorm in seen_titles or (doi and doi in seen_dois):
                        continue
                    built = build_sql_pair(row, disc, existing_ids, today)
                    if not built:
                        continue
                    prob_sql, cross_sqls, assigned_disc = built
                    if disc_counts[assigned_disc] >= args.per_discipline_cap:
                        continue
                    seen_titles.add(tnorm)
                    if doi:
                        seen_dois.add(doi)
                    disc_counts[assigned_disc] += 1
                    stats["accepted"] += 1
                    disc_added += 1
                    page_kept += 1
                    buf_probs.append(prob_sql)
                    buf_cross.extend(cross_sqls)
                    if len(buf_probs) >= args.batch_size:
                        flush_locked(force=False)

            print(
                f"  [EPMC {disc:13s} p{page:02d}/{args.pages_per_disc:02d}] hits={hit_count:6,d} kept=+{page_kept:3d} | total_accepted={stats['accepted']:6,d} ({disc}={disc_counts[disc]:,d})",
                flush=True,
            )
            if len(rows) < 1000:
                break
            time.sleep(0.25)

    with tempfile.TemporaryDirectory(prefix="bp-d1-ingest-") as tmpdir_str:
        tmpdir = Path(tmpdir_str)
        up_thread = threading.Thread(target=uploader_worker, args=(tmpdir,), daemon=True)
        up_thread.start()

        with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as ex:
            active_queries = [(d, clause) for d, clause in EPMC_DISC_QUERIES if not disc_filter or d in disc_filter]
            futs = [ex.submit(fetch_discipline, d, clause) for d, clause in active_queries]
            for f in concurrent.futures.as_completed(futs):
                try:
                    f.result()
                except Exception as exc:
                    print(f"Worker error: {exc}", file=sys.stderr, flush=True)

        with lock:
            flush_locked(force=True)
        upload_q.put(None)
        upload_q.join()
        up_thread.join()

    print(
        f"\nIngest batches complete: accepted={stats['accepted']:,d}, uploaded={stats['uploaded']:,d}, errors={stats['errors']}.",
        flush=True,
    )
    print("Rebuilding D1 FTS5 full-text search index and live meta stats...", flush=True)
    sync_d1.refresh_meta_and_fts(wrangler, args.db, remote=True, rebuild_fts=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
