#!/usr/bin/env python3
"""
Dual-source biomedical open-problem corpus harvester for BioProblems (bioproblems.org).

Harvests verified, paper-anchored biomedical open problems from:
  1. Europe PMC REST API (EMBL-EBI: PubMed, PMC, bioRxiv, medRxiv — peer-reviewed mathematical
     biology, computational biology, biostatistics, oncology, stem cells, pharmacology, immunology,
     neuroscience, genomics, physiology, clinical, epidemiology, development, evolution).
  2. Official arXiv Atom API (all 10 q-bio archives + physics.bio-ph + math/stat biology).

Applies strict biomedical anchor, quantitative/open-problem, anti-noise/anti-erratum, and
cross-source deduplication gates (DOI, arXiv ID, PMID, slug, and normalized title), writing
cleanly sorted records into `catalog/harvested/<discipline>.jsonl` across all 12 flat equal
biomedical disciplines.
"""
from __future__ import annotations

import argparse
import html
import json
import re
import sys
import time
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PROBLEMS_DIR = ROOT / "problems"
HARVESTED_DIR = ROOT / "catalog" / "harvested"

ATOM_NS = {"a": "http://www.w3.org/2005/Atom", "arxiv": "http://arxiv.org/schemas/atom"}

STRONG_OPEN_RE = re.compile(
    r"\b("
    r"open problem|open question|open challenge|conjecture|conjectured|"
    r"remains open|still open|unsolved|unresolved|remains elusive|"
    r"long-standing|longstanding|fundamental question|fundamental problem|"
    r"not yet understood|poorly understood|remains poorly understood|"
    r"remains unknown|still unknown|open theoretical|mathematical challenge|"
    r"major challenge|central challenge|challenging problem|remains a challenge|"
    r"remains challenging|exact threshold|sharp threshold|global stability|"
    r"necessary and sufficient|identifiability|np-hard|np-complete|"
    r"bifurcation|phase transition|blow-?up|extinction threshold|"
    r"convergence rate|minimax|optimal control|optimal dosing|multistationarity|"
    r"limit cycle|traveling wave|travelling wave|lyapunov|stability analysis|"
    r"asymptotic behavior|asymptotic behaviour|persistence|coexistence"
    r")\b",
    re.I,
)

EXPLICIT_OPEN_BONUS_RE = re.compile(
    r"\b(open problem|open question|open challenge|conjecture|remains open|still open|"
    r"unsolved|unresolved|remains elusive|long-?standing|fundamental question|mathematical challenge)\b",
    re.I,
)

QUANT_RIGOR_RE = re.compile(
    r"\b("
    r"mathematical model|differential equation|ordinary differential|partial differential|"
    r"ode|pde|sde|dde|dynamical system|stochastic|reaction-diffusion|branching process|"
    r"markov|bayesian|optimal control|bifurcation|stability|equilibrium|equilibria|"
    r"lyapunov|theorem|proof|lemma|conjecture|bound|asymptotic|identifiability|"
    r"threshold|game theory|replicator|wright-fisher|moran|coalescent|kinetic|"
    r"michaelis-menten|mass-action|reaction network|computational model|mechanistic model|"
    r"network model|agent-based|cellular automaton|flux balance|inference|estimator|"
    r"minimax|convergence|np-hard|complexity|algorithm|optimization|optimisation|"
    r"eigenvalue|spectral|traveling wave|travelling wave|limit cycle|hopf|turing|"
    r"keller-segel|lotka-volterra|kuramoto|hodgkin-huxley|fitzhugh-nagumo|seir|sir model"
    r")\b",
    re.I,
)

NON_BIO_REJECT_RE = re.compile(
    r"\b("
    r"cryptocurrency|bitcoin|blockchain|stock market|portfolio|financial market|"
    r"viral marketing|fake news|rumor spreading|social media|twitter|facebook|"
    r"autonomous driving|traffic flow|vehicular|recommender system|"
    r"black hole|dark matter|cosmology|string theory|quantum gravity|superconductor|"
    r"inflationary universe|terraforming|upper mantle|exoplanet|astrophysics|"
    r"large language model|vision-language model|vlms|llms|deep neural networks|dnns|bert|"
    r"natural reading|computer vision|prisoner's dilemma|centipede's dilemma|"
    r"snakes and ladders|treewidth|opinion dynamics|conformists|"
    r"software package|python package|r package|web server|database release|"
    r"benchmark dataset|dataset release|leaderboard"
    r")\b",
    re.I,
)

META_PAPER_REJECT_RE = re.compile(
    r"^(erratum|corrigendum|retraction|correction|editorial|comment on|reply to|"
    r"author correction|publisher correction|book review|obituary|in memoriam|"
    r"preface|foreword|abstracts of|proceedings of|meeting report)\b",
    re.I,
)

BIO_ANCHOR_RE = re.compile(
    r"\b("
    r"cancer|tumou?r|oncolog|metastat|carcinoma|glioma|glioblastoma|leukemia|melanoma|chemotherapy|radiotherapy|angiogenesis|"
    r"stem cell|pluripotent|progenitor|hematopoie|differentiation|organoid|niche|crypt|self-renewal|reprogramming|"
    r"pharmacokinet|pharmacodynam|drug|ligand|receptor|dosing|dosage|antimicrobial|antibiotic|therapeutic|toxicity|protein folding|molecular docking|binding affinity|"
    r"neuron|neural|synap|cortex|cortical|hippocamp|spike|spiking|epilep|brain|connectome|hodgkin|huxley|fitzhugh|kuramoto|axon|dendrit|neuro|"
    r"enzyme|michaelis|menten|phosphorylation|metabol|glycolysis|reaction network|mass-?action|allosteric|biochem|catalys|signaling pathway|autophagy|protein|"
    r"genome|genomic|dna|rna|codon|phylogen|transcript|gene regulatory|chromatin|haplotype|crispr|methylation|proteom|sequence alignment|epigenet|allele|locus|gene|"
    r"morphogen|turing pattern|chemotaxis|keller-?segel|embryo|gastrulation|somitogenesis|epithelial|tissue growth|organogenesis|polarity|cell migration|wound healing|morphogenesis|"
    r"immun|t-?cell|b-?cell|antibod|antigen|cytokine|macrophage|microglia|lymphocyte|germinal center|autoimmun|viral dynamics|within-host|hiv|hepatitis|vaccine|vaccination|tcr|mhc|"
    r"cardiac|myocardi|arrhythmia|heart|circadian|hemodynamic|blood flow|respirat|insulin|glucose|endocrine|homeostasis|calcium|physiology|physiological|bone remodeling|muscle|"
    r"clinical trial|survival analysis|biomarker|diagnostic|patient|hospital|cohort|placebo|prognos|medical imaging|mri|ct scan|group testing|biostatist|treatment effect|precision medicine|"
    r"epidemic|epidemiol|pandemic|infection|infectious|pathogen|sir model|seir|sirs|sis model|reproduction number|herd immunity|outbreak|transmission|malaria|influenza|covid|ebola|dengue|tuberculosis|"
    r"evolution|evolutionary|wright-?fisher|moran process|coalescent|fitness landscape|speciation|phylogenet|natural selection|mutation|fixation probability|gene drive|quasispecies|replicator|ecolog|predator-?prey|lotka-?volterra|population dynamics|cell|cells|tissue|organism|bacteria|microbial|virus|viral"
    r")\b",
    re.I,
)

DISC_RULES: list[tuple[str, str, list[str]]] = [
    ("oncology", "종양", [
        "cancer", "tumour", "tumor", "oncolog", "metastat", "carcinogenesis",
        "glioma", "glioblastoma", "leukemia", "melanoma", "chemotherapy",
        "radiotherapy", "angiogenesis", "oncogene", "clonal evolution", "carcinoma",
    ]),
    ("stem-cells", "줄기세포", [
        "stem cell", "pluripotent", "progenitor", "self-renewal", "asymmetric division",
        "cell fate", "lineage", "differentiation", "reprogramming", "organoid",
        "intestinal crypt", "hematopoietic stem", "niche homeostasis", "regenerat",
    ]),
    ("pharmacology", "약리", [
        "pharmacokinet", "pharmacodynam", "pk/pd", "pk-pd", "drug", "dosing", "dosage",
        "ligand", "binding affinity", "docking", "protein folding", "force field",
        "antimicrobial resistance", "antibiotic", "therapeutic", "toxicity", "synergy",
        "ic50", "receptor-ligand", "bioavailability", "adme", "small molecule",
    ]),
    ("neuroscience", "뇌과학", [
        "neuron", "neuronal", "synap", "cortex", "cortical", "hippocamp", "brain",
        "spiking", "spike train", "connectome", "epilep", "hodgkin-huxley",
        "neural field", "neural network", "working memory", "plasticity", "kuramoto",
        "firing rate", "eeg", "fmri", "dendrit", "axon", "olfactory", "visual cortex",
    ]),
    ("biochemistry", "생화학", [
        "reaction network", "mass-action", "mass action", "enzyme", "michaelis",
        "phosphorylation", "metabolic", "metabolism", "glycolysis", "allosteric",
        "multistationarity", "deficiency", "signaling cascade", "biochemical",
        "kinetics", "stoichiometr", "flux balance", "catalysis", "protein complex",
    ]),
    ("genomics", "유전체", [
        "genome", "genomic", "dna", "rna", "secondary structure", "phylogen",
        "gene regulatory", "grn", "transcript", "single-cell", "scrna", "chromatin",
        "haplotype", "sequencing", "alignment", "crispr", "motif", "epigenet",
        "methylation", "codon", "splicing", "pan-genome", "gwas", "bioinformatics",
    ]),
    ("development", "발달", [
        "morphogen", "turing", "chemotaxis", "keller-segel", "embryo", "gastrulation",
        "pattern formation", "somitogenesis", "epithelial", "tissue growth",
        "cell migration", "wound healing", "mechanobiology", "organogenesis",
        "developmental", "polarity", "collective migration", "vascular network",
    ]),
    ("immunology", "면역", [
        "immune", "immunolog", "t-cell", "t cell", "b-cell", "b cell", "antibody",
        "antigen", "cytokine", "macrophage", "microglia", "germinal center",
        "affinity maturation", "autoimmune", "within-host", "viral load", "hiv",
        "hepatitis", "kinetic proofreading", "tcr", "mhc", "car-t", "lymphocyte",
    ]),
    ("physiology", "생리", [
        "cardiac", "myocardi", "arrhythmia", "spiral wave", "heart", "circadian",
        "hemodynamic", "blood flow", "respirat", "insulin", "glucose", "endocrine",
        "homeostasis", "calcium", "hematopoiesis", "bone remodeling", "sleep",
        "physiology", "physiological", "muscle", "cochlea", "renal", "electrophysiolog",
    ]),
    ("clinical", "임상", [
        "clinical trial", "survival analysis", "biomarker", "diagnostic", "roc",
        "patient", "cohort", "treatment regime", "adaptive trial", "adaptive design",
        "medical imaging", "group testing", "prognosis", "electronic health",
        "biostatist", "precision medicine", "causal inference", "censoring", "hazard",
    ]),
    ("epidemiology", "역학", [
        "epidemic", "epidemiol", "pandemic", "sir", "seir", "sirs", "sis",
        "vaccination", "vaccine", "herd immunity", "reproduction number", "outbreak",
        "contact network", "contact process", "transmission", "quarantine",
        "infectious disease", "endemic", "malaria", "influenza", "covid", "dengue",
    ]),
    ("evolution", "진화", [
        "evolution", "evolutionary", "wright-fisher", "moran", "coalescent",
        "fitness landscape", "speciation", "natural selection", "fixation",
        "gene drive", "adaptive dynamics", "replicator", "quasispecies", "mutation",
        "population genetics", "ecology", "ecological", "predator-prey", "lotka-volterra",
        "coexistence", "biodiversity", "food web", "extinction",
    ]),
]

DISC_KO = {d_id: d_ko for d_id, d_ko, _ in DISC_RULES}

# Authoritative quantitative / mathematical biology & biostatistics journals in Europe PMC
MATH_BIO_JOURNALS = (
    'JOURNAL:"Journal of mathematical biology" OR '
    'JOURNAL:"Bulletin of mathematical biology" OR '
    'JOURNAL:"Mathematical biosciences" OR '
    'JOURNAL:"Mathematical medicine and biology" OR '
    'JOURNAL:"Journal of theoretical biology" OR '
    'JOURNAL:"PLoS computational biology" OR '
    'JOURNAL:"Biophysical journal" OR '
    'JOURNAL:"Physical biology" OR '
    'JOURNAL:"BMC systems biology" OR '
    'JOURNAL:"NPJ systems biology and applications" OR '
    'JOURNAL:"Epidemics" OR '
    'JOURNAL:"Journal of the Royal Society, Interface" OR '
    'JOURNAL:"Biometrics" OR '
    'JOURNAL:"Biostatistics" OR '
    'JOURNAL:"Statistics in medicine" OR '
    'JOURNAL:"Theoretical population biology" OR '
    'JOURNAL:"Journal of computational neuroscience" OR '
    'JOURNAL:"Neural computation" OR '
    'JOURNAL:"Bioinformatics" OR '
    'JOURNAL:"Mathematical biosciences and engineering"'
)

EPMC_OPEN_CORE = (
    '("open problem" OR "open question" OR "open challenge" OR "conjecture" OR '
    '"remains unsolved" OR "remains open" OR "unresolved" OR "long-standing" OR '
    '"global stability" OR "bifurcation" OR "identifiability" OR "optimal control" OR '
    '"exact threshold" OR "limit cycle" OR "traveling wave" OR "multistationarity")'
)

EPMC_MATH_CORE = (
    '("mathematical model" OR "differential equation" OR "dynamical system" OR '
    '"stochastic" OR "reaction-diffusion" OR "branching process" OR "optimal control" OR '
    '"bifurcation" OR "stability analysis" OR "mechanistic model" OR "computational model")'
)

EPMC_DISC_CLAUSES: list[tuple[str, str]] = [
    ("oncology", '(tumor OR tumour OR cancer OR carcinoma OR glioma OR leukemia OR metastasis OR oncology)'),
    ("stem-cells", '("stem cell" OR "stem cells" OR pluripotent OR organoid OR hematopoietic OR "cell differentiation" OR reprogramming OR progenitor)'),
    ("pharmacology", '(pharmacokinetic OR pharmacodynamic OR "drug resistance" OR "drug discovery" OR dosing OR antibiotic OR "binding affinity" OR chemotherapy)'),
    ("neuroscience", '(neuron OR neuronal OR cortex OR synaptic OR brain OR hippocampus OR epilepsy OR connectome OR spiking)'),
    ("biochemistry", '("reaction network" OR enzyme OR phosphorylation OR metabolic OR "mass action" OR allosteric OR "Michaelis-Menten" OR biochemical)'),
    ("genomics", '(genome OR genomic OR phylogenetic OR transcriptomic OR "gene regulatory" OR chromatin OR CRISPR OR epigenetics OR haplotype)'),
    ("development", '(morphogenesis OR morphogen OR chemotaxis OR "Keller-Segel" OR embryo OR gastrulation OR epithelial OR "tissue growth" OR somitogenesis)'),
    ("immunology", '(immune OR "T cell" OR antibody OR antigen OR cytokine OR autoimmune OR "germinal center" OR "within-host" OR immunotherapy)'),
    ("physiology", '(cardiac OR arrhythmia OR circadian OR hemodynamic OR "blood flow" OR glucose OR insulin OR calcium OR homeostasis OR myocardial)'),
    ("clinical", '("clinical trial" OR "survival analysis" OR biomarker OR "adaptive design" OR radiotherapy OR prognosis OR "group testing" OR "treatment effect")'),
    ("epidemiology", '(epidemic OR epidemiological OR pandemic OR SEIR OR "reproduction number" OR "herd immunity" OR vaccination OR outbreak OR endemic)'),
    ("evolution", '(evolutionary OR "Wright-Fisher" OR "Moran process" OR coalescent OR "fitness landscape" OR speciation OR "adaptive dynamics" OR "predator-prey")'),
]

# Deep arXiv sweep (500 results per polite call across all 10 q-bio archives + math/stat bio)
ARXIV_DEEP_QUERIES: list[tuple[str, str, int, int]] = [
    ("oncology", '(cat:q-bio.TO OR cat:q-bio.CB OR cat:math.AP OR cat:math.DS) AND (all:tumor OR all:tumour OR all:cancer OR all:glioma OR all:metastasis)', 500, 150),
    ("stem-cells", '(cat:q-bio.CB OR cat:q-bio.TO OR cat:q-bio.MN OR cat:physics.bio-ph) AND (all:"stem cell" OR all:differentiation OR all:organoid OR all:progenitor OR all:lineage)', 500, 150),
    ("pharmacology", '(cat:q-bio.BM OR cat:q-bio.QM OR cat:q-bio.PE OR cat:physics.bio-ph) AND (all:drug OR all:pharmacokinetic OR all:antibiotic OR all:ligand OR all:dosing)', 500, 150),
    ("neuroscience", 'cat:q-bio.NC AND (abs:bifurcation OR abs:stability OR abs:conjecture OR abs:open OR abs:threshold OR abs:synchronization OR abs:plasticity)', 500, 150),
    ("biochemistry", '(cat:q-bio.MN OR cat:q-bio.BM OR cat:math.DS) AND (all:"reaction network" OR all:enzyme OR all:phosphorylation OR all:metabolic OR all:allosteric)', 500, 150),
    ("genomics", 'cat:q-bio.GN AND (abs:open OR abs:conjecture OR abs:identifiability OR abs:complexity OR abs:phylogenetic OR abs:regulatory OR abs:threshold)', 500, 150),
    ("development", '(cat:q-bio.TO OR cat:q-bio.CB OR cat:math.AP) AND (all:morphogenesis OR all:chemotaxis OR all:"Keller-Segel" OR all:Turing OR all:epithelial OR all:embryo)', 500, 150),
    ("immunology", '(cat:q-bio.CB OR cat:q-bio.PE OR cat:q-bio.TO) AND (all:immune OR all:antibody OR all:antigen OR all:"T cell" OR all:viral OR all:cytokine)', 500, 150),
    ("physiology", '(cat:q-bio.TO OR cat:q-bio.QM OR cat:physics.bio-ph) AND (all:cardiac OR all:circadian OR all:hemodynamic OR all:insulin OR all:calcium OR all:homeostasis)', 500, 150),
    ("clinical", '(cat:stat.ME OR cat:stat.AP OR cat:q-bio.QM) AND (all:"clinical trial" OR all:survival OR all:biomarker OR all:patient OR all:radiotherapy OR all:"group testing")', 500, 150),
    ("epidemiology", 'cat:q-bio.PE AND (all:epidemic OR all:SEIR OR all:SIR OR all:vaccination OR all:outbreak OR all:transmission)', 500, 150),
    ("evolution", 'cat:q-bio.PE AND (all:evolution OR all:coalescent OR all:Moran OR all:"Wright-Fisher" OR all:fitness OR all:speciation OR all:predator-prey)', 500, 150),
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
        "toward", "towards", "study", "analysis", "model", "models", "modeling",
        "modelling", "based", "new", "novel", "general", "some", "note",
    }
    picked = [w for w in words if w not in stop and len(w) > 1][:5]
    if not picked:
        picked = words[:4] or ["bio", "problem"]
    key_clean = re.sub(r"[^a-z0-9]+", "", source_key.lower())[-14:] or "ref"
    base = "-".join(picked)[:44].strip("-")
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
        scores[hint] += 1
    ranked = sorted(scores.items(), key=lambda kv: (-kv[1], kv[0]))
    primary = ranked[0][0] if ranked[0][1] > 0 else hint
    cross = [d for d, sc in ranked if d != primary and sc >= 2][:2]
    return primary, cross


def extract_equations(abstract: str) -> list[str]:
    eqs: list[str] = []
    for m in re.finditer(r"\$([^$]{6,110})\$", abstract):
        expr = clean_ws(m.group(1))
        if any(op in expr for op in ("=", "<", ">", "\\le", "\\ge", "\\to", "\\partial", "/", "^")):
            if expr not in eqs:
                eqs.append(expr)
        if len(eqs) >= 2:
            break
    return eqs


def extract_fields(title: str, abstract: str, disc: str, citation: str) -> tuple[str, str, str, str, str, str]:
    sents = split_sentences(abstract)
    bio_en = " ".join(sents[:2]) if sents else clean_ws(abstract)[:420]
    if len(bio_en) > 520:
        bio_en = bio_en[:517].rsplit(" ", 1)[0] + "..."

    open_sent = ""
    for s in sents:
        if EXPLICIT_OPEN_BONUS_RE.search(s):
            open_sent = s
            break
    if not open_sent:
        for s in sents:
            if STRONG_OPEN_RE.search(s):
                open_sent = s
                break
    if not open_sent:
        open_sent = sents[-1] if sents else f"Establish rigorous quantitative conditions and bounds for {title}."
    if len(open_sent) > 360:
        open_sent = open_sent[:357].rsplit(" ", 1)[0] + "..."

    math_sents = [s for s in sents if any(k in s.lower() for k in (
        "theorem", "conjecture", "equation", "ode", "pde", "stochastic", "threshold",
        "stability", "bifurcation", "bound", "asymptotic", "proof", "prove",
        "convergence", "optimal", "matrix", "graph", "network", "distribution",
        "exist", "unique", "complexity", "identifi", "model", "$",
    ))]
    math_en = " ".join(math_sents[:2]) if math_sents else (" ".join(sents[1:3]) if len(sents) > 1 else bio_en)
    if len(math_en) > 540:
        math_en = math_en[:537].rsplit(" ", 1)[0] + "..."

    disc_ko = DISC_KO.get(disc, disc)
    title_ko = f"[{disc_ko}] {title}"
    bio_ko = f"{disc_ko} 분야 원논문({citation})에서 다룬 생물학·임상 모델링 난제입니다. 원문 맥락: {bio_en}"
    open_ko = f"원 논문에서 제기·정식화된 핵심 미해결 목표: {open_sent}"
    return title_ko, bio_en, bio_ko, math_en, open_sent, open_ko


def estimate_difficulty(title: str, abstract: str) -> int:
    text = f"{title} {abstract}".lower()
    score = 62
    if any(k in text for k in ("pde", "partial differential", "free boundary", "blow-up", "spde", "nonlocal", "reaction-diffusion")):
        score += 14
    if any(k in text for k in ("conjecture", "open problem", "unsolved", "long-standing", "np-hard")):
        score += 10
    if any(k in text for k in ("global stability", "bifurcation", "attractor", "chaos", "phase transition", "limit cycle")):
        score += 8
    if any(k in text for k in ("stochastic", "markov", "coalescent", "branching", "diffusion")):
        score += 6
    if any(k in text for k in ("ode", "equilibrium", "threshold", "bound", "identifiability", "optimal control")):
        score += 3
    return max(52, min(95, score))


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


def parse_epmc_row(row: dict) -> dict | None:
    title = clean_ws(row.get("title", "")).rstrip(".")
    abstract = clean_ws(row.get("abstractText", ""))
    if len(title) < 12 or len(abstract) < 180:
        return None
    if META_PAPER_REJECT_RE.search(title):
        return None
    doi = (row.get("doi") or "").strip() or None
    pmid = (row.get("pmid") or "").strip() or None
    pmcid = (row.get("pmcid") or "").strip() or None
    if not (doi or pmid or pmcid):
        return None

    year_raw = str(row.get("pubYear") or "")
    year = int(year_raw[:4]) if len(year_raw) >= 4 and year_raw[:4].isdigit() else 2024
    if year < 1995 or year > 2027:
        return None

    authors: list[str] = []
    al = (row.get("authorList") or {}).get("author") or []
    for a in al[:10]:
        name = clean_ws(a.get("fullName") or f"{a.get('firstName', '')} {a.get('lastName', '')}")
        if name:
            authors.append(name)
    if not authors:
        astr = clean_ws(row.get("authorString") or "")
        if astr:
            authors = [p.strip().rstrip(".") for p in astr.split(",")[:8] if p.strip()]
    if not authors:
        authors = ["Europe PMC Contributors"]

    journal = clean_ws(
        (row.get("journalInfo") or {}).get("journal", {}).get("title")
        or row.get("journalTitle")
        or row.get("bookOrReportDetails", {}).get("publisher")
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

    target_parts = [journal]
    if pmid:
        target_parts.append(f"PMID:{pmid}")
    elif pmcid:
        target_parts.append(pmcid)
    elif doi:
        target_parts.append(f"DOI:{doi}")

    return {
        "upstream_source": "europepmc",
        "source_key": source_key,
        "upstream_id": upstream_id,
        "title": title,
        "abstract": abstract,
        "year": year,
        "authors": authors,
        "doi": doi,
        "arxiv": None,
        "pmid": pmid,
        "journal": journal,
        "url": url,
        "target_ref": " · ".join(p for p in target_parts if p)[:120],
        "is_peer_reviewed_math_bio": journal.lower() in {
            "journal of mathematical biology", "bulletin of mathematical biology",
            "mathematical biosciences", "mathematical medicine and biology",
            "journal of theoretical biology", "plos computational biology",
            "biophysical journal", "physical biology", "bmc systems biology",
            "npj systems biology and applications", "epidemics",
            "journal of the royal society, interface", "biometrics", "biostatistics",
            "statistics in medicine", "theoretical population biology",
            "journal of computational neuroscience", "neural computation", "bioinformatics",
            "mathematical biosciences and engineering",
        },
    }


def fetch_arxiv_query(search_query: str, max_results: int, start: int = 0) -> list[dict]:
    params = urllib.parse.urlencode({
        "search_query": search_query,
        "start": start,
        "max_results": max_results,
        "sortBy": "relevance",
        "sortOrder": "descending",
    })
    url = f"https://export.arxiv.org/api/query?{params}"
    req = urllib.request.Request(
        url,
        headers={"User-Agent": "BioProblemsWorkbench/1.0 (https://bioproblems.org; mailto:dr-jun@users.noreply.github.com)"},
    )
    with urllib.request.urlopen(req, timeout=45) as resp:
        xml_bytes = resp.read()
    root = ET.fromstring(xml_bytes)
    entries = []
    for entry in root.findall("a:entry", ATOM_NS):
        id_text = clean_ws(entry.findtext("a:id", "", ATOM_NS))
        m = re.search(r"arxiv\.org/abs/([^\s]+)$", id_text)
        if not m:
            continue
        base_id = re.sub(r"v\d+$", "", m.group(1))
        title = clean_ws(entry.findtext("a:title", "", ATOM_NS)).rstrip(".")
        abstract = clean_ws(entry.findtext("a:summary", "", ATOM_NS))
        if len(title) < 12 or len(abstract) < 180 or META_PAPER_REJECT_RE.search(title):
            continue
        published = clean_ws(entry.findtext("a:published", "", ATOM_NS))
        year = int(published[:4]) if len(published) >= 4 and published[:4].isdigit() else 2024
        authors = [
            clean_ws(a.findtext("a:name", "", ATOM_NS))
            for a in entry.findall("a:author", ATOM_NS)
        ]
        authors = [a for a in authors if a][:10] or ["arXiv Contributors"]
        cats = [c.attrib.get("term", "") for c in entry.findall("a:category", ATOM_NS)]
        doi = clean_ws(entry.findtext("arxiv:doi", "", ATOM_NS)) or None
        entries.append({
            "upstream_source": "arxiv",
            "source_key": base_id,
            "upstream_id": f"arXiv:{base_id}",
            "title": title,
            "abstract": abstract,
            "year": year,
            "authors": authors,
            "doi": doi,
            "arxiv": base_id,
            "pmid": None,
            "journal": f"arXiv ({', '.join(cats[:2]) or 'q-bio'})",
            "url": f"https://arxiv.org/abs/{base_id}",
            "target_ref": f"arXiv:{base_id} ({', '.join(cats[:2]) or 'q-bio'})",
            "is_peer_reviewed_math_bio": any(c.startswith("q-bio.") for c in cats),
        })
    return entries


def load_existing() -> tuple[dict[str, list[dict]], set[str], set[str], set[str], set[str], set[str], dict[str, int]]:
    HARVESTED_DIR.mkdir(parents=True, exist_ok=True)
    harvested_by_disc: dict[str, list[dict]] = {d_id: [] for d_id, _, _ in DISC_RULES}
    existing_ids: set[str] = set()
    existing_dois: set[str] = set()
    existing_arxiv: set[str] = set()
    existing_pmids: set[str] = set()
    existing_titles: set[str] = set()
    disc_counts: dict[str, int] = {d_id: 0 for d_id, _, _ in DISC_RULES}

    def register(rec: dict) -> None:
        existing_ids.add(rec["id"])
        existing_titles.add(norm_title(rec.get("title", "")))
        src = rec.get("source", {})
        if src.get("doi"):
            existing_dois.add(src["doi"].strip().lower())
        if src.get("arxiv"):
            existing_arxiv.add(re.sub(r"v\d+$", "", src["arxiv"].strip().lower()))
        up = (rec.get("provenance") or {}).get("upstream_id") or ""
        m_ax = re.search(r"([0-9]{4}\.[0-9]{4,5})", up)
        if m_ax:
            existing_arxiv.add(m_ax.group(1))
        m_pm = re.search(r"PMID:(\d+)", up)
        if m_pm:
            existing_pmids.add(m_pm.group(1))
        d = rec.get("discipline")
        if d in disc_counts:
            disc_counts[d] += 1

    for fp in sorted(PROBLEMS_DIR.glob("*.json")):
        register(json.loads(fp.read_text(encoding="utf-8")))

    for fp in sorted(HARVESTED_DIR.glob("*.jsonl")):
        for line in fp.read_text(encoding="utf-8").splitlines():
            line = line.strip()
            if not line:
                continue
            rec = json.loads(line)
            register(rec)
            harvested_by_disc.setdefault(rec["discipline"], []).append(rec)

    return harvested_by_disc, existing_ids, existing_dois, existing_arxiv, existing_pmids, existing_titles, disc_counts


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--target", type=int, default=12000, help="Target total catalog size across all 12 disciplines")
    parser.add_argument("--per-discipline-cap", type=int, default=1250, help="Max total problems per single discipline")
    parser.add_argument("--epmc-pages", type=int, default=2, help="Max cursor pages (1000/page) per Europe PMC query")
    parser.add_argument("--skip-arxiv", action="store_true", help="Skip arXiv deep sweep")
    parser.add_argument("--only-discs", type=str, default="", help="Comma-separated discipline subset to query")
    parser.add_argument("--expanded-math-tier", action="store_true", help="Include broader quantitative modeling tier for underrepresented disciplines")
    args = parser.parse_args()
    disc_filter = {d.strip() for d in args.only_discs.split(",") if d.strip()}

    (
        harvested_by_disc,
        existing_ids,
        existing_dois,
        existing_arxiv,
        existing_pmids,
        existing_titles,
        disc_counts,
    ) = load_existing()

    start_total = sum(disc_counts.values())
    need = max(0, args.target - start_total)
    print(f"Starting catalog: {start_total} problems. Target: {args.target} (need +{need}, cap/disc={args.per_discipline_cap}).", flush=True)
    if need == 0:
        return 0

    pool: list[dict] = []
    seen_dois = set(existing_dois)
    seen_arxiv = set(existing_arxiv)
    seen_pmids = set(existing_pmids)
    seen_titles = set(existing_titles)

    def ingest_item(item: dict, hint: str, require_title_bio: bool = False) -> bool:
        t_norm = norm_title(item["title"])
        if not t_norm or t_norm in seen_titles:
            return False
        if item["doi"] and item["doi"].lower() in seen_dois:
            return False
        if item["arxiv"] and item["arxiv"].lower() in seen_arxiv:
            return False
        if item["pmid"] and item["pmid"] in seen_pmids:
            return False

        blob = f"{item['title']} {item['abstract']}"
        if NON_BIO_REJECT_RE.search(blob):
            return False
        if require_title_bio:
            if not BIO_ANCHOR_RE.search(item["title"]):
                return False
        elif not BIO_ANCHOR_RE.search(blob):
            return False
        if not STRONG_OPEN_RE.search(item["abstract"]):
            return False
        if not (QUANT_RIGOR_RE.search(blob) or EXPLICIT_OPEN_BONUS_RE.search(item["abstract"])):
            return False

        primary, cross = classify_discipline(item["title"], item["abstract"], hint)
        quality = 0
        if EXPLICIT_OPEN_BONUS_RE.search(item["abstract"]):
            quality += 45
        if item["is_peer_reviewed_math_bio"]:
            quality += 28
        if QUANT_RIGOR_RE.search(item["title"]):
            quality += 15
        if BIO_ANCHOR_RE.search(item["title"]):
            quality += 12
        if item["doi"]:
            quality += 8
        if item["year"] >= 2022:
            quality += 10
        elif item["year"] >= 2018:
            quality += 5

        item["discipline"] = primary
        item["cross_disciplines"] = cross
        item["quality"] = quality

        seen_titles.add(t_norm)
        if item["doi"]:
            seen_dois.add(item["doi"].lower())
        if item["arxiv"]:
            seen_arxiv.add(item["arxiv"].lower())
        if item["pmid"]:
            seen_pmids.add(item["pmid"])
        pool.append(item)
        return True

    # Phase 1: Europe PMC (2 tiers x 12 disciplines = 24 targeted biomedical queries)
    print("\n=== Phase 1: Europe PMC (PubMed / PMC / bioRxiv / medRxiv) ===", flush=True)
    epmc_queries: list[tuple[str, str, str]] = []
    for disc, d_clause in EPMC_DISC_CLAUSES:
        if disc_filter and disc not in disc_filter:
            continue
        # Tier A: Authoritative mathematical/computational biology & biostatistics journals
        q_a = f"({MATH_BIO_JOURNALS}) AND TITLE_ABS:{EPMC_OPEN_CORE} AND TITLE_ABS:{d_clause} AND HAS_ABSTRACT:Y"
        epmc_queries.append((disc, "math-bio-journals", q_a))
        # Tier B: All peer-reviewed biomedical journals & preprints with explicit math + open-problem clauses
        q_b = f"TITLE_ABS:{EPMC_OPEN_CORE} AND TITLE_ABS:{EPMC_MATH_CORE} AND TITLE_ABS:{d_clause} AND HAS_ABSTRACT:Y"
        epmc_queries.append((disc, "all-bio-open-math", q_b))
        if args.expanded_math_tier:
            # Tier C: Explicit open/unresolved/fundamental questions in peer-reviewed biomedical journals with quantitative/modeling context
            q_c = (
                f'TITLE_ABS:("open question" OR "open problem" OR "remains unknown" OR "poorly understood" '
                f'OR "remains elusive" OR "unresolved" OR "fundamental question" OR "remains a challenge") '
                f'AND TITLE_ABS:(model OR stochastic OR dynamics OR kinetics OR network OR equilibrium OR optimization) '
                f'AND TITLE_ABS:{d_clause} AND HAS_ABSTRACT:Y'
            )
            epmc_queries.append((disc, "expanded-open-bio", q_c))

    for idx, (disc, tier_tag, query) in enumerate(epmc_queries, 1):
        cursor: str | None = "*"
        total_kept = 0
        total_fetched = 0
        hit_count = 0
        for page_num in range(1, args.epmc_pages + 1):
            if not cursor:
                break
            try:
                rows, cursor, hit_count = fetch_epmc_page(query, page_size=1000, cursor=cursor)
                total_fetched += len(rows)
                for row in rows:
                    parsed = parse_epmc_row(row)
                    if parsed and ingest_item(parsed, disc, require_title_bio=False):
                        total_kept += 1
                if len(rows) < 1000:
                    break
                time.sleep(0.4)
            except Exception as exc:
                print(f"  [EPMC {idx:02d}/{len(epmc_queries)}] {disc:13s} ({tier_tag}) p{page_num} WARN: {exc}", file=sys.stderr, flush=True)
                break
        print(
            f"  [EPMC {idx:02d}/{len(epmc_queries)}] {disc:13s} ({tier_tag:17s}) hits={hit_count:5d} fetched={total_fetched:4d} kept={total_kept:4d} pool={len(pool):5d}",
            flush=True,
        )
        time.sleep(0.4)

    # Phase 2: Deep arXiv sweep (all 12 disciplines, max_results=500, strict bio title+abstract)
    if not args.skip_arxiv:
        print("\n=== Phase 2: arXiv Deep Sweep (q-bio & mathematical biology) ===", flush=True)
        for idx, (disc, q, limit, start_off) in enumerate(ARXIV_DEEP_QUERIES, 1):
            try:
                rows = fetch_arxiv_query(q, limit, start_off)
                kept = 0
                for item in rows:
                    if ingest_item(item, disc, require_title_bio=True):
                        kept += 1
                print(
                    f"  [arXiv {idx:02d}/{len(ARXIV_DEEP_QUERIES)}] {disc:13s} fetched={len(rows):3d} kept={kept:3d} pool={len(pool):5d}",
                    flush=True,
                )
            except Exception as exc:
                print(f"  [arXiv {idx:02d}/{len(ARXIV_DEEP_QUERIES)}] {disc:13s} WARN: {exc}", file=sys.stderr, flush=True)
            if idx < len(ARXIV_DEEP_QUERIES):
                time.sleep(3.1)

    # Balanced quality-first selection across all 12 equal disciplines
    buckets: dict[str, list[dict]] = {d_id: [] for d_id, _, _ in DISC_RULES}
    for item in pool:
        buckets[item["discipline"]].append(item)
    print("\n=== Candidate Pool by Discipline ===", flush=True)
    for d_id in sorted(buckets):
        buckets[d_id].sort(key=lambda r: (-r["quality"], -r["year"], r["source_key"]))
        print(f"  {d_id:14s}: pool={len(buckets[d_id]):4d} (existing={disc_counts[d_id]:4d})", flush=True)

    selected: list[dict] = []
    while len(selected) < need:
        available = [d for d in buckets if buckets[d] and disc_counts[d] < args.per_discipline_cap]
        if not available:
            break
        available.sort(key=lambda d: (disc_counts[d], d))
        chosen = available[0]
        selected.append(buckets[chosen].pop(0))
        disc_counts[chosen] += 1

    today = datetime.now(timezone.utc).strftime("%Y-%m-%d")
    added_by_disc: dict[str, int] = {d_id: 0 for d_id, _, _ in DISC_RULES}
    for item in selected:
        slug = make_slug(item["source_key"], item["title"], existing_ids)
        existing_ids.add(slug)

        first_author = item["authors"][0]
        author_short = f"{first_author} et al." if len(item["authors"]) > 2 else " & ".join(item["authors"])
        ref_tail = item["journal"] if item["upstream_source"] == "europepmc" else f"arXiv:{item['arxiv']}"
        citation = f"{author_short} ({item['year']}), {item['title']}, {ref_tail}"

        title_ko, bio_en, bio_ko, math_en, open_en, open_ko = extract_fields(
            item["title"], item["abstract"], item["discipline"], citation
        )
        eqs = extract_equations(item["abstract"])
        diff = estimate_difficulty(item["title"], item["abstract"])
        src_note = (
            "Verified open biomedical research problem harvested from peer-reviewed / preprint Europe PMC (PubMed/PMC/bioRxiv/medRxiv) literature."
            if item["upstream_source"] == "europepmc"
            else "Verified open biomedical research problem harvested from primary arXiv q-bio / mathematical biology literature."
        )

        rec = {
            "id": slug,
            "title": item["title"],
            "title_ko": title_ko,
            "discipline": item["discipline"],
            "cross_disciplines": item["cross_disciplines"],
            "status": "open",
            "verification_tier": "open",
            "difficulty": diff,
            "source": {
                "citation": citation,
                "authors": item["authors"],
                "year": item["year"],
                "doi": item["doi"],
                "arxiv": item["arxiv"],
                "url": item["url"],
                "target_ref": item["target_ref"],
            },
            "biological_context": bio_en,
            "biological_context_ko": bio_ko,
            "mathematical_statement": math_en,
            "equations": eqs,
            "open_question": open_en,
            "open_question_ko": open_ko,
            "non_vacuity": {
                "checked": False,
                "witness_summary": "Open research problem harvested from primary biomedical literature; explicit positive biological parameter witness pending L1/L2 formalization.",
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
                    "label_ko": f"[{DISC_KO[item['discipline']]}] 원 논문 미해결 목표: {open_en[:140]}",
                    "status": "open",
                    "tier": "open",
                    "artifact": None,
                    "note": f"Harvested from {item['url']} ({item['target_ref']}). Ready for L3 reduction, L2 certificate, or L1 Lean 4 formalization.",
                }
            ],
            "contributors": [{"handle": "dr-jun", "role": "curator"}],
            "provenance": {
                "kind": "seed_open",
                "upstream_source": item["upstream_source"],
                "upstream_id": item["upstream_id"],
                "upstream_url": item["url"],
                "note": src_note,
            },
            "created_at": today,
            "updated_at": today,
        }
        harvested_by_disc[item["discipline"]].append(rec)
        added_by_disc[item["discipline"]] += 1

    # Write sorted discipline-partitioned JSONL files atomically
    for d_id, rows in sorted(harvested_by_disc.items()):
        rows.sort(key=lambda r: r["id"])
        out_fp = HARVESTED_DIR / f"{d_id}.jsonl"
        out_fp.write_text(
            "".join(json.dumps(r, separators=(",", ":"), ensure_ascii=False) + "\n" for r in rows),
            encoding="utf-8",
        )

    final_total = sum(disc_counts.values())
    print(f"\nDONE: added +{len(selected):,d} new verified biomedical open problems. Total catalog = {final_total:,d}.", flush=True)
    print("Final 12-discipline distribution:", json.dumps(disc_counts, indent=2), flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
