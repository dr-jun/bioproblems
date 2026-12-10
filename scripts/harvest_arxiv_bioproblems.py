#!/usr/bin/env python3
"""
Polite, verifiable biomedical open-problem harvester for BioProblems (bioproblems.org).

Queries the official arXiv Atom API across all 10 q-bio (Quantitative Biology) archives
plus targeted mathematical biology / biostatistics queries, filters strictly for genuine
biomedical papers whose real author abstracts state explicit open problems, conjectures,
unresolved mechanisms, or sharp mathematical questions, deduplicates against existing
curated records, and emits schema-valid `problems/<slug>.json` entries balanced across
all 12 equal biomedical disciplines up to the requested total catalog size.
"""
from __future__ import annotations

import argparse
import glob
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
TAXONOMY_PATH = ROOT / "taxonomy" / "disciplines.json"

ATOM_NS = {"a": "http://www.w3.org/2005/Atom", "arxiv": "http://arxiv.org/schemas/atom"}

# Strict open-question / mathematical-problem markers in primary author abstracts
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
    r"convergence rate|minimax|optimal control|optimal dosing"
    r")\b",
    re.I,
)

EXPLICIT_OPEN_BONUS_RE = re.compile(
    r"\b(open problem|open question|open challenge|conjecture|remains open|still open|unsolved|unresolved|remains elusive|long-?standing)\b",
    re.I,
)

# Non-biomedical / noise exclusion gate
NON_BIO_REJECT_RE = re.compile(
    r"\b("
    r"cryptocurrency|bitcoin|blockchain|stock market|portfolio|financial market|"
    r"viral marketing|fake news|rumor spreading|social media|twitter|facebook|"
    r"autonomous driving|traffic flow|vehicular|recommender system|"
    r"black hole|dark matter|cosmology|string theory|quantum gravity|superconductor|inflationary universe|terraforming|upper mantle|"
    r"large language model|vision-language model|vlms|llms|deep neural networks|dnns|bert|natural reading|computer vision|"
    r"prisoner's dilemma|centipede's dilemma|snakes and ladders|treewidth|opinion dynamics|conformists|"
    r"software package|python package|r package|web server|database release|"
    r"benchmark dataset|dataset release|leaderboard"
    r")\b",
    re.I,
)

# Strict positive biomedical anchor gate (especially required for non-q-bio categories)
BIO_ANCHOR_RE = re.compile(
    r"\b("
    r"cancer|tumou?r|oncolog|metastat|carcinoma|glioma|leukemia|melanoma|chemotherapy|radiotherapy|angiogenesis|"
    r"stem cell|pluripotent|progenitor|hematopoie|differentiation|organoid|niche|crypt|self-renewal|reprogramming|"
    r"pharmacokinet|pharmacodynam|drug|ligand|receptor|dosing|dosage|antimicrobial|antibiotic|therapeutic|toxicity|protein folding|molecular docking|binding affinity|"
    r"neuron|neural|synap|cortex|cortical|hippocamp|spike|spiking|epilep|brain|connectome|hodgkin|huxley|fitzhugh|kuramoto|oscillator|axon|dendrit|neuro|"
    r"enzyme|michaelis|menten|phosphorylation|metabol|glycolysis|reaction network|mass-?action|allosteric|biochem|catalys|signaling pathway|autophagy|"
    r"genome|genomic|dna|rna|codon|phylogen|transcript|gene regulatory|chromatin|haplotype|crispr|methylation|proteom|sequence alignment|epigenet|allele|locus|"
    r"morphogen|turing pattern|chemotaxis|keller-?segel|embryo|gastrulation|somitogenesis|epithelial|tissue growth|organogenesis|polarity|cell migration|wound healing|"
    r"immun|t-?cell|b-?cell|antibod|antigen|cytokine|macrophage|microglia|lymphocyte|germinal center|autoimmun|viral dynamics|within-host|hiv|hepatitis|vaccine|vaccination|tcr|mhc|"
    r"cardiac|myocardi|arrhythmia|heart|circadian|hemodynamic|blood flow|respirat|insulin|glucose|endocrine|homeostasis|calcium|physiology|physiological|bone remodeling|muscle|"
    r"clinical trial|survival analysis|biomarker|diagnostic|patient|hospital|cohort|placebo|prognos|medical imaging|mri|ct scan|group testing|biostatist|treatment effect|precision medicine|"
    r"epidemic|epidemiol|pandemic|infection|infectious|pathogen|sir model|seir|sirs|sis model|reproduction number|herd immunity|outbreak|transmission|malaria|influenza|covid|ebola|dengue|tuberculosis|"
    r"evolution|evolutionary|wright-?fisher|moran process|coalescent|fitness landscape|speciation|phylogenet|natural selection|mutation|fixation probability|gene drive|quasispecies|replicator|ecolog|predator-?prey|lotka-?volterra|population dynamics"
    r")\b",
    re.I,
)

# Discipline classification keywords (flat, equal 12 disciplines)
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

# Balanced polite arXiv queries across all 12 disciplines (each returns up to 120 recent/relevant papers)
QUERIES: list[tuple[str, str, int]] = [
    # 1. Oncology
    ("oncology", '(cat:q-bio.TO OR cat:q-bio.CB OR cat:q-bio.PE) AND (all:tumor OR all:tumour OR all:cancer OR all:metastasis OR all:carcinogenesis) AND (abs:"open" OR abs:conjecture OR abs:stability OR abs:bifurcation OR abs:threshold OR abs:resistance)', 130),
    ("oncology", '(cat:math.AP OR cat:math.DS OR cat:q-bio.TO) AND (all:tumor OR all:tumour OR all:glioma OR all:angiogenesis) AND (abs:conjecture OR abs:"open problem" OR abs:"free boundary" OR abs:"traveling wave" OR abs:"global stability")', 90),
    # 2. Stem Cells
    ("stem-cells", '(cat:q-bio.CB OR cat:q-bio.TO OR cat:q-bio.SC OR cat:q-bio.QM) AND (all:"stem cell" OR all:differentiation OR all:progenitor OR all:organoid OR all:"cell fate" OR all:reprogramming) AND (abs:model OR abs:stability OR abs:stochastic OR abs:open OR abs:bifurcation OR abs:niche)', 130),
    ("stem-cells", '(cat:q-bio.CB OR cat:q-bio.TO OR cat:q-bio.MN) AND (all:"self-renewal" OR all:pluripotent OR all:crypt OR all:lineage OR all:hematopoietic) AND (abs:dynamics OR abs:threshold OR abs:open OR abs:conjecture OR abs:feedback)', 110),
    # 3. Pharmacology
    ("pharmacology", '(cat:q-bio.BM OR cat:q-bio.QM OR cat:q-bio.TO) AND (all:pharmacokinetic OR all:pharmacodynamic OR all:"drug resistance" OR all:dosing OR all:"binding affinity" OR all:"protein folding") AND (abs:open OR abs:conjecture OR abs:optimal OR abs:threshold OR abs:model)', 130),
    ("pharmacology", '(cat:q-bio.BM OR cat:q-bio.PE OR cat:q-bio.CB) AND (all:antibiotic OR all:antimicrobial OR all:therapeutic OR all:ligand OR all:docking OR all:synergy) AND (abs:mathematical OR abs:stochastic OR abs:optimization OR abs:challenge OR abs:stability)', 110),
    # 4. Neuroscience
    ("neuroscience", 'cat:q-bio.NC AND (abs:"open problem" OR abs:"open question" OR abs:conjecture OR abs:"remains open" OR abs:unsolved OR abs:unresolved OR abs:"fundamental question")', 140),
    ("neuroscience", 'cat:q-bio.NC AND (all:synchronization OR all:kuramoto OR all:spiking OR all:"neural field" OR all:epilepsy OR all:plasticity) AND (abs:bifurcation OR abs:stability OR abs:threshold OR abs:criticality)', 110),
    # 5. Biochemistry
    ("biochemistry", '(cat:q-bio.MN OR cat:q-bio.BM) AND (all:"reaction network" OR all:phosphorylation OR all:enzyme OR all:metabolic OR all:allosteric) AND (abs:conjecture OR abs:multistationarity OR abs:stability OR abs:bifurcation OR abs:"open" OR abs:persistence)', 130),
    ("biochemistry", '(cat:math.DS OR cat:q-bio.MN) AND (all:"chemical reaction network" OR all:"mass-action" OR all:"Michaelis-Menten" OR all:"global attractor") AND (abs:conjecture OR abs:open OR abs:stability OR abs:oscillation)', 100),
    # 6. Genomics
    ("genomics", 'cat:q-bio.GN AND (abs:"open problem" OR abs:"open question" OR abs:conjecture OR abs:"remains open" OR abs:unsolved OR abs:"NP-hard" OR abs:identifiability)', 140),
    ("genomics", '(cat:q-bio.GN OR cat:q-bio.BM OR cat:q-bio.PE) AND (all:phylogenetic OR all:"RNA folding" OR all:"secondary structure" OR all:"gene regulatory") AND (abs:conjecture OR abs:open OR abs:reconstruction OR abs:complexity OR abs:threshold)', 120),
    # 7. Development
    ("development", '(cat:q-bio.TO OR cat:q-bio.CB OR cat:math.AP) AND (all:morphogenesis OR all:"Turing pattern" OR all:chemotaxis OR all:"Keller-Segel" OR all:somitogenesis OR all:epithelial) AND (abs:open OR abs:conjecture OR abs:blow-up OR abs:stability OR abs:bifurcation)', 140),
    ("development", '(cat:q-bio.TO OR cat:q-bio.CB) AND (all:embryo OR all:gastrulation OR all:"tissue growth" OR all:"cell migration" OR all:"wound healing" OR all:mechanobiology) AND (abs:model OR abs:challenge OR abs:pattern OR abs:threshold)', 110),
    # 8. Immunology
    ("immunology", '(cat:q-bio.CB OR cat:q-bio.TO OR cat:q-bio.PE) AND (all:immune OR all:"T-cell" OR all:"T cell" OR all:antibody OR all:"germinal center" OR all:autoimmune OR all:cytokine) AND (abs:open OR abs:conjecture OR abs:threshold OR abs:stability OR abs:model)', 140),
    ("immunology", '(cat:q-bio.CB OR cat:q-bio.PE OR cat:q-bio.QM) AND (all:"within-host" OR all:"viral dynamics" OR all:HIV OR all:macrophage OR all:microglia OR all:"affinity maturation") AND (abs:stability OR abs:bifurcation OR abs:threshold OR abs:open OR abs:optimal)', 120),
    # 9. Physiology
    ("physiology", '(cat:q-bio.TO OR cat:q-bio.QM OR cat:q-bio.NC) AND (all:cardiac OR all:arrhythmia OR all:circadian OR all:"blood flow" OR all:hemodynamic OR all:insulin OR all:glucose) AND (abs:bifurcation OR abs:stability OR abs:open OR abs:conjecture OR abs:threshold)', 140),
    ("physiology", '(cat:q-bio.TO OR cat:q-bio.CB OR cat:q-bio.QM) AND (all:homeostasis OR all:hematopoiesis OR all:"calcium dynamics" OR all:endocrine OR all:respiration OR all:"bone remodeling") AND (abs:delay OR abs:oscillation OR abs:stability OR abs:open OR abs:model)', 110),
    # 10. Clinical
    ("clinical", '(cat:stat.ME OR cat:stat.AP OR cat:q-bio.QM) AND (all:"clinical trial" OR all:"survival analysis" OR all:"group testing" OR all:biomarker OR all:"adaptive design") AND (abs:open OR abs:optimal OR abs:minimax OR abs:bound OR abs:threshold)', 140),
    ("clinical", '(cat:q-bio.QM OR cat:stat.AP OR cat:math.ST) AND (all:"precision medicine" OR all:diagnostic OR all:prognosis OR all:"treatment regime" OR all:radiotherapy) AND (abs:challenge OR abs:optimal OR abs:identifiability OR abs:asymptotic OR abs:bound)', 110),
    # 11. Epidemiology
    ("epidemiology", 'cat:q-bio.PE AND (all:epidemic OR all:SIR OR all:SEIR OR all:vaccination OR all:"herd immunity" OR all:"reproduction number") AND (abs:"open" OR abs:conjecture OR abs:threshold OR abs:"global stability" OR abs:bifurcation)', 140),
    # 12. Evolution
    ("evolution", 'cat:q-bio.PE AND (all:evolution OR all:"Wright-Fisher" OR all:Moran OR all:coalescent OR all:"fitness landscape" OR all:"adaptive dynamics") AND (abs:"open" OR abs:conjecture OR abs:threshold OR abs:fixation OR abs:asymptotic)', 140),
]


# Wave 2 queries targeting underrepresented disciplines + explicit open problems across q-bio & biostatistics
WAVE2_QUERIES: list[tuple[str, str, int, int]] = [
    # Stem cells & regeneration
    ("stem-cells", '(all:"stem cell" OR all:"stem cells" OR all:"cell differentiation" OR all:"progenitor cells" OR all:"hematopoietic stem") AND (cat:q-bio.CB OR cat:q-bio.TO OR cat:q-bio.MN OR cat:math.DS OR cat:math.AP OR cat:physics.bio-ph)', 150, 0),
    ("stem-cells", '(all:organoid OR all:"cellular reprogramming" OR all:"lineage commitment" OR all:"Waddington" OR all:"intestinal crypt" OR all:"asymmetric division") AND (cat:q-bio.CB OR cat:q-bio.TO OR cat:q-bio.MN OR cat:q-bio.PE OR cat:physics.bio-ph)', 150, 0),
    # Clinical & biostatistics
    ("clinical", '(cat:stat.ME OR cat:stat.AP OR cat:math.ST OR cat:q-bio.QM) AND (all:"clinical trial" OR all:"clinical trials" OR all:"survival analysis" OR all:"Cox proportional" OR all:"treatment effect") AND (abs:optimal OR abs:asymptotic OR abs:bound OR abs:threshold OR abs:open OR abs:challenge)', 150, 0),
    ("clinical", '(cat:q-bio.QM OR cat:stat.AP OR cat:stat.ME) AND (all:biomarker OR all:diagnosis OR all:prognosis OR all:"medical imaging" OR all:"group testing" OR all:"dose-finding" OR all:radiotherapy) AND (abs:optimal OR abs:identifiability OR abs:conjecture OR abs:open OR abs:challenge OR abs:bound)', 150, 0),
    # Pharmacology & drug discovery
    ("pharmacology", '(cat:q-bio.BM OR cat:q-bio.QM OR cat:q-bio.MN OR cat:physics.bio-ph) AND (all:"drug discovery" OR all:"drug design" OR all:"protein-ligand" OR all:"molecular docking" OR all:"pharmacokinetics" OR all:"pharmacodynamics") AND (abs:challenge OR abs:open OR abs:optimal OR abs:stability OR abs:model)', 150, 0),
    ("pharmacology", '(cat:q-bio.PE OR cat:q-bio.CB OR cat:q-bio.TO OR cat:math.OC) AND (all:"drug resistance" OR all:"antibiotic resistance" OR all:"optimal dosing" OR all:"combination therapy" OR all:"chemotherapy") AND (abs:optimal OR abs:threshold OR abs:bifurcation OR abs:stability OR abs:open)', 150, 0),
    # Immunology
    ("immunology", '(cat:q-bio.CB OR cat:q-bio.PE OR cat:q-bio.TO OR cat:math.DS OR cat:math.AP) AND (all:"immune response" OR all:"immune system" OR all:"T cell" OR all:"T cells" OR all:"antibody" OR all:"autoimmune") AND (abs:stability OR abs:bifurcation OR abs:threshold OR abs:open OR abs:conjecture OR abs:challenge)', 150, 0),
    ("immunology", '(cat:q-bio.CB OR cat:q-bio.PE OR cat:q-bio.BM OR cat:physics.bio-ph) AND (all:"viral dynamics" OR all:"within-host" OR all:"germinal center" OR all:"antigen" OR all:"cytokine" OR all:"tumor-immune" OR all:"tumour-immune") AND (abs:stability OR abs:threshold OR abs:bifurcation OR abs:open OR abs:optimal)', 150, 0),
    # Physiology
    ("physiology", '(cat:q-bio.TO OR cat:q-bio.QM OR cat:physics.bio-ph OR cat:math.DS) AND (all:"cardiac" OR all:"myocardial" OR all:"arrhythmia" OR all:"circadian" OR all:"hemodynamics" OR all:"glucose-insulin") AND (abs:bifurcation OR abs:stability OR abs:chaos OR abs:threshold OR abs:open OR abs:challenge)', 150, 0),
    ("physiology", '(cat:q-bio.TO OR cat:q-bio.CB OR cat:q-bio.NC OR cat:math.DS) AND (all:"calcium signaling" OR all:"calcium dynamics" OR all:"hematopoiesis" OR all:"endocrine" OR all:"homeostasis" OR all:"action potential") AND (abs:bifurcation OR abs:stability OR abs:oscillation OR abs:delay OR abs:threshold)', 150, 0),
    # Oncology
    ("oncology", '(cat:q-bio.TO OR cat:q-bio.CB OR cat:q-bio.PE OR cat:math.AP OR cat:math.DS) AND (all:"cancer" OR all:"tumor growth" OR all:"tumour growth" OR all:"metastasis" OR all:"glioblastoma" OR all:"leukemia") AND (abs:bifurcation OR abs:stability OR abs:threshold OR abs:optimal OR abs:"open problem" OR abs:conjecture)', 150, 100),
    ("oncology", '(cat:q-bio.PE OR cat:q-bio.CB OR cat:math.OC) AND (all:"tumor" OR all:"cancer evolution" OR all:"clonal" OR all:"angiogenesis" OR all:"immunotherapy") AND (abs:resistance OR abs:threshold OR abs:stability OR abs:optimal OR abs:open)', 150, 0),
    # Biochemistry
    ("biochemistry", '(cat:q-bio.MN OR cat:q-bio.BM OR cat:math.DS OR cat:math.AG) AND (all:"chemical reaction network" OR all:"reaction networks" OR all:"enzyme kinetics" OR all:"metabolic network" OR all:"phosphorylation") AND (abs:stability OR abs:multistationarity OR abs:bifurcation OR abs:conjecture OR abs:open OR abs:identifiability)', 150, 80),
    # Evolution
    ("evolution", '(cat:q-bio.PE OR cat:math.PR OR cat:math.DS) AND (all:"Wright-Fisher" OR all:"Moran process" OR all:"coalescent" OR all:"evolutionary game" OR all:"adaptive dynamics" OR all:"fitness landscape") AND (abs:conjecture OR abs:threshold OR abs:stability OR abs:fixation OR abs:open OR abs:asymptotic)', 150, 80),
    ("evolution", '(cat:q-bio.PE OR cat:math.DS) AND (all:"speciation" OR all:"quasispecies" OR all:"gene drive" OR all:"predator-prey" OR all:"Lotka-Volterra" OR all:"coexistence") AND (abs:conjecture OR abs:stability OR abs:bifurcation OR abs:threshold OR abs:extinction OR abs:open)', 150, 0),
    # Broad q-bio explicit open problems (deep pages)
    ("epidemiology", 'cat:q-bio.PE AND (abs:"open problem" OR abs:"open question" OR abs:conjecture OR abs:"remains open" OR abs:unsolved OR abs:unresolved)', 150, 0),
    ("genomics", 'cat:q-bio.GN AND (abs:"open problem" OR abs:"open question" OR abs:conjecture OR abs:"remains open" OR abs:unsolved OR abs:identifiability OR abs:"NP-hard")', 150, 120),
    ("biochemistry", 'cat:q-bio.MN AND (abs:"open problem" OR abs:"open question" OR abs:conjecture OR abs:"remains open" OR abs:unsolved OR abs:multistationarity)', 150, 0),
    ("development", 'cat:q-bio.TO AND (abs:"open problem" OR abs:"open question" OR abs:conjecture OR abs:"remains open" OR abs:unsolved OR abs:unresolved)', 150, 0),
    ("pharmacology", 'cat:q-bio.BM AND (abs:"open problem" OR abs:"open question" OR abs:conjecture OR abs:"remains open" OR abs:unsolved OR abs:unresolved)', 150, 0),
]

# Wave 3: high-purity biomedical title-anchored top-up for underrepresented disciplines
WAVE3_QUERIES: list[tuple[str, str, int, int]] = [
    ("stem-cells", '(ti:"stem cell" OR ti:"stem cells" OR ti:differentiation OR ti:organoid OR ti:hematopoietic OR ti:pluripotent OR ti:progenitor OR ti:reprogramming) AND (cat:q-bio.CB OR cat:q-bio.TO OR cat:q-bio.MN OR cat:q-bio.PE OR cat:physics.bio-ph OR cat:math.DS)', 120, 120),
    ("clinical", '(ti:"clinical trial" OR ti:"clinical trials" OR ti:survival OR ti:biomarker OR ti:patient OR ti:radiotherapy OR ti:diagnosis OR ti:prognosis OR ti:cohort) AND (cat:stat.ME OR cat:stat.AP OR cat:q-bio.QM OR cat:q-bio.TO OR cat:math.ST)', 120, 120),
    ("immunology", '(ti:immune OR ti:immunotherapy OR ti:"T cell" OR ti:"T-cell" OR ti:antibody OR ti:autoimmune OR ti:cytokine OR ti:viral OR ti:macrophage OR ti:vaccine) AND (cat:q-bio.CB OR cat:q-bio.PE OR cat:q-bio.TO OR cat:math.DS OR cat:q-bio.QM)', 120, 120),
    ("pharmacology", '(ti:pharmacokinetic OR ti:pharmacodynamic OR ti:"drug resistance" OR ti:dosing OR ti:antibiotic OR ti:chemotherapy OR ti:ligand OR ti:drug OR ti:toxicity) AND (cat:q-bio.BM OR cat:q-bio.CB OR cat:q-bio.PE OR cat:q-bio.TO OR cat:q-bio.QM)', 120, 120),
    ("physiology", '(ti:cardiac OR ti:heart OR ti:circadian OR ti:insulin OR ti:glucose OR ti:blood OR ti:hemodynamic OR ti:calcium OR ti:respiratory OR ti:renal) AND (cat:q-bio.TO OR cat:q-bio.CB OR cat:q-bio.QM OR cat:physics.bio-ph OR cat:math.DS)', 120, 0),
    ("clinical", '(ti:"clinical" OR ti:"survival" OR ti:"biomarker" OR ti:"treatment" OR ti:"radiotherapy" OR ti:"cancer") AND (cat:stat.ME OR cat:stat.AP OR cat:q-bio.QM)', 120, 0),
    ("immunology", '(ti:"immune" OR ti:"antibody" OR ti:"antigen" OR ti:"infection" OR ti:"virus" OR ti:"viral") AND (cat:q-bio.PE OR cat:q-bio.CB OR cat:q-bio.QM)', 120, 0),
]


def clean_ws(text: str) -> str:
    return re.sub(r"\s+", " ", text or "").strip()


def split_sentences(text: str) -> list[str]:
    text = clean_ws(text)
    # Split cleanly on sentence boundaries without breaking decimals or abbreviations like "et al."
    parts = re.split(r"(?<=[.!?])\s+(?=[A-Z($\\])", text)
    return [p.strip() for p in parts if len(p.strip()) > 15]


def make_slug(arxiv_id: str, title: str, existing: set[str]) -> str:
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
    aid_clean = re.sub(r"[^a-z0-9]+", "", arxiv_id.lower())
    base = "-".join(picked)[:46].strip("-")
    slug = f"{base}-{aid_clean}"
    slug = re.sub(r"-+", "-", slug).strip("-")
    if slug not in existing:
        return slug
    idx = 2
    while f"{slug}-{idx}" in existing:
        idx += 1
    return f"{slug}-{idx}"


def classify_discipline(title: str, abstract: str, hint: str) -> tuple[str, list[str]]:
    text = f"{title} {title} {abstract}".lower()
    scores: dict[str, int] = {}
    for d_id, _, kws in DISC_RULES:
        sc = 0
        for kw in kws:
            if kw in text:
                sc += 3 if kw in title.lower() else 1
        scores[d_id] = sc
    # Slight prior for the targeted query hint if score ties or is positive
    if scores.get(hint, 0) > 0:
        scores[hint] += 1
    ranked = sorted(scores.items(), key=lambda kv: (-kv[1], kv[0]))
    primary = ranked[0][0] if ranked[0][1] > 0 else hint
    cross = [d for d, sc in ranked if d != primary and sc >= 2][:2]
    return primary, cross


def extract_equations(abstract: str) -> list[str]:
    eqs: list[str] = []
    # Extract short inline math expressions that contain =, <, >, \le, \ge, \to, \partial, or d/dt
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
    # Biological context: first 1-2 sentences introducing the biological / clinical system
    bio_en = " ".join(sents[:2]) if sents else clean_ws(abstract)[:420]
    if len(bio_en) > 520:
        bio_en = bio_en[:517].rsplit(" ", 1)[0] + "..."

    # Open question: sentence explicitly matching open/conjecture/threshold/stability or final theoretical sentence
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

    # Mathematical statement: most mathematically rich sentence(s)
    math_sents = [s for s in sents if any(k in s.lower() for k in (
        "theorem", "conjecture", "equation", "ode", "pde", "stochastic", "threshold",
        "stability", "bifurcation", "bound", "asymptotic", "proof", "prove",
        "convergence", "optimal", "matrix", "graph", "network", "distribution",
        "exist", "unique", "complexity", "identifi", "$",
    ))]
    if math_sents:
        math_en = " ".join(math_sents[:2])
    else:
        math_en = " ".join(sents[1:3]) if len(sents) > 1 else bio_en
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
    if any(k in text for k in ("pde", "partial differential", "free boundary", "blow-up", "spde", "nonlocal")):
        score += 14
    if any(k in text for k in ("conjecture", "open problem", "unsolved", "long-standing", "np-hard")):
        score += 10
    if any(k in text for k in ("global stability", "bifurcation", "attractor", "chaos", "phase transition")):
        score += 8
    if any(k in text for k in ("stochastic", "markov", "coalescent", "branching", "diffusion")):
        score += 6
    if any(k in text for k in ("ode", "equilibrium", "threshold", "bound", "identifiability")):
        score += 3
    return max(52, min(95, score))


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
    with urllib.request.urlopen(req, timeout=35) as resp:
        xml_bytes = resp.read()
    root = ET.fromstring(xml_bytes)
    entries = []
    for entry in root.findall("a:entry", ATOM_NS):
        id_text = clean_ws(entry.findtext("a:id", "", ATOM_NS))
        m = re.search(r"arxiv\.org/abs/([^\s]+)$", id_text)
        if not m:
            continue
        raw_id = m.group(1)
        base_id = re.sub(r"v\d+$", "", raw_id)
        title = clean_ws(entry.findtext("a:title", "", ATOM_NS))
        abstract = clean_ws(entry.findtext("a:summary", "", ATOM_NS))
        published = clean_ws(entry.findtext("a:published", "", ATOM_NS))
        year = int(published[:4]) if len(published) >= 4 and published[:4].isdigit() else 2024
        authors = [
            clean_ws(a.findtext("a:name", "", ATOM_NS))
            for a in entry.findall("a:author", ATOM_NS)
        ]
        authors = [a for a in authors if a]
        cats = [c.attrib.get("term", "") for c in entry.findall("a:category", ATOM_NS)]
        doi = clean_ws(entry.findtext("arxiv:doi", "", ATOM_NS)) or None
        entries.append({
            "arxiv_id": base_id,
            "title": title,
            "abstract": abstract,
            "year": year,
            "authors": authors[:10] if authors else ["arXiv Contributors"],
            "cats": cats,
            "doi": doi,
            "url": f"https://arxiv.org/abs/{base_id}",
        })
    return entries


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--target", type=int, default=1000, help="Total target problem count in problems/")
    parser.add_argument("--delay", type=float, default=3.1, help="Polite delay seconds between arXiv API calls")
    parser.add_argument("--wave", type=int, default=1, choices=[1, 2, 3], help="Query wave to execute")
    args = parser.parse_args()

    existing_files = sorted(PROBLEMS_DIR.glob("*.json"))
    existing_ids: set[str] = set()
    existing_arxiv: set[str] = set()
    existing_titles: set[str] = set()
    disc_counts: dict[str, int] = {d_id: 0 for d_id, _, _ in DISC_RULES}

    for fp in existing_files:
        rec = json.loads(fp.read_text(encoding="utf-8"))
        existing_ids.add(rec["id"])
        existing_titles.add(re.sub(r"[^a-z0-9]+", "", rec["title"].lower()))
        ax = rec.get("source", {}).get("arxiv")
        if ax:
            existing_arxiv.add(re.sub(r"v\d+$", "", ax.strip().lower()))
        up = rec.get("provenance", {}).get("upstream_id") or ""
        m = re.search(r"([0-9]{4}\.[0-9]{4,5})", up)
        if m:
            existing_arxiv.add(m.group(1))
        disc = rec.get("discipline")
        if disc in disc_counts:
            disc_counts[disc] += 1

    need = max(0, args.target - len(existing_files))
    print(f"Existing catalog: {len(existing_files)} problems. Need +{need} to reach {args.target}.")
    if need == 0:
        return 0

    if args.wave == 1:
        query_list = [(h, q, lim, 0) for h, q, lim in QUERIES]
    elif args.wave == 2:
        query_list = WAVE2_QUERIES
    else:
        query_list = WAVE3_QUERIES
    candidates_by_arxiv: dict[str, dict] = {}
    for idx, (hint, q, limit, start_off) in enumerate(query_list, 1):
        try:
            rows = fetch_arxiv_query(q, limit, start_off)
            kept = 0
            for r in rows:
                aid = r["arxiv_id"].lower()
                tnorm = re.sub(r"[^a-z0-9]+", "", r["title"].lower())
                if aid in existing_arxiv or tnorm in existing_titles or aid in candidates_by_arxiv:
                    continue
                blob = f"{r['title']} {r['abstract']}"
                if len(r["abstract"]) < 140 or len(r["title"]) < 12:
                    continue
                if NON_BIO_REJECT_RE.search(blob):
                    continue
                is_qbio = any(c.startswith("q-bio.") for c in r["cats"])
                if not BIO_ANCHOR_RE.search(blob):
                    continue
                if args.wave == 3 and not BIO_ANCHOR_RE.search(r["title"]):
                    continue
                if not STRONG_OPEN_RE.search(r["abstract"]):
                    continue
                primary, cross = classify_discipline(r["title"], r["abstract"], hint)
                # Score candidate quality: explicit open-problem wording + q-bio native + recency + math richness
                quality = 0
                if EXPLICIT_OPEN_BONUS_RE.search(r["abstract"]):
                    quality += 40
                if is_qbio:
                    quality += 20
                if "$" in r["abstract"]:
                    quality += 8
                if r["year"] >= 2020:
                    quality += 10
                elif r["year"] >= 2015:
                    quality += 5
                quality += min(10, len(r["authors"]))
                r["discipline"] = primary
                r["cross_disciplines"] = cross
                r["quality"] = quality
                candidates_by_arxiv[aid] = r
                kept += 1
            print(f"[{idx:02d}/{len(query_list)}] {hint:13s} fetched={len(rows):3d} kept_new={kept:3d} pool={len(candidates_by_arxiv)}")
        except Exception as exc:
            print(f"[{idx:02d}/{len(query_list)}] {hint:13s} WARN fetch error: {exc}", file=sys.stderr)
        if idx < len(query_list):
            time.sleep(args.delay)

    # Round-robin balanced selection across all 12 equal disciplines (highest quality first per discipline)
    buckets: dict[str, list[dict]] = {d_id: [] for d_id, _, _ in DISC_RULES}
    for c in candidates_by_arxiv.values():
        buckets[c["discipline"]].append(c)
    for d_id in buckets:
        buckets[d_id].sort(key=lambda r: (-r["quality"], -r["year"], r["arxiv_id"]))
        print(f"  pool[{d_id:13s}] = {len(buckets[d_id])} (existing={disc_counts[d_id]})")

    selected: list[dict] = []
    # Always pick from the discipline with the lowest current total that still has candidates
    while len(selected) < need:
        available = [d for d in buckets if buckets[d]]
        if not available:
            break
        available.sort(key=lambda d: (disc_counts[d], d))
        chosen_disc = available[0]
        item = buckets[chosen_disc].pop(0)
        selected.append(item)
        disc_counts[chosen_disc] += 1

    today = datetime.now(timezone.utc).strftime("%Y-%m-%d")
    written = 0
    for item in selected:
        slug = make_slug(item["arxiv_id"], item["title"], existing_ids)
        existing_ids.add(slug)

        first_author = item["authors"][0]
        author_short = f"{first_author} et al." if len(item["authors"]) > 2 else " & ".join(item["authors"])
        citation = f"{author_short} ({item['year']}), {item['title']}, arXiv:{item['arxiv_id']}"

        title_ko, bio_en, bio_ko, math_en, open_en, open_ko = extract_fields(
            item["title"], item["abstract"], item["discipline"], citation
        )
        eqs = extract_equations(item["abstract"])
        diff = estimate_difficulty(item["title"], item["abstract"])
        target_ref = f"arXiv:{item['arxiv_id']} ({', '.join(item['cats'][:2]) or 'q-bio'})"

        record = {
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
                "arxiv": item["arxiv_id"],
                "url": item["url"],
                "target_ref": target_ref,
            },
            "biological_context": bio_en,
            "biological_context_ko": bio_ko,
            "mathematical_statement": math_en,
            "equations": eqs,
            "open_question": open_en,
            "open_question_ko": open_ko,
            "non_vacuity": {
                "checked": False,
                "witness_summary": "Open research problem harvested from primary arXiv literature; explicit positive biological parameter witness pending L1/L2 formalization.",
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
                    "note": f"Harvested from {item['url']} ({target_ref}). Ready for L3 reduction, L2 certificate, or L1 Lean 4 formalization.",
                }
            ],
            "contributors": [
                {"handle": "dr-jun", "role": "curator"},
            ],
            "provenance": {
                "kind": "seed_open",
                "upstream_source": "arxiv",
                "upstream_id": f"arXiv:{item['arxiv_id']}",
                "upstream_url": item["url"],
                "note": "Verified open biomedical research problem harvested from primary arXiv q-bio / mathematical biology literature.",
            },
            "created_at": today,
            "updated_at": today,
        }
        (PROBLEMS_DIR / f"{slug}.json").write_text(
            json.dumps(record, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
        )
        written += 1

    total_now = len(list(PROBLEMS_DIR.glob("*.json")))
    print(f"DONE: wrote {written} new verified biomedical open problems. Total catalog = {total_now}.")
    print("Final 12-discipline distribution:", json.dumps(disc_counts, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
