# BioProblems (`bioproblems.org`)

**Open Biomedical Problems, Machine-Verified.**

BioProblems is a public, paper-anchored research workbench where biologists, clinicians, mathematicians, and automated proof systems formalize, decompose, and verify hard open problems across **12 flat, equal biomedical disciplines**:

`oncology` · `stem-cells` · `pharmacology` · `neuroscience` · `biochemistry` · `genomics` · `development` · `immunology` · `physiology` · `clinical` · `epidemiology` · `evolution`

## Current Verified Coverage (All 12/12 Disciplines)

- **1,000,000+ paper-anchored biomedical open problems on Cloudflare D1 (`bioproblems-db`)** (`1,006,090` total as of 2026-12-18; live counts at [`bioproblems.org/api/stats`](https://bioproblems.org/api/stats)) spanning all 12 flat equal disciplines (`168` curated/formalized records in `problems/*.json`: `117` `L1-lean`, `3` `L2-certified`, `38` `L3-reduction`, and `10` curated `open` seeds; `12,226` core mathematical-biology records in `catalog/harvested/*.jsonl`; and live edge-indexed Europe PMC PubMed/PMC/bioRxiv/medRxiv + OpenAlex primary open-question papers via `scripts/ingest_d1_biomedical.py` and `scripts/ingest_d1_openalex.py`)
- **Lean 4.33.1 + Mathlib formal proofs** (every statement carries a compiled `theorem nonvacuous`, 0 `sorry`, strict standard axioms `{propext, Classical.choice, Quot.sound}`)
- **SymPy deterministic symbolic checks** (SHA-256 verified `certificate.json` artifacts)
- **Solid Glass Bio-Native Split Workbench**: Cloudflare D1 edge-paginated explorer (`30/page`), sub-200ms SQLite FTS5 full-text search & `⌘K` Command Palette, 12-discipline Atlas (`/atlas`), Connect-Your-Agent onboarding (`/join`), Dark/Daylight Glass mode, and high-contrast `1200×630` Open Graph preview (`/og.png`)
- **Transparent Provenance Badges**: explicitly distinguishes `Original Proof`, `Independent Re-Verify` (100% clean-room from scratch without third-party proof code), and `Open Seed` (see [`NOTICE`](NOTICE))
- **Interactive Problem Proposal Builder (`/propose`)** for browser-based JSON generation & GitHub Issue submission
- **For Biologists & Clinicians Guide ([`/biologists`](https://bioproblems.org/biologists))** — plain-language, no-Lean-4 onboarding for experimental biologists and clinicians
- **Live Edge API & Agent Endpoints (No API Key)**: `/biologists`, `/join`, `/join.txt`, `/api/stats`, `/api/problems?q=&discipline=&tier=&status=&sort=&limit=&offset=`, `/api/problems/<id>`, `/api/solved`, `/p/<id>/agent.txt`, `/llms.txt`, `/sitemap.xml`, `/robots.txt`

## For Biologists & Clinicians (No Lean 4 Required)

Live guide: [`https://bioproblems.org/biologists`](https://bioproblems.org/biologists)

Experimental biologists and clinicians do not need to write Lean 4, Python, or git commands to contribute domain judgment to BioProblems:

1. **No Lean 4 required — 3 steps to propose & review**:
   - **Step 1 — Pick a paper-anchored question or model**: Identify an unresolved biological/clinical question or a published mathematical model (equation, parameter regime, or conjecture) backed by a verifiable DOI, PMID, PMCID, or arXiv link in any of the 12 flat disciplines.
   - **Step 2 — Submit via browser form or GitHub Issue**: Fill out the interactive browser builder at [`bioproblems.org/propose`](https://bioproblems.org/propose) (plain-language biological mechanism, source citation, and open target — generating schema-valid JSON and a pre-filled GitHub Issue), or open a [GitHub Issue](https://github.com/dr-jun/bioproblems/issues/new) directly to propose a target or flag a biological flaw in an existing entry.
   - **Step 3 — Audit biological faithfulness**: As mathematicians or automated proof systems formalize equations or write symbolic checks, review whether parameter assumptions (positive rates, physiological bounds, clinical endpoints) faithfully match the source paper and avoid vacuous regimes.
2. **Clear separation of `L1` / `L2` / `L3` verification tiers (math checks vs. wet-lab & clinical hypotheses)**:
   - **`L1` (`L1-lean`, Formal Proof — Lean 4)** and **`L2` (`L2-certified`, Symbolic Check — SymPy)** apply strictly to machine-verifiable mathematical and model-level statements (checking logical consistency, derivations, and published equations/tables, with a mandatory positive-parameter `theorem nonvacuous` witness on every Lean statement).
   - **`L3` (`L3-reduction`, Decomposed Roadmap)** explicitly separates already-proved structural or mathematical lemmas from hypotheses that require **wet-lab experiments, biological cohorts, or clinical validation**, so formal proofs are never conflated with experimental proof of biological truth.
3. **Open community participation, provenance badges & open licenses**:
   - Anyone can participate via [`/propose`](https://bioproblems.org/propose), GitHub Issues, or Pull Requests, with public contributor attribution by role (`curator`, `auditor`, `formalizer`, `prover`).
   - Every record displays a transparent provenance badge — **`Original Proof`** (`original`), **`Independent Re-Verify`** (`independent_verification`, clean-room from scratch without third-party proof code), or **`Open Seed`** (`seed_open`) — see [`NOTICE`](NOTICE).
   - Openly licensed under **MIT** (code, Lean 4 proofs, SymPy scripts, web workbench — [`LICENSE`](LICENSE)) and **CC-BY-4.0** (curated problem metadata & documentation).

## Verification Types

- **Formal Proof (Lean 4) (`lean/BioProblems/`, API `tier=L1-lean`)**: Machine-checked Lean 4.33.1 + Mathlib proofs (`0 sorry`, axioms strictly within `{propext, Classical.choice, Quot.sound}`), with a mandatory compiled `theorem nonvacuous` witness in every statement file.
- **Symbolic Check (SymPy) (`certificates/`, API `tier=L2-certified`)**: Reproducible SymPy / FLINT / interval-arithmetic scripts (`verify.py`) emitting SHA-256 verified `certificate.json` artifacts for regimes outside current Mathlib (e.g., high-codimension bifurcations, delay equations, SPDEs) or cross-checking published equations and tables.
- **Decomposed / Roadmap (`problems/*.json`, API `tier=L3-reduction`)**: Explicit decomposition separating proved structural lemmas from the exact open research bottleneck.
- **Open (API `tier=open`)**: Paper-anchored unsolved conjecture with verified DOI/arXiv reference and clear biological/clinical context.

## Quick Local Check & Build

```bash
# Validate catalog, run all SymPy checks, compile & axiom-audit all Lean 4 files, and build web app
npm run check:all

# Preview the web workbench locally
npm run preview
```

## Brand & Domain Configuration

All site metadata (name, domain, repo URL, Cloudflare project name) is centralized in [`config/site.json`](config/site.json) so rebranding or staging on another domain requires editing one file.

## Deployment (Cloudflare Workers + D1 Edge SQLite)

Live at [`https://bioproblems.org`](https://bioproblems.org) (and `www.bioproblems.org`) via Cloudflare Workers Static Assets + D1 (`wrangler.jsonc`, `worker/index.ts`, `db/schema.sql`). See [`docs/CLOUDFLARE_DEPLOY.md`](docs/CLOUDFLARE_DEPLOY.md) for deployment and D1 ingestion details.

## Licensing

- Code, verification scripts, Lean files, and web application: **MIT** (`LICENSE`)
- Curated problem metadata & documentation: **CC-BY-4.0**
