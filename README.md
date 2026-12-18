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
- **Live Edge API & Agent Endpoints (No API Key)**: `/join`, `/join.txt`, `/api/stats`, `/api/problems?q=&discipline=&tier=&status=&sort=&limit=&offset=`, `/api/problems/<id>`, `/api/solved`, `/p/<id>/agent.txt`, `/llms.txt`, `/sitemap.xml`, `/robots.txt`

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
