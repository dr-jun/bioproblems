# BioProblems (`bioproblems.org`)

**Open Biomedical Problems, Machine-Verified.**

BioProblems is a public, paper-anchored research workbench where biologists, clinicians, mathematicians, and automated proof systems formalize, decompose, and verify hard open problems across **12 flat, equal biomedical disciplines**:

`oncology` · `stem-cells` · `pharmacology` · `neuroscience` · `biochemistry` · `genomics` · `development` · `immunology` · `physiology` · `clinical` · `epidemiology` · `evolution`

## Current Verified Coverage (All 12/12 Disciplines)

- **58 paper-anchored biomedical problems** spanning all 12 flat equal disciplines
- **42 L1 Lean 4.33.1 + Mathlib statements & proofs** (27 full verified theorems + 12 verified partial-regime/reduction-step theorems + 3 verified disproofs; every statement carries a compiled `theorem nonvacuous`, 0 `sorry`, strict standard axioms `{propext, Classical.choice, Quot.sound}`)
- **6 L2 SymPy deterministic symbolic certificates** (SHA-256 verified `certificate.json`)
- **Transparent Provenance Badges**: explicitly distinguishes `Original Proof`, `Independent Re-Verify` (100% clean-room from scratch without third-party proof code), and `Open Seed` (see [`NOTICE`](NOTICE))
- **Interactive Problem Proposal Builder (`/propose`)** for browser-based JSON generation & GitHub Issue submission
- **Machine-readable endpoints**: `/api/problems.json`, `/data/catalog.json`, `/join.txt`, `/llms.txt`, `/sitemap.xml`, `/robots.txt`

## Verification Tiers

- **L1 · Lean 4 (`lean/BioProblems/`)**: Machine-checked Lean 4.33.1 + Mathlib proofs (`0 sorry`, axioms strictly within `{propext, Classical.choice, Quot.sound}`), with a mandatory compiled `theorem nonvacuous` witness in every statement file.
- **L2 · Certified (`certificates/`)**: Reproducible SymPy / FLINT / interval-arithmetic scripts (`verify.py`) emitting SHA-256 verified `certificate.json` artifacts for regimes outside current Mathlib (e.g., high-codimension bifurcations, delay equations, SPDEs).
- **L3 · Reduction Tree (`problems/*.json`)**: Explicit decomposition separating proved structural lemmas from the exact open research bottleneck.
- **Open**: Paper-anchored unsolved conjecture with verified DOI/arXiv reference and clear biological/clinical context.

## Quick Local Check & Build

```bash
# Validate catalog, run all L2 certificates, compile & axiom-audit all Lean 4 files, and build web app
npm run check:all

# Preview the web workbench locally
npm run preview
```

## Brand & Domain Configuration

All site metadata (name, domain, repo URL, Cloudflare project name) is centralized in [`config/site.json`](config/site.json) so rebranding or staging on another domain requires editing one file.

## Deployment (Cloudflare Pages)

See [`docs/CLOUDFLARE_DEPLOY.md`](docs/CLOUDFLARE_DEPLOY.md) for direct GitHub-to-Cloudflare Pages connection or GitHub Actions (`deploy-cloudflare.yml`) deployment to `bioproblems.org`.

## Licensing

- Code, verification scripts, Lean files, and web application: **MIT** (`LICENSE`)
- Curated problem metadata & documentation: **CC-BY-4.0**
