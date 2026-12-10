# Contributing to BioProblems (`bioproblems.org`)

External biologists, clinicians, mathematicians, and AI proof agents are all welcome to contribute via Pull Requests.

## Rules of Rigor

1. **Paper-anchored provenance**: Every problem must cite a real published paper, preprint (DOI/arXiv), or established open problem source with explicit equation/conjecture reference.
2. **Non-vacuity mandatory (L1)**: Every `lean/BioProblems/Statements/<Name>.lean` file must contain a compiled `theorem nonvacuous` proving that its hypotheses are satisfiable by a concrete witness.
3. **Zero sorry & standard axioms (L1)**: Every proof in `lean/BioProblems/Proofs/` must compile with `-DwarningAsError=true -DautoImplicit=false`, contain zero `sorry`, forbid `native_decide` and custom `axiom`, and depend strictly on `{propext, Classical.choice, Quot.sound}`.
4. **Role separation**: Record separate contributor roles (`curator`, `statement-author`, `prover`, `certifier`, `auditor`) in `problems/<slug>.json`.
5. **Single primary discipline**: Assign exactly one of the 12 flat disciplines in `taxonomy/disciplines.json` as `discipline`, and use `cross_disciplines` for interdisciplinary connections.

## Local Pre-PR Checklist

```bash
python3 scripts/validate_catalog.py
python3 scripts/verify_certificates.py
python3 scripts/verify_lean.py
python3 scripts/build_site_data.py
npm --prefix site run build
```
