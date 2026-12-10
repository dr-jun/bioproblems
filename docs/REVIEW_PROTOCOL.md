# BioProblems Review & Anti-Drift Protocol

## Why This Protocol Exists

Self-curated formal-verification projects face one dominant failure mode: **formalization drift** — accidentally weakening the conjecture from the source paper, or formalizing hypotheses that are mutually contradictory (vacuous truth).

## Mandatory Safeguards

1. **Source Equation Pinning**: Every `problems/<slug>.json` must name the exact theorem, conjecture, or section number (`source.target_ref`) and a resolvable `https://` DOI, arXiv, or journal URL.
2. **Compiled Non-Vacuity Witness**: Every Lean 4 statement file must prove `theorem nonvacuous` exhibiting concrete parameter values satisfying all assumptions.
3. **Adversarial Role Separation**:
   - `statement-author`: formalizes the problem from the paper.
   - `prover` / `certifier`: provides Lean 4 proofs (`L1`) or reproducible SymPy/FLINT/interval certificates (`L2`).
   - `auditor`: independently compares the Lean statement against the source paper and checks for weakened quantifiers, missing edge regimes, or hidden assumptions.
4. **Tier Honesty**: Partial reductions (`L3-reduction`) and fixed-regime symbolic checks (`L2-certified`) are never marked `verified` at the root problem level until every leaf of the reduction tree is closed.
