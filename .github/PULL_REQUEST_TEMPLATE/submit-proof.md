## Lean 4 Proof / Reduction Submission (Tier L1)

- **Problem ID**:
- **Target Node / Theorem**:
- **Statement file**: `lean/BioProblems/Statements/...`
- **Proof file**: `lean/BioProblems/Proofs/...`

### Verification Checklist
- [ ] `theorem nonvacuous` compiles in statement file
- [ ] `python3 scripts/verify_lean.py` passes with 0 errors, 0 warnings, 0 sorry
- [ ] Axioms strictly within `{propext, Classical.choice, Quot.sound}`
- [ ] Updated `problems/<id>.json` reduction tree and contributor roles
