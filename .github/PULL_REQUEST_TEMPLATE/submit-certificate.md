## Symbolic / Interval Certificate Submission (Tier L2)

- **Problem ID**:
- **Certificate Script**: `certificates/<id>/verify.py`
- **Exact Method**: (e.g., SymPy exact QQ arithmetic, FLINT polynomial resultant, interval arithmetic, Z3)

### Verification Checklist
- [ ] `python3 scripts/verify_certificates.py` passes deterministically
- [ ] `certificate.json` SHA-256 verified
- [ ] Updated `problems/<id>.json` with artifact paths and reduction status
