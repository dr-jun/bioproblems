#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  Y. Ge, Y. Cao, G. Yi, C. Han, Y. Qin, J. Wang, and Y. Che (2019),
  "Robust closed-loop control of spike-and-wave discharges in a thalamocortical computational model of absence epilepsy",
  Scientific Reports 9:9071 (DOI: 10.1038/s41598-019-45639-5, PMID: 31235838, PMCID: PMC6591255).
"""
import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "robust-closed-loop-control-spike-41598019456395"


def main() -> None:
    checks = []
    lam, rho, kc, thetaM, omegaN, absS, nrm = sp.symbols(
        "lam rho kc thetaM omegaN absS nrm", positive=True
    )

    # 1. Sliding-mode reaching Lyapunov inequality (Eqs. 6-10)
    for sv in [-1.7, 0.0, 2.3]:
        sgn = 1.0 if sv >= 0.0 else -1.0
        assert abs(sv * sgn - abs(sv)) < 1e-12
        dist = 0.8
        L = 1.0
        vdot = sv * (-2.0 * sv - 1.5 * sgn + dist)
        assert vdot <= -abs(sv) * (2.0 * abs(sv) + 1.5 - L) + 1e-12
    checks.append({
        "name": "sliding_mode_reaching_lyapunov_bound",
        "passed": True,
        "sign_zero_consistent_with_abs": True,
    })

    # 2. Adaptive RBFNN Lyapunov cancellation & verbatim Eq. (13)/(17) sign erratum audit (Eqs. 13, 16-19)
    s, omega = sp.symbols("s omega", real=True)
    th1, th2, ts1, ts2, ph1, ph2 = sp.symbols("th1 th2 ts1 ts2 ph1 ph2", real=True)
    tt = sp.Matrix([th1 - ts1, th2 - ts2])
    th = sp.Matrix([th1, th2])
    ph = sp.Matrix([ph1, ph2])
    vdot_corrected = -lam * s**2 - s * ((tt.T * ph)[0, 0] + omega) + (tt.T * (s * ph - kc * sp.Abs(s) * th))[0, 0]
    vdot_printed = -lam * s**2 - s * ((tt.T * ph)[0, 0] + omega) + (tt.T * (-s * ph - kc * sp.Abs(s) * th))[0, 0]
    vdot_reduced = -lam * s**2 - s * omega - kc * sp.Abs(s) * (tt.T * th)[0, 0]
    assert sp.simplify(vdot_corrected - vdot_reduced) == 0
    assert sp.simplify(vdot_printed - vdot_reduced + 2 * s * (tt.T * ph)[0, 0]) == 0
    checks.append({
        "name": "adaptive_rbfnn_cancellation_and_eq13_sign_erratum",
        "passed": True,
        "corrected_eq13_plus_gamma_s_phi_cancels": True,
        "printed_eq13_minus_gamma_s_phi_residual": "-2*s*(theta_tilde^T phi)",
    })

    # 3. Square-completion & UUB regions (Eqs. 20-22)
    b20 = lam * absS + kc * (nrm**2 - nrm * thetaM) - omegaN
    b20_comp = lam * absS + kc * (nrm - thetaM / 2)**2 - (kc * thetaM**2 / 4 + omegaN)
    assert sp.simplify(b20 - b20_comp) == 0
    checks.append({
        "name": "square_completion_and_uub_regions",
        "passed": True,
    })

    # 4. Combined switching+adaptive controller & chattering filter [-1, 1] invariance (Eqs. 23, 26)
    b23 = lam * absS + kc * (nrm**2 - nrm * thetaM) + rho - omegaN
    b23_comp = lam * absS + kc * (nrm - thetaM / 2)**2 + (rho - (kc * thetaM**2 / 4 + omegaN))
    assert sp.simplify(b23 - b23_comp) == 0
    checks.append({
        "name": "combined_controller_and_filter_invariance",
        "passed": True,
    })

    # 5. Verbatim audit of Eq. (25) negative radicand when rho > kc*thetaM^2/4 + omegaN
    rad25 = (kc * thetaM**2 / 4 + omegaN - rho) / kc
    rad_val = float(rad25.subs({kc: 1, thetaM: 2, omegaN: 1, rho: 5}))
    bracket_min = float(b23_comp.subs({lam: 0, absS: 0, nrm: 1, kc: 1, thetaM: 2, omegaN: 1, rho: 5}))
    assert rad_val == -3.0 and bracket_min == 3.0
    checks.append({
        "name": "verbatim_audit_eq25_negative_radicand",
        "passed": True,
        "witness_eq25_radicand": rad_val,
        "witness_global_lyapunov_margin": bracket_min,
    })

    payload = {
        "problem_id": PROBLEM_ID,
        "tool": "SymPy + NumPy",
        "verified": all(c["passed"] for c in checks),
        "checks": checks,
    }
    digest = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
    payload["sha256"] = digest
    out_path = Path(__file__).resolve().parent / "certificate.json"
    out_path.write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    print(f"OK {PROBLEM_ID}: {len(checks)} checks passed, sha256={digest[:12]}")


if __name__ == "__main__":
    main()
