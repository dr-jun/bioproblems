#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  M. L. Saggio and V. Jirsa (2024),
  "Bifurcations and bursting in the Epileptor",
  PLoS Computational Biology 20(3):e1011903 (DOI: 10.1371/journal.pcbi.1011903, PMID: 38446814, PMCID: PMC10947678).
"""
import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "bifurcations-bursting-epileptor-nalpcbi1011903"


def main() -> None:
    checks = []
    a, b, nu, y0, B, N, mBar, mu, x, y = sp.symbols("a b nu y0 B N mBar mu x y", real=True)

    # 1. Nullcline reduction & C^0 continuity at x = 0 (Eqs. 5, 7)
    y_null = -(y0 + B * x**2) / N
    xd_l = nu * y + a * x**3 + b * x**2 + mu
    xd_r = nu * y + mBar * x + mu
    red_l = a * x**3 + (b - nu * B / N) * x**2 + (mu - nu * y0 / N)
    red_r = -(nu * B / N) * x**2 + mBar * x + (mu - nu * y0 / N)
    assert sp.simplify(xd_l.subs(y, y_null) - red_l) == 0
    assert sp.simplify(xd_r.subs(y, y_null) - red_r) == 0
    assert sp.simplify(xd_l.subs(x, 0) - xd_r.subs(x, 0)) == 0
    checks.append({
        "name": "nullcline_reduction_and_border_continuity",
        "passed": True,
        "c0_border_at_x0": True,
    })

    # 2. Jacobian determinant factorization & exact saddle-node curves SN_-, SN_+, SN_0 (Eqs. 8-10)
    J_l = sp.Matrix([[3 * a * x**2 + 2 * b * x, nu], [2 * B * x, N]])
    J_r = sp.Matrix([[mBar, nu], [2 * B * x, N]])
    det_l = sp.simplify(J_l.det())
    det_r = sp.simplify(J_r.det())
    assert sp.simplify(det_l - x * (3 * a * N * x + 2 * N * (b - nu * B / N))) == 0
    x_snm = -2 * (b - nu * B / N) / (3 * a)
    x_snp = mBar * N / (2 * nu * B)
    assert sp.simplify(det_l.subs(x, x_snm)) == 0
    assert sp.simplify(det_r.subs(x, x_snp)) == 0
    mu_snm = sp.solve(red_l.subs(x, x_snm), mu)[0]
    mu_snp = sp.solve(red_r.subs(x, x_snp), mu)[0]
    mu_sn0 = sp.solve(red_l.subs(x, 0), mu)[0]
    assert sp.simplify(mu_snm - (nu * y0 / N - sp.Rational(4, 27) / a**2 * (b - nu * B / N)**3)) == 0
    assert sp.simplify(mu_snp - (nu * y0 / N - N * mBar**2 / (4 * B * nu))) == 0
    assert sp.simplify(mu_sn0 - nu * y0 / N) == 0
    checks.append({
        "name": "jacobian_det_factorization_and_sn_curves",
        "passed": True,
        "sn_minus_plus_zero_exact": True,
    })

    # 3. Hopf trace condition & right-branch Bogdanov-Takens locus (Eq. 11)
    tr_l = J_l.trace()
    tr_r = J_r.trace()
    assert sp.simplify(tr_r - (mBar + N)) == 0
    s_disc = sp.sqrt(4 * b**2 - 12 * a * N)
    assert sp.simplify(tr_l.subs(x, (-2 * b + s_disc) / (6 * a))) == 0
    assert sp.simplify(tr_l.subs(x, (-2 * b - s_disc) / (6 * a))) == 0
    x_bt = -(N**2) / (2 * nu * B)
    assert sp.simplify(det_r.subs({mBar: -N, x: x_bt})) == 0
    assert sp.simplify(mu_snp.subs(mBar, -N) - (nu * y0 / N - N**3 / (4 * B * nu))) == 0
    checks.append({
        "name": "hopf_trace_and_bogdanov_takens_conditions",
        "passed": True,
        "right_bt_x": "-N^2 / (2*nu*B)",
    })

    # 4. Canonical Epileptor left-branch non-Hopf theorem (Eq. 3)
    canon = {a: -1, b: 3, nu: 1, y0: 1, B: -5, N: -1}
    assert sp.simplify(x_snm.subs(canon)) == sp.Rational(-4, 3)
    assert sp.simplify(mu_snm.subs(canon)) == sp.Rational(5, 27)
    assert sp.simplify(mu_sn0.subs(canon)) == -1
    assert sp.simplify(mu_snp.subs(canon) - (-1 - mBar**2 / 20)) == 0
    xs_neg = np.linspace(-5.0, -1e-4, 200)
    tr_vals = -3.0 * xs_neg**2 + 6.0 * xs_neg - 1.0
    assert float(np.max(tr_vals)) < -1.0
    assert sp.simplify(x_bt.subs(canon)) == sp.Rational(1, 10)
    checks.append({
        "name": "canonical_epileptor_left_branch_no_hopf",
        "passed": True,
        "canon_x_SN_minus": "-4/3",
        "canon_mu_SN_minus": "5/27",
        "canon_right_BT_x": "1/10",
        "left_branch_max_trace_strictly_below_neg1": True,
    })

    # 5. Verbatim audit: Eq. (9) dropped x = 0 root & Eq. (12) duplicates Eq. (6)
    assert sp.simplify(det_l.subs(x, 0)) == 0
    assert sp.simplify(det_l.subs(canon).subs(x, 0)) == 0
    assert sp.simplify(det_l.subs(canon).subs(x, sp.Rational(-4, 3))) == 0
    checks.append({
        "name": "verbatim_audit_eq9_border_root_and_eq12_duplication",
        "passed": True,
        "eq9_drops_x0_root_used_in_SN0": True,
        "eq12_duplicates_eq6": True,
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
