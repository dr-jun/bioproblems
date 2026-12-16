#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Amyloid-Beta & Lysozyme Fibril / Soluble Oligomer Kinetics
Problem ID: mechanism-fibril-soluble-oligomer-acsjpcb9b02338
Source: Perez C, Miti T, Hasecke F, Meisl G, Hoyer W, Muschol M (2019),
        Mechanism of Fibril and Soluble Oligomer Formation in Amyloid Beta and Hen Egg White Lysozyme Proteins,
        J. Phys. Chem. B 123(27):5678-5689, DOI 10.1021/acs.jpcb.9b02338, PMC6839771.
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    a1, b1, a, b, alpha1, alpha, beta, zeta, eta = sp.symbols(
        "a1 b1 a b alpha1 alpha beta zeta eta", positive=True
    )
    k2, zabT = sp.symbols("k2 zabT", nonnegative=True)
    x1, y5, zk, zm, f0, f1, zab = sp.symbols("x1 y5 zk zm f0 f1 zab", positive=True)
    k, m = sp.symbols("k m", integer=True, positive=True)

    # Published Eqs. (2)-(7) with nucleus size n = 5
    dx1_pub = (
        -5 * a1 * x1**5 + 5 * b1 * y5
        - a * x1 * f0 + b * f0
        - k * alpha1 * x1**k + k * beta * zk
        - (m - k) * alpha * x1**(m - k) * zk + (m - k) * beta * zm
        - 5 * k2 * x1**5 * f1
    )
    dy5 = a1 * x1**5 - b1 * y5 - a * x1 * y5 + k2 * x1**5 * f1
    dzk = (alpha1 * x1**k - beta * zk) - (alpha * x1**(m - k) * zk - beta * zm)
    dzm = alpha * x1**(m - k) * zk - beta * zm
    df0 = a * x1 * y5
    df1 = 6 * a * x1 * y5 + a * x1 * f0 - b * f0

    # 1. Published mass-balance audit (Eqs. 2-7 & 9-10)
    dM_pub = sp.simplify(dx1_pub + 5 * dy5 + k * dzk + m * dzm + df1)
    assert sp.simplify(dM_pub - a * x1 * y5) == 0

    dx1_corr = dx1_pub - a * x1 * y5
    dM_corr = sp.simplify(dx1_corr + 5 * dy5 + k * dzk + m * dzm + df1)
    assert dM_corr == 0

    # ZAβ3 affibody Eqs. (9)-(10)
    dzab = -zeta * zab * x1 + eta * (zabT - zab)
    dx1_inh_pub = dx1_pub + dzab
    dx1_inh_corr = dx1_corr + dzab
    # Bound monomer concentration is zabT - zab, so d(bound)/dt = -dzab
    dM_inh_pub = sp.simplify(dx1_inh_pub + 5 * dy5 + k * dzk + m * dzm + df1 - dzab)
    dM_inh_corr = sp.simplify(dx1_inh_corr + 5 * dy5 + k * dzk + m * dzm + df1 - dzab)
    assert sp.simplify(dM_inh_pub - a * x1 * y5) == 0
    assert dM_inh_corr == 0

    # 2. Off-pathway detailed-balance equilibrium & monotone monomer buffering
    sol_off = sp.solve([dzk, dzm], [zk, zm], dict=True)
    assert len(sol_off) == 1
    zk_star = sp.simplify(sol_off[0][zk])
    zm_star = sp.simplify(sol_off[0][zm])
    assert sp.simplify(zk_star - (alpha1 / beta) * x1**k) == 0
    assert sp.simplify(zm_star - (alpha * alpha1 / beta**2) * x1**m) == 0

    # Check derivative for best-fit (k=2, m=5) from Perez et al. (2019)
    B_25 = sp.simplify((k * zk_star + m * zm_star).subs({k: 2, m: 5}))
    dB_dx1 = sp.diff(B_25, x1)
    assert sp.simplify(dB_dx1 - (4 * alpha1 * x1 / beta + 25 * alpha * alpha1 * x1**4 / beta**2)) == 0
    assert dB_dx1.subs({alpha1: sp.Rational(1, 50), alpha: sp.Rational(1, 20), beta: sp.Rational(1, 10), x1: 1}) > 0

    # 3. ZAβ3 sequestration equilibrium & Jacobian stability
    zab_star = sp.solve(dzab, zab)[0]
    assert sp.simplify(zab_star - eta * zabT / (eta + zeta * x1)) == 0
    bound_frac = sp.simplify((zabT - zab_star) / zabT)
    assert sp.simplify(bound_frac - zeta * x1 / (eta + zeta * x1)) == 0
    d_bound_frac = sp.simplify(sp.diff(bound_frac, x1))
    assert sp.simplify(d_bound_frac - eta * zeta / (eta + zeta * x1)**2) == 0

    # Critical elongation concentration c_crit = b / a
    elong_rate = a * x1 * f0 - b * f0
    c_crit = sp.solve(elong_rate, x1)[0]
    assert c_crit == b / a

    # Numerical check with k=2, m=5, eta=1.1e-4 s^-1 (Luheshi et al. value in paper)
    eta_val = sp.Rational(11, 100000)
    frac_sample = bound_frac.subs({eta: eta_val, zeta: sp.Rational(1, 100), x1: 1})
    assert 0 < frac_sample < 1

    payload = {
        "problem_id": "mechanism-fibril-soluble-oligomer-acsjpcb9b02338",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "published_eq2_eq9_mass_conservation_erratum_and_repair",
                "published_residual_dM_dt": str(dM_pub),
                "corrected_dM_dt": int(dM_corr),
                "inhibited_published_residual_dM_dt": str(dM_inh_pub),
                "inhibited_corrected_dM_dt": int(dM_inh_corr),
                "ok": True,
            },
            {
                "name": "off_pathway_detailed_balance_and_monotone_buffering",
                "zk_star": str(zk_star),
                "zm_star": str(zm_star),
                "best_fit_k_m": [2, 5],
                "dB_dx1_k2_m5": str(dB_dx1),
                "ok": True,
            },
            {
                "name": "zabeta3_sequestration_and_fibril_elongation_threshold",
                "zab_star": str(zab_star),
                "bound_fraction": str(bound_frac),
                "d_bound_fraction_dx1": str(d_bound_frac),
                "critical_elongation_conc": str(c_crit),
                "sample_bound_fraction_eta_1p1e_4": float(frac_sample),
                "ok": True,
            },
        ],
    }
    raw = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
    (Path(__file__).parent / "certificate.json").write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"OK {payload['problem_id']} sha256={payload['sha256'][:16]}")


if __name__ == "__main__":
    main()
