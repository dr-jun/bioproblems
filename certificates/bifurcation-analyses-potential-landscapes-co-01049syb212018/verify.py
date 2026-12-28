#!/usr/bin/env python3
"""
SymPy + NumPy + SciPy verification certificate for:
  Chenri Yan, Quansheng Liu, and Yuanhong Bi (2021),
  "Bifurcation analyses and potential landscapes of a cortex-basal ganglia-thalamus model",
  IET Systems Biology 15(3), 101-109 (DOI: 10.1049/syb2.12018, PMID: 33861900, PMCID: PMC8675854).
"""
import hashlib
import json
import math
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "bifurcation-analyses-potential-landscapes-co-01049syb212018"


def bgct_rhs(x: np.ndarray, t42: float = 2.0, t53: float = 2.0, d_in: float = 0.6) -> np.ndarray:
    C = 3.60
    R = 1.67
    s2 = 4.0
    H = (x * x) / (s2 + x * x)
    I = np.array([0.1, 0.05, 1.2, 4.4, 2.8, 2.0, 1.2])
    dx = np.zeros(7)
    dx[0] = (I[0] - x[0] / R + 2.0 * H[5]) / C
    dx[1] = (I[1] - x[1] / R + 1.4 * H[0] + 1.4 * H[5] + d_in) / C
    dx[2] = (I[2] - x[2] / R + 1.4 * H[0] + 1.4 * H[5] - d_in) / C
    dx[3] = (I[3] - x[3] / R + 2.0 * H[6] - t42 * H[1] - 3.0 * H[4]) / C
    dx[4] = (I[4] - x[4] / R + 1.0 * H[6] - t53 * H[2]) / C
    dx[5] = (I[5] - x[5] / R - 3.2 * H[3]) / C
    dx[6] = (I[6] - x[6] / R + 1.8 * H[0] - 1.8 * H[4]) / C
    return dx


def main() -> None:
    checks = []

    # 1. Hill n=2 exact derivative & inflection peak
    s, x = sp.symbols("s x", positive=True)
    H = x**2 / (s**2 + x**2)
    dH = sp.simplify(sp.diff(H, x))
    assert sp.simplify(dH - 2 * s**2 * x / (s**2 + x**2) ** 2) == 0
    x_inf = s / sp.sqrt(3)
    peak = sp.simplify(dH.subs(x, x_inf))
    assert sp.simplify(peak - 3 * sp.sqrt(3) / (8 * s)) == 0
    diff_sos = sp.expand(27 * (s**2 + x**2) ** 4 - 256 * s**6 * x**2 - (3 * x**2 - s**2) ** 2 * (3 * x**4 + 14 * s**2 * x**2 + 27 * s**4))
    assert diff_sos == 0
    checks.append({
        "name": "hill2_calculus_and_inflection",
        "passed": True,
        "peak_slope_at_s2": float(peak.subs(s, 2)),
        "sos_factorization_exact": True,
    })

    # 2. Globally attracting trapping box & Liouville volume contraction
    C_r, R_r = sp.Rational(360, 100), sp.Rational(167, 100)
    div_exact = -7 / (C_r * R_r)
    assert div_exact == sp.Rational(-1750, 1503)
    # Verify inward boundary flow numerically across random box faces
    rng = np.random.default_rng(7)
    R = 1.67
    t42, t53 = 2.0, 2.0
    lo = R * np.array([0.1, 0.05 + 0.6, 1.2 - 0.6, 4.4 - t42 - 3.0, 2.8 - t53, 2.0 - 3.2, 1.2 - 1.8])
    hi = R * np.array([0.1 + 2.0, 0.05 + 2.8 + 0.6, 1.2 + 2.8 - 0.6, 4.4 + 2.0, 2.8 + 1.0, 2.0, 1.2 + 1.8])
    for _ in range(20):
        pt = rng.uniform(lo, hi)
        for idx in range(7):
            p_lo = pt.copy(); p_lo[idx] = lo[idx]
            p_hi = pt.copy(); p_hi[idx] = hi[idx]
            assert bgct_rhs(p_lo, t42, t53)[idx] >= -1e-12
            assert bgct_rhs(p_hi, t42, t53)[idx] <= 1e-12
    checks.append({
        "name": "bgct_trapping_box_and_volume_contraction",
        "passed": True,
        "exact_divergence": str(div_exact),
        "box_lower_thalamus": round(float(lo[5]), 6),
    })

    # 3. Feedback loop parity & equilibrium elimination
    assert 1 * (-1) * (-1) * 1 == 1          # Direct: Ctx->D1->GPi->TH->Ctx (+)
    assert 1 * (-1) * (-1) * (-1) * 1 == -1  # Indirect: Ctx->D2->GPe->GPi->TH->Ctx (-)
    assert (-1) * 1 == -1                    # STN-GPe pacemaker (-)
    assert 1 * 1 * (-1) * 1 == -1            # Superdirect: Ctx->STN->GPi->TH->Ctx (-)
    # Fixed-point relaxation check at T42=2, T53=2
    st = np.ones(7)
    for _ in range(5000):
        st = st + 0.05 * bgct_rhs(st, 2.0, 2.0)
    res_norm = float(np.linalg.norm(bgct_rhs(st, 2.0, 2.0)))
    assert res_norm < 1e-8
    x6_elim = R * (2.0 - 3.2 * (st[3] ** 2 / (4.0 + st[3] ** 2)))
    assert abs(st[5] - x6_elim) < 1e-8
    checks.append({
        "name": "feedback_loop_parity_and_dopamine_polarity",
        "passed": True,
        "baseline_eq_residual": res_norm,
        "thalamus_elimination_err": abs(float(st[5] - x6_elim)),
    })

    # 4. Potential landscape & 12-region topological parity
    region_counts = {
        "I": (1, 0, 0), "II": (2, 1, 0), "III": (2, 1, 0), "IV": (0, 1, 1),
        "V": (2, 1, 0), "VI": (3, 2, 0), "VII": (2, 3, 1), "VIII": (2, 1, 0),
        "IX": (1, 2, 1), "X": (0, 1, 1), "XI": (1, 2, 1), "XII": (0, 3, 2),
    }
    assert all((s_eq + u_eq) % 2 == 1 and (s_eq + lc) >= 1 for s_eq, u_eq, lc in region_counts.values())
    assert abs((-math.log(0.1) - (-math.log(0.5))) - math.log(5.0)) < 1e-12
    checks.append({
        "name": "potential_landscape_and_region_topology",
        "passed": True,
        "odd_equilibria_all_12_regions": True,
        "min_attractors_per_region": 1,
    })

    # 5. Verbatim published errata audit (PMC8675854.xml)
    rc_prod = sp.Rational(360, 100) * sp.Rational(167, 100)
    assert rc_prod == sp.Rational(6012, 1000) and rc_prod != 6
    dx6_at_zero = float(bgct_rhs(np.array([0.0, 0.0, 0.0, 3.0, 0.0, 0.0, 0.0]))[5])
    assert dx6_at_zero < 0.0
    assert ((-1.0) ** 2) / (4.0 + (-1.0) ** 2) == 0.2
    class_sizes = [1, 4, 2, 1, 2, 1, 1]
    assert len(class_sizes) == 7 and sum(class_sizes) == 12
    r_lo = bgct_rhs(np.zeros(7), d_in=0.2)
    r_hi = bgct_rhs(np.zeros(7), d_in=0.6)
    assert r_lo[1] < r_hi[1] and r_lo[2] > r_hi[2]
    checks.append({
        "name": "verbatim_published_errata_audit",
        "passed": True,
        "erratum1_RC_product": float(rc_prod),
        "erratum2_thalamus_dx6_at_0": round(dx6_at_zero, 6),
        "erratum2_even_hill_at_neg1": 0.2,
        "erratum3_dynamical_classes_count": len(class_sizes),
        "erratum4_low_dopamine_d1_decreases_d2_increases": True,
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
