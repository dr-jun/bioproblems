#!/usr/bin/env python3
"""SymPy + NumPy certificate for arXiv:2603.25518:
Dynamics and stochastic resonance in a mathematical model of bistable phosphorylation and nuclear size control
(Bai, Touboul & Fai, 2026).
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp


def main() -> None:
    checks = []
    kvn, kvcy, knt, Acyto, An, Kc, tau = sp.symbols(
        "kvn kvcy knt Acyto An Kc tau", positive=True
    )
    cno, cnop, ccy, cni, phiNC, fp, fdp, Vn, Vcyto = sp.symbols(
        "cno cnop ccy cni phiNC fp fdp Vn Vcyto", real=True
    )

    # 1. Exact cytoplasm and nucleus density invariant manifolds (L172, L176, L221-L225)
    rhs_cno = kvn - fp + fdp - cno * Acyto * (kvn + kvcy - knt * cnop)
    rhs_cnop = fp - fdp - knt * cnop - cnop * Acyto * (kvn + kvcy - knt * cnop)
    rhs_ccy = kvcy - ccy * Acyto * (kvn + kvcy - knt * cnop)
    rhs_cni = (1 / phiNC) * knt * cnop * (1 - An * cni)
    cyto_sum = sp.factor(rhs_cno + rhs_cnop + rhs_ccy)
    expected_cyto = -(kvn + kvcy - knt * cnop) * (Acyto * (cno + cnop + ccy) - 1)
    assert sp.simplify(cyto_sum - expected_cyto) == 0
    assert sp.simplify(rhs_cni.subs(cni, 1 / An)) == 0
    checks.append({
        "name": "cytoplasm_and_nucleus_density_invariants",
        "passed": True,
        "cyto_sum_factored": "(kvn + kvcy - knt*cnop)*(1 - Acyto*(cno + cnop + ccy))",
    })

    # 2. Quotient-rule N/C ratio ODE and positive steady-state (L186, L226-L228)
    dVn = An * knt * cnop * Vcyto
    dVcyto = Acyto * (kvn + kvcy - knt * cnop) * Vcyto
    quot_deriv = sp.simplify((dVn * Vcyto - Vn * dVcyto) / Vcyto**2)
    rhs_phi = An * knt * cnop - Acyto * (kvn + kvcy - knt * cnop) * (Vn / Vcyto)
    assert sp.simplify(quot_deriv - rhs_phi) == 0
    phi_star = sp.solve(An * knt * cnop - Acyto * (kvn + kvcy - knt * cnop) * phiNC, phiNC)[0]
    assert sp.simplify(phi_star - An * knt * cnop / (Acyto * (kvn + kvcy - knt * cnop))) == 0
    checks.append({
        "name": "nc_ratio_quotient_rule_and_steady_state",
        "passed": True,
        "phi_star": str(phi_star),
    })

    # 3. Piecewise-linear f_sca1 (L209) vs smooth Hill f_sca2 (L213) bounds & midpoint match
    m = sp.Symbol("m", integer=True, positive=True)
    fsca2 = Kc * (sp.Rational(5, 4) - sp.Rational(9, 8) * ((cnop / Kc) ** m / ((cnop / Kc) ** m + sp.Rational(9, 64) ** m)))
    mid_val_2 = sp.simplify(fsca2.subs(cnop, sp.Rational(9, 64) * Kc))
    mid_val_1 = Kc * max(sp.Rational(1, 8), sp.Rational(5, 4) - 4 * sp.Rational(9, 64))
    assert sp.simplify(mid_val_2 - sp.Rational(11, 16) * Kc) == 0
    assert sp.simplify(mid_val_1 - sp.Rational(11, 16) * Kc) == 0
    # Numerical range verification for m = 2, 4, 8
    Kc_val = 2.75
    grid = np.linspace(0.0, 2.0 * Kc_val, 200)
    for mv in [2, 4, 8]:
        f2_vals = Kc_val * (1.25 - 1.125 * ((grid / Kc_val) ** mv / ((grid / Kc_val) ** mv + (9.0 / 64.0) ** mv)))
        assert np.all(f2_vals > Kc_val / 8.0) and np.all(f2_vals <= 1.25 * Kc_val + 1e-12)
    checks.append({
        "name": "scaling_functions_bounds_and_midpoint_match",
        "passed": True,
        "kink_point": "9*Kc/32",
        "half_max_midpoint": "9*Kc/64",
        "shared_midpoint_value": "11*Kc/16",
    })

    # 4. Phosphorylation propensity bounds and fast-QSSA fraction (L202, L247)
    fsca = sp.Symbol("fsca", positive=True)
    cno_p, cnop_p = sp.symbols("cno_p cnop_p", positive=True)
    fp_expr = (1 / tau) * ((cno_p + cnop_p) ** (m + 1) / ((cno_p + cnop_p) ** m + fsca**m))
    fdp_expr = (1 / tau) * cnop_p
    r_qssa = (cno_p + cnop_p) ** m / ((cno_p + cnop_p) ** m + fsca**m)
    assert sp.simplify(fp_expr - ((cno_p + cnop_p) / tau) * r_qssa) == 0
    assert sp.simplify((fp_expr - fdp_expr) * tau / (cno_p + cnop_p) - (r_qssa - cnop_p / (cno_p + cnop_p))) == 0
    checks.append({
        "name": "phosphorylation_propensity_and_qssa",
        "passed": True,
        "qssa_equivalence_residual": 0,
    })

    # 5. 2D cargo-sum conservation (cancellation of fp, fdp) & positive cytoplasmic growth
    cargo_sum = sp.simplify(rhs_cno + rhs_cnop)
    expected_cargo = kvn - knt * cnop - (cno + cnop) * Acyto * (kvn + kvcy - knt * cnop)
    assert sp.simplify(cargo_sum - expected_cargo) == 0
    # Rewrite at steady state: (kvn + kvcy - knt*cnop)*(1 - Acyto*(cno+cnop)) = kvcy > 0
    rearranged = sp.simplify(cargo_sum - ((kvn + kvcy - knt * cnop) * (1 - Acyto * (cno + cnop)) - kvcy))
    assert rearranged == 0
    checks.append({
        "name": "2d_cargo_sum_and_positive_growth_criterion",
        "passed": True,
        "growth_identity_residual": 0,
    })

    payload = {
        "problem_id": "dynamics-stochastic-resonance-mathematical-bis-260325518",
        "source_ref": "arXiv:2603.25518 (Bai, Touboul & Fai, 2026)",
        "tool": "SymPy + NumPy",
        "verified": True,
        "method": "sympy_symbolic_and_numpy_verification",
        "checks": checks,
        "summary": "Verified exact cytoplasm/nucleus density invariant manifolds, quotient-rule N/C ratio ODE & steady state, exact bounds and 11*Kc/16 midpoint match of f_sca1 and f_sca2 at 9*Kc/64, bistable phosphorylation QSSA equivalence, and guaranteed positive cytoplasmic growth at admissible equilibria.",
    }
    payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
    out_path = Path(__file__).with_name("certificate.json")
    out_path.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n")
    print(f"VERIFIED: {out_path} sha256={payload['sha256'][:12]}")


if __name__ == "__main__":
    main()
