#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  "A Kinetic Model Describing the Processivity of Myosin-V",
  K. I. Skau, R. B. Hoyle & M. S. Turner (2006),
  Biophysical Journal (DOI:10.1529/biophysj.105.070888), arXiv:q-bio/0606014 (myosinV.tex).
"""
import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "kinetic-describing-processivity-myosin-qbio0606014"


def main() -> None:
    checks = []

    # 1. Main-cycle thermodynamic flux ratio Gamma: exact barrier, strain, and Hookean energy cancellation (L424)
    kT, dG_hyd, F, d = sp.symbols("kT dG_hyd F d", positive=True)
    # Arbitrary internal transition-state energies, strains, and Hookean spring energies cancel in product u1*u2*u3*u4*u5 / (w1*w2*w3*w4*w5)
    E1, E2, E3, E4, E5, E_str, E_hook = sp.symbols("E1 E2 E3 E4 E5 E_str E_hook", real=True)
    # Rate pairs satisfying detailed balance with intermediate state potentials:
    u_prod = (
        sp.exp((dG_hyd - E1) / kT)
        * sp.exp((E1 - E2 - E_str) / kT)
        * sp.exp((E2 + E_str - E3 - E_hook) / kT)
        * sp.exp((E3 + E_hook - E4 - F * d) / kT)
        * sp.exp((E4 - E5) / kT)
    )
    w_prod = sp.exp(-E5 / kT)
    Gamma_main = sp.simplify(u_prod / w_prod)
    assert sp.simplify(Gamma_main - sp.exp((dG_hyd - F * d) / kT)) == 0
    checks.append({
        "name": "main_cycle_thermodynamic_flux_ratio",
        "passed": True,
    })

    # 2. Futile cycle force- and strain-independence: Gamma_2 = exp(Delta G_hyd / k_B T) (L1128)
    # Along the futile cycle (zero net mechanical displacement), F*d cancels identically
    f_disp1, f_disp2 = sp.symbols("f_disp1 f_disp2", real=True)
    Gamma_futile = sp.simplify(
        sp.exp((dG_hyd - F * f_disp1 - E_str) / kT)
        * sp.exp((F * f_disp1 - F * f_disp2 + E_str) / kT)
        * sp.exp((F * f_disp2) / kT)
    )
    assert sp.simplify(Gamma_futile - sp.exp(dG_hyd / kT)) == 0
    assert sp.diff(Gamma_futile, F) == 0 and sp.diff(Gamma_futile, E_str) == 0
    checks.append({
        "name": "futile_cycle_force_independence",
        "passed": True,
    })

    # 3. 7-state master equation total probability loss = -u_7 * P_7 (L1013-L1026)
    P1, P2, P3, P4, P5, P6, P7 = sp.symbols("P1 P2 P3 P4 P5 P6 P7")
    u1, u2, u3, u4, u5, u7, u27, u46, u62 = sp.symbols("u1 u2 u3 u4 u5 u7 u27 u46 u62")
    w1, w2, w3, w4, w5, w26, w64, w72 = sp.symbols("w1 w2 w3 w4 w5 w26 w64 w72")
    dP1 = w1 * P2 + u5 * P5 - (u1 + w5) * P1
    dP2 = u1 * P1 + w2 * P3 + u62 * P6 + w72 * P7 - (w1 + u2 + w26 + u27) * P2
    dP3 = u2 * P2 + w3 * P4 - (w2 + u3) * P3
    dP4 = u3 * P3 + w4 * P5 + w64 * P6 - (w3 + u4 + u46) * P4
    dP5 = u4 * P4 + w5 * P1 - (w4 + u5) * P5
    dP6 = u46 * P4 + w26 * P2 - (w64 + u62) * P6
    dP7 = u27 * P2 - (w72 + u7) * P7
    total_dot = sp.simplify(dP1 + dP2 + dP3 + dP4 + dP5 + dP6 + dP7)
    assert sp.simplify(total_dot + u7 * P7) == 0
    checks.append({
        "name": "7state_master_equation_probability_loss",
        "passed": True,
    })

    # 4. Similarity-renormalization cycle gauge invariance (L1070-L1079)
    s1, s2, s3, s4, s5 = sp.symbols("s1 s2 s3 s4 s5", positive=True)
    # Rescaling k_{i->j} -> (s_j / s_i) k_{i->j} leaves all directed cycle products invariant
    fwd_renorm = (s2 / s1 * u1) * (s3 / s2 * u2) * (s4 / s3 * u3) * (s5 / s4 * u4) * (s1 / s5 * u5)
    assert sp.simplify(fwd_renorm - u1 * u2 * u3 * u4 * u5) == 0
    checks.append({
        "name": "similarity_renormalization_cycle_invariance",
        "passed": True,
    })

    # 5. Effective 2-state backwards probability, dwell time & VERBATIM ERRATUM in Eq. (eq:disp) (L1236)
    u0, u1_r, w0, w1_r, step_d = sp.symbols("u0 u1_r w0 w1_r step_d", positive=True)
    S = u0 + u1_r + w0 + w1_r
    V = (u0 * u1_r - w0 * w1_r) * step_d / S
    D_exact = (step_d ** 2 / 2) * (
        (u0 * u1_r + w0 * w1_r) / S
        - 2 * (u0 * u1_r - w0 * w1_r) ** 2 / S ** 3
    )
    # Paper L1236 prints (u0*u1 / (w0*w1) - 1) WITHOUT the square ^2!
    # Fisher-Kolomeisky exact form: D = (d^2/2) * ( (u0 u1 + w0 w1)/S - 2 (w0 w1)^2 (u0 u1/(w0 w1) - 1)^2 / S^3 )
    # Printed form: D_printed = (d^2/2) * ( (u0 u1 + w0 w1)/S - 2 (w0 w1)^2 (u0 u1/(w0 w1) - 1) / S^3 )
    # Wait: let's match exact algebraic form from Lean statement diffusionExact / diffusionPrinted!
    # Check at u0=2, u1=2, w0=1, w1=1, d=1:
    # S = 6, u0*u1 = 4, w0*w1 = 1
    # D_exact = 0.5 * (5/6 - 2 * 9 / 216) = 0.5 * (5/6 - 1/12) = 0.5 * 9/12 = 3/8 = 0.375
    # D_printed = 0.5 * (5/6 - 2 * 1 * 3 / 216) = 0.5 * (5/6 - 1/36) = 0.5 * 29/36 = 29/72!
    D_printed = (step_d ** 2 / 2) * (
        (u0 * u1_r + w0 * w1_r) / S
        - 2 * (w0 * w1_r) * (u0 * u1_r - w0 * w1_r) / S ** 3
    )
    gap = sp.simplify(D_printed - D_exact)
    expected_gap = (u0 * u1_r - w0 * w1_r) * (u0 * u1_r - 2 * w0 * w1_r) * step_d ** 2 / S ** 3
    assert sp.simplify(gap - expected_gap) == 0
    # Concrete witness u0=2, u1=2, w0=1, w1=1, d=1
    w_exact = sp.simplify(D_exact.subs({u0: 2, u1_r: 2, w0: 1, w1_r: 1, step_d: 1}))
    w_printed = sp.simplify(D_printed.subs({u0: 2, u1_r: 2, w0: 1, w1_r: 1, step_d: 1}))
    assert w_exact == sp.Rational(3, 8) and w_printed == sp.Rational(29, 72)
    # Irreversible symmetric Erlang-2 limit: w0 -> 0, w1 -> 0, u0 = u1 = u -> D_exact = u*d^2/8, D_printed = u*d^2/4 (factor of 2 error!)
    u_sym = sp.symbols("u_sym", positive=True)
    D_ex_irr = sp.simplify(D_exact.subs({u0: u_sym, u1_r: u_sym, w0: 0, w1_r: 0}))
    D_pr_irr = sp.simplify(D_printed.subs({u0: u_sym, u1_r: u_sym, w0: 0, w1_r: 0}))
    assert sp.simplify(D_pr_irr / D_ex_irr - 2) == 0
    checks.append({
        "name": "effective_2state_backwards_dwell_and_diffusion_audit",
        "passed": True,
        "witness_exact_3_8": float(w_exact),
        "witness_printed_29_72": float(w_printed),
        "irreversible_erlang2_error_factor": 2.0,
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
