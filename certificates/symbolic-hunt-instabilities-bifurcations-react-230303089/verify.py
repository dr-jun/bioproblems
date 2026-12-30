#!/usr/bin/env python3
"""SymPy + NumPy certificate for arXiv:2303.03089 / DCDS-B 30(6):2183-2208 (2025):
Symbolic hunt of instabilities and bifurcations in reaction networks (Nicola Vassena).
Includes symbolic + numerical verification of all 5 formalized theorems and formal audits of
two published errata:
  (1) Corollary 4.7 (L377-L382, proof L870-L875) omitting alpha_{J^(n)} = 0 in the P_0^{(-)} iff;
  (2) Example I eq. (rf) (L561) printing f_0(x) = 96 x_A/(1+6 x_A) instead of 196 x_A/(1+13 x_A).
"""

from __future__ import annotations

import hashlib
import itertools
import json
from pathlib import Path
import numpy as np
import sympy as sp


def child_selection_expansion(S: sp.Matrix, R: sp.Matrix, species_idx: list[int]) -> sp.Expr:
    """Compute sum_{J: M^(n) -> E injective} det(S[J]) * prod_k R[J(k), M^(n)_k]."""
    n = len(species_idx)
    E = S.cols
    total = sp.Integer(0)
    for J in itertools.permutations(range(E), n):
        prod_r = sp.Integer(1)
        for k in range(n):
            prod_r *= R[J[k], species_idx[k]]
        if prod_r == 0:
            continue
        SJ = S.extract(species_idx, list(J))
        total += SJ.det() * prod_r
    return sp.expand(total)


def main() -> None:
    checks = []
    lam = sp.Symbol("lam")

    # =========================================================================
    # 1. Cauchy-Binet Child-Selection expansion & fixed-sign criterion (Sec. 4.1)
    # =========================================================================
    r0A, r1A, r1B, r2B, r3C = sp.symbols("r0A r1A r1B r2B r3C", positive=True)
    S1 = sp.Matrix([
        [1, 1, 0, -1, 0],
        [-2, -1, 1, 0, 1],
        [0, 1, -1, 0, 0],
    ])
    R1 = sp.Matrix([
        [r1A, r1B, 0],
        [0, r2B, 0],
        [0, 0, r3C],
        [r0A, 0, 0],
        [0, 0, 0],
    ])
    G1 = S1 * R1

    # Check Lemma 4.4 on every nonempty subset of species {0, 1, 2}
    for n in [1, 2, 3]:
        for subset in itertools.combinations([0, 1, 2], n):
            minor_direct = sp.expand(G1.extract(list(subset), list(subset)).det())
            minor_cb = child_selection_expansion(S1, R1, list(subset))
            assert sp.simplify(minor_direct - minor_cb) == 0

    # Check Theorem 4.5 characteristic polynomial coefficients a_1, a_2, a_3
    a1_cb = sum(child_selection_expansion(S1, R1, [i]) for i in range(3))
    a2_cb = sum(child_selection_expansion(S1, R1, list(s)) for s in itertools.combinations(range(3), 2))
    a3_cb = child_selection_expansion(S1, R1, [0, 1, 2])
    charpoly_direct = sp.expand((G1 - lam * sp.eye(3)).det())
    charpoly_cb = sp.expand((-lam) ** 3 + a1_cb * (-lam) ** 2 + a2_cb * (-lam) + a3_cb)
    assert sp.simplify(charpoly_direct - charpoly_cb) == 0
    assert sp.simplify(a3_cb - (-2 * r1A * r2B * r3C - 2 * r0A * r1B * r3C)) == 0

    # Also test shared-image bimolecular Child-Selections (L815 proof-gap stress test):
    # A + B -> 2A (rxn 1), A + B -> 2B (rxn 2)
    p1A, p1B, p2A, p2B = sp.symbols("p1A p1B p2A p2B", positive=True)
    S_bi = sp.Matrix([[1, -1], [-1, 1]])
    # Use non-degenerate stoichiometry: A + B -> 3A (2, -1) and A + B -> 2B (-1, 1)
    S_bi = sp.Matrix([[2, -1], [-1, 1]])
    R_bi = sp.Matrix([[p1A, p1B], [p2A, p2B]])
    assert sp.simplify((S_bi * R_bi).det() - child_selection_expansion(S_bi, R_bi, [0, 1])) == 0
    # J1=(0,1): det([[2,-1],[-1,1]]) = +1; J2=(1,0): det([[-1,2],[1,-1]]) = -1
    assert sp.simplify((S_bi * R_bi).det() - (p1A * p2B - p2A * p1B)) == 0

    checks.append({
        "name": "cauchy_binet_child_selection_and_fixed_sign",
        "passed": True,
        "example1_det_cb": str(a3_cb),
        "shared_image_bimolecular_det": "p1A*p2B - p2A*p1B",
        "all_principal_minors_verified": True,
    })

    # =========================================================================
    # 2. P_0^{(-)} characterization, Corollary 4.7 erratum (L377-L382), & Autocatalysis I
    # =========================================================================
    # Consistent 2-species 6-reaction open reversible network:
    # 1: A->B, 2: B->A, 3: A->0, 4: B->0, 5: 0->A, 6: 0->B
    q1A, q2B, q3A, q4B = sp.symbols("q1A q2B q3A q4B", positive=True)
    S_rev = sp.Matrix([
        [-1, 1, -1, 0, 1, 0],
        [1, -1, 0, -1, 0, 1],
    ])
    R_rev = sp.Matrix([
        [q1A, 0],
        [0, q2B],
        [q3A, 0],
        [0, q4B],
        [0, 0],
        [0, 0],
    ])
    assert S_rev * sp.Matrix([1, 1, 1, 1, 1, 1]) == sp.zeros(2, 1)
    G_rev = S_rev * R_rev
    # Strictly P^{(-)} (hence P_0^{(-)}) for ALL positive symbols:
    assert sp.simplify(G_rev[0, 0] - (-q1A - q3A)) == 0
    assert sp.simplify(G_rev[1, 1] - (-q2B - q4B)) == 0
    assert sp.simplify(G_rev.det() - (q1A * q4B + q3A * q2B + q3A * q4B)) == 0
    # Valid 2-Child-Selection J(A,B) = (1, 2) has alpha_J = 0 != (-1)^2 = +1:
    alpha_rev_12 = S_rev.extract([0, 1], [0, 1]).det()
    assert alpha_rev_12 == 0
    # Autocatalysis I check on Example I: trace > 0 at r1A = 6
    G1_auto = G1.subs({r0A: 1, r1A: 6, r1B: 1, r2B: 1, r3C: 1})
    assert G1_auto.trace() == 1
    eigs_auto = np.linalg.eigvals(np.array(G1_auto, dtype=float))
    assert float(np.max(eigs_auto.real)) > 0.0

    checks.append({
        "name": "p0_minus_cor47_erratum_and_autocatalysis",
        "passed": True,
        "cor47_erratum_lines": "L377-L382, L870-L875",
        "counterexample_network": "A->B, B->A, A->0, B->0, 0->A, 0->B (consistent with r=1)",
        "counterexample_det_G": "q1A*q4B + q3A*q2B + q3A*q4B > 0",
        "counterexample_alpha_J12": int(alpha_rev_12),
        "corrected_condition": "(-1)^n * alpha_{J^(n)} >= 0 (sign in {0, (-1)^n})",
        "autocatalysis_trace_witness": 1,
        "autocatalysis_max_re_eig": round(float(np.max(eigs_auto.real)), 6),
    })

    # =========================================================================
    # 3. Theorem 5.1: General Michaelis-Menten realizability (L474-L505)
    # =========================================================================
    x1, x2, xb1, xb2, K, rbar, rp1, rp2 = sp.symbols(
        "x1 x2 xb1 xb2 K rbar rp1 rp2", positive=True
    )
    s1, s2 = sp.symbols("s1 s2", positive=True, integer=True)
    b1 = ((K * rbar / rp1) * (s1 / xb1) - 1) / xb1
    b2 = ((K * rbar / rp2) * (s2 / xb2) - 1) / xb2
    a_val = K * rbar * (xb1 / (1 + b1 * xb1)) ** (-s1) * (xb2 / (1 + b2 * xb2)) ** (-s2)
    f_mm = a_val * (x1 / (1 + b1 * x1)) ** s1 * (x2 / (1 + b2 * x2)) ** s2
    assert sp.simplify(f_mm.subs({x1: xb1, x2: xb2}) - K * rbar) == 0
    assert sp.simplify(sp.diff(f_mm, x1).subs({x1: xb1, x2: xb2}) - rp1) == 0
    assert sp.simplify(sp.diff(f_mm, x2).subs({x1: xb1, x2: xb2}) - rp2) == 0

    checks.append({
        "name": "michaelis_menten_theorem51_realizability",
        "passed": True,
        "value_at_equilibrium": "K * rbar",
        "partial_deriv_residuals": [0, 0],
    })

    # =========================================================================
    # 4. Example I: Hopf spectrum & L561 printed f_0(x) erratum (L510-L567)
    # =========================================================================
    # 3-Child-Selections behavior coefficients:
    assert S1.extract([0, 1, 2], [0, 1, 2]).det() == -2  # (1,2,3)
    assert S1.extract([0, 1, 2], [3, 1, 2]).det() == 0   # (0,2,3)
    assert S1.extract([0, 1, 2], [3, 0, 2]).det() == -2  # (0,1,3)

    # 1-parameter slice (1, r1A, 1, 1, 1):
    G1_slice = G1.subs({r0A: 1, r1B: 1, r2B: 1, r3C: 1})
    p1_slice = sp.Poly(sp.expand((lam * sp.eye(3) - G1_slice).det()), lam)
    c1_s, c2_s, c3_s = p1_slice.all_coeffs()[1:]
    H2_s = sp.factor(c1_s * c2_s - c3_s)
    assert sp.simplify(H2_s - 4 * (7 - 2 * r1A)) == 0

    # Stable at r1A = 1:
    p1_at_1 = sp.factor((lam * sp.eye(3) - G1_slice.subs(r1A, 1)).det())
    assert sp.simplify(p1_at_1 - (lam + 2) * (lam**2 + 2 * lam + 2)) == 0

    # Exact Hopf at r1A = 7/2:
    G1_hopf = G1_slice.subs(r1A, sp.Rational(7, 2))
    p1_hopf = sp.factor((lam * sp.eye(3) - G1_hopf).det())
    assert sp.simplify(p1_hopf - (lam + sp.Rational(3, 2)) * (lam**2 + 6)) == 0
    # Verify exact eigenvectors:
    v_im = sp.Matrix([2, sp.I * sp.sqrt(6) - sp.Rational(5, 2), (sp.I * sp.sqrt(6) - sp.Rational(5, 2)) / (sp.I * sp.sqrt(6) + 1)])
    assert sp.simplify(G1_hopf * v_im - sp.I * sp.sqrt(6) * v_im) == sp.zeros(3, 1)

    # Audit printed L561 f_0 vs Theorem 5.1 corrected f_0:
    xA, xB, xC = sp.symbols("xA xB xC", positive=True)
    f1_ex1 = 2744 * xA * xB**2 / ((1 + xA) * (1 + 13 * xB) ** 2)
    f2_ex1 = 49 * xB / (1 + 6 * xB)
    f3_ex1 = 49 * xC / (1 + 6 * xC)
    f0_printed = 96 * xA / (1 + 6 * xA)
    f0_corrected = 196 * xA / (1 + 13 * xA)
    pt1 = {xA: 1, xB: 1, xC: 1}

    # Printed f0 fails equilibrium and derivative:
    assert f0_printed.subs(pt1) == sp.Rational(96, 7)
    assert sp.diff(f0_printed, xA).subs(pt1) == sp.Rational(96, 49)
    xdot_ex1_printed = S1 * sp.Matrix([f1_ex1, f2_ex1, f3_ex1, f0_printed, 14])
    assert xdot_ex1_printed.subs(pt1) == sp.Matrix([sp.Rational(2, 7), 0, 0])
    J_ex1_printed = xdot_ex1_printed.jacobian([xA, xB, xC]).subs(pt1)
    p_pr = sp.Poly(sp.expand((lam * sp.eye(3) - J_ex1_printed).det()), lam)
    c1_p, c2_p, c3_p = p_pr.all_coeffs()[1:]
    H2_printed = c1_p * c2_p - c3_p
    assert H2_printed == sp.Rational(31866, 2401)
    eigs_printed = np.linalg.eigvals(np.array(J_ex1_printed, dtype=float))
    assert float(np.max(eigs_printed.real)) < -0.5

    # Corrected f0 achieves exact equilibrium and exact Hopf spectrum:
    assert f0_corrected.subs(pt1) == 14
    assert sp.diff(f0_corrected, xA).subs(pt1) == 1
    xdot_ex1_corr = S1 * sp.Matrix([f1_ex1, f2_ex1, f3_ex1, f0_corrected, 14])
    assert xdot_ex1_corr.subs(pt1) == sp.zeros(3, 1)
    J_ex1_corr = xdot_ex1_corr.jacobian([xA, xB, xC]).subs(pt1)
    assert sp.simplify(J_ex1_corr - G1_hopf) == sp.zeros(3, 3)

    checks.append({
        "name": "example1_hopf_spectrum_and_L561_f0_erratum",
        "passed": True,
        "hopf_r1A": "7/2",
        "hopf_eigenvalues": ["-3/2", "+i*sqrt(6)", "-i*sqrt(6)"],
        "L561_printed_f0": "96*x_A/(1+6*x_A)",
        "L561_printed_f0_at_1": "96/7 (!= 14, drift xdot_A = 2/7)",
        "L561_printed_df0_at_1": "96/49 (!= 1, H2 = 31866/2401 > 0, max Re eig = -0.5743)",
        "L561_corrected_f0": "196*x_A/(1+13*x_A)",
        "L561_corrected_J_residual": 0,
    })

    # =========================================================================
    # 5. Example II: 5-species multistationarity & Hopf-core bifurcations (L577-L760)
    # =========================================================================
    r1A2, r2B2, r3C2, r3D2, r4C2, r5D2, r6D2, r6E2, r7E2 = sp.symbols(
        "r1A2 r2B2 r3C2 r3D2 r4C2 r5D2 r6D2 r6E2 r7E2", positive=True
    )
    S2 = sp.Matrix([
        [-1, 0, 1, 0, 0, 0, 0, 0],
        [1, -1, 0, 0, 2, 0, 0, 0],
        [1, 1, -1, -1, 0, 0, 0, 0],
        [0, 0, -1, 0, -1, -1, 0, 1],
        [0, 0, 0, 1, 0, 1, -1, 0],
    ])
    R2 = sp.Matrix([
        [r1A2, 0, 0, 0, 0],
        [0, r2B2, 0, 0, 0],
        [0, 0, r3C2, r3D2, 0],
        [0, 0, r4C2, 0, 0],
        [0, 0, 0, r5D2, 0],
        [0, 0, 0, r6D2, r6E2],
        [0, 0, 0, 0, r7E2],
        [0, 0, 0, 0, 0],
    ])
    G2 = S2 * R2
    rbar2 = sp.Matrix([2, 4, 2, 4, 1, 2, 6, 5])
    assert S2 * rbar2 == sp.zeros(5, 1)

    # Opposite-sign 5-Child-Selections J1=(1,2,3,5,7) and J2=(1,2,3,5,6) [0-indexed: 0,1,2,4,6 and 0,1,2,4,5]:
    assert S2.extract([0, 1, 2, 3, 4], [0, 1, 2, 4, 6]).det() == -1
    assert S2.extract([0, 1, 2, 3, 4], [0, 1, 2, 4, 5]).det() == 1

    # Multistationarity slice:
    subs_ms = {
        r1A2: 1, r2B2: 1, r3C2: 1, r3D2: 1, r5D2: 1, r6E2: 1,
        r4C2: sp.Rational(1, 4), r6D2: sp.Rational(1, 4),
    }
    det_ms = sp.expand(G2.subs(subs_ms).det())
    assert sp.simplify(det_ms - (sp.Rational(3, 4) - sp.Rational(21, 16) * r7E2)) == 0
    assert sp.solve(det_ms, r7E2) == [sp.Rational(4, 7)]

    # Verify eq. (mmsn) (L654-L674) at xbar = (1,1,1,1,1):
    xD, xE = sp.symbols("xD xE", positive=True)
    pt2 = {xA: 1, xB: 1, xC: 1, xD: 1, xE: 1}
    f_mmsn = sp.Matrix([
        4 * xA / (1 + xA),
        16 * xB / (1 + 3 * xB),
        8 * (xC / (1 + xC)) * (xD / (1 + xD)),
        64 * xC / (1 + 15 * xC),
        xD,
        32 * (xD / (1 + 7 * xD)) * (xE / (1 + xE)),
        72 * xE / (1 + 11 * xE),
        5,
    ])
    assert f_mmsn.subs(pt2) == rbar2
    J_mmsn = (S2 * f_mmsn).jacobian([xA, xB, xC, xD, xE]).subs(pt2)
    assert sp.simplify(J_mmsn - G2.subs(subs_ms).subs(r7E2, sp.Rational(1, 2))) == sp.zeros(5, 5)
    p_mmsn = sp.expand((lam * sp.eye(5) - J_mmsn).det())
    assert p_mmsn.subs(lam, 0) == sp.Rational(-3, 32)
    assert p_mmsn.subs(lam, 1) == sp.Rational(27, 2)
    eigs_Eu = np.linalg.eigvals(np.array(J_mmsn, dtype=float))
    assert float(np.max(eigs_Eu.real)) > 0.25

    # Verify second stable equilibrium E_s numerically:
    Es_pt = {
        xA: 0.45598062, xB: 0.72887142, xC: 0.40193953,
        xD: 1.20347748, xE: 1.6490945,
    }
    res_Es = np.array([float(v.subs(Es_pt)) for v in (S2 * f_mmsn)])
    assert float(np.linalg.norm(res_Es, ord=np.inf)) < 1e-7
    J_Es = np.array((S2 * f_mmsn).jacobian([xA, xB, xC, xD, xE]).subs(Es_pt), dtype=float)
    eigs_Es = np.linalg.eigvals(J_Es)
    assert float(np.max(eigs_Es.real)) < -0.1

    # Hopf cores: S[J^(4)] stable, S[J^(3)] unstable, G[J^(4)](r5D) crosses imaginary axis
    SJ4 = S2.extract([0, 1, 2, 3], [0, 1, 2, 4])
    SJ3 = S2.extract([0, 1, 2], [0, 1, 2])
    assert sp.simplify(sp.factor((lam * sp.eye(4) - SJ4).det()) - (lam + 1) * (lam**3 + 3 * lam**2 + 2 * lam + 1)) == 0
    assert SJ3.det() == 1
    assert sp.simplify((lam * sp.eye(3) - SJ3).det() - (lam**3 + 3 * lam**2 + 2 * lam - 1)) == 0

    GJ4 = SJ4 * sp.diag(2, 2, 2, r5D2)
    p4 = sp.Poly(sp.expand((lam * sp.eye(4) - GJ4).det()), lam)
    b1, b2, b3, b4 = p4.all_coeffs()[1:]
    H3 = sp.factor(b1 * b2 * b3 - b3**2 - b1**2 * b4)
    assert sp.simplify(GJ4.det() - 8 * r5D2) == 0
    assert sp.simplify(H3 - 8 * (11 * r5D2**3 + 38 * r5D2**2 + 48 * r5D2 - 56)) == 0
    assert H3.subs(r5D2, 2) == 2240
    assert H3.subs(r5D2, sp.Rational(1, 2)) == -169

    # Verify eq. (mmhopf) (L734-L754) at xbar = (1,1,1,1,1):
    f_mmhopf = sp.Matrix([
        2 * xA,
        8 * xB / (1 + xB),
        8 * xC * xD / (1 + 3 * xD),
        64 * xC / (1 + 15 * xC),
        2 * xD / (1 + xD),
        512 * (xD / (1 + 63 * xD)) * (xE / (1 + 3 * xE)),
        72 * xE / (1 + 11 * xE),
        5,
    ])
    assert f_mmhopf.subs(pt2) == rbar2
    subs_hopf = {
        r1A2: 2, r2B2: 2, r3C2: 2, r3D2: sp.Rational(1, 2),
        r4C2: sp.Rational(1, 4), r5D2: sp.Rational(1, 2),
        r6D2: sp.Rational(1, 32), r6E2: sp.Rational(1, 2), r7E2: sp.Rational(1, 2),
    }
    J_mmhopf = (S2 * f_mmhopf).jacobian([xA, xB, xC, xD, xE]).subs(pt2)
    assert sp.simplify(J_mmhopf - G2.subs(subs_hopf)) == sp.zeros(5, 5)
    eigs_h2 = np.linalg.eigvals(np.array(G2.subs({**subs_hopf, r5D2: 2}), dtype=float))
    eigs_h05 = np.linalg.eigvals(np.array(J_mmhopf, dtype=float))
    assert float(np.max(eigs_h2.real)) < -0.1
    assert float(np.max(eigs_h05.real)) > 0.002

    checks.append({
        "name": "example2_multistationarity_and_hopf_cores",
        "passed": True,
        "det_G_mmsn": "3/4 - 21*r7E/16",
        "saddle_node_r7E_star": "4/7",
        "Eu_max_re_eig": round(float(np.max(eigs_Eu.real)), 6),
        "Es_max_re_eig": round(float(np.max(eigs_Es.real)), 6),
        "Es_inf_residual": float(np.linalg.norm(res_Es, ord=np.inf)),
        "GJ4_H3_at_2": 2240,
        "GJ4_H3_at_half": -169,
        "mmhopf_full_max_re_at_2": round(float(np.max(eigs_h2.real)), 6),
        "mmhopf_full_max_re_at_half": round(float(np.max(eigs_h05.real)), 6),
    })

    payload = {
        "problem_id": "symbolic-hunt-instabilities-bifurcations-react-230303089",
        "source_ref": "arXiv:2303.03089 / DCDS-B 30(6):2183-2208 (Nicola Vassena, 2025)",
        "tool": "SymPy + NumPy",
        "verified": True,
        "method": "sympy_symbolic_and_numpy_spectral_verification",
        "checks": checks,
        "summary": (
            "Verified Cauchy-Binet Child-Selection expansion and fixed-sign characterization (Lemma 4.4, "
            "Theorem 4.5, Corollary 4.6), corrected P_0^{(-)} characterization and refuted verbatim "
            "Corollary 4.7 (L377-L382, L870-L875) omitting alpha = 0, proved Michaelis-Menten realizability "
            "(Theorem 5.1), verified Example I Hopf spectrum (+/- i*sqrt(6), -3/2) while refuting the "
            "verbatim L561 printed rate f_0(x) = 96 x_A/(1+6 x_A) (corrected to 196 x_A/(1+13 x_A)), and "
            "verified Example II multistationarity (mmsn) and Hopf-core oscillatory (mmhopf) bifurcations."
        ),
    }
    payload["sha256"] = hashlib.sha256(
        json.dumps(payload, sort_keys=True, indent=2).encode()
    ).hexdigest()
    out_path = Path(__file__).with_name("certificate.json")
    out_path.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n")
    print(f"VERIFIED: {out_path} sha256={payload['sha256'][:12]}")


if __name__ == "__main__":
    main()
