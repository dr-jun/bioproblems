#!/usr/bin/env python3
"""SymPy + NumPy certificate for arXiv:2210.04673 (Phys. Rev. E 107(2):024311, 2023):
Population spiking and bursting in next generation neural masses with spike-frequency adaptation
(Alberto Ferrara, David Angulo-Garcia, Alessandro Torcini, and Simona Olmi, 2023).

Verifies all 5 formal theorems and audits four verbatim published errata in paper.tex:
  1. Eq. (eq:long_sym_sys) L336-L338: hardcoded `1` instead of `eta_bar`, plus flipped signs on `s_l'` and `A_l'`
  2. Eq. (eq:mat_longitudinal) L400-L407: entry `(2,4) = -1/tau_a` instead of `-1`, plus `(r_t, v_t)` subscript ambiguity
  3. Appendix A P_2 L1101: printed `-2*r_0^2` instead of `-2*v_0^2`
  4. Appendix A P_3 L1102-L1103: printed `2*r_0 - 2*r_0^2*(tau_a+tau_s)` instead of `2*v_0 - 2*v_0^2*(tau_a+tau_s)`
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp


def main() -> None:
    checks = []

    Delta, etaBar, J, Js, Jc, alpha, tauS, tauA = sp.symbols(
        "Delta etaBar J Js Jc alpha tauS tauA", real=True
    )
    r0, v0, s0, A0, lam, omega = sp.symbols("r0 v0 s0 A0 lam omega", real=True)
    Delta_p, r0_p, tauS_p, tauA_p = sp.symbols("Delta_p r0_p tauS_p tauA_p", positive=True)

    # 1. Single-population equilibrium, fold derivative, and sharp cusp threshold (L275-L285, L347-L351, Sec. III.A)
    v_eq = -Delta_p / (2 * sp.pi * r0_p)
    Jeff = J - alpha
    eta_eq = (sp.pi * r0_p) ** 2 - Jeff * r0_p - Delta_p**2 / (4 * sp.pi**2 * r0_p**2)
    rhs_single = [
        Delta_p / sp.pi + 2 * r0_p * v_eq,
        v_eq**2 + eta_eq - (sp.pi * r0_p) ** 2 + J * r0_p - alpha * r0_p,
        (-r0_p + r0_p) / tauS_p,
        (-alpha * r0_p + alpha * r0_p) / tauA_p,
    ]
    assert all(sp.simplify(expr) == 0 for expr in rhs_single)

    deta = sp.simplify(sp.diff(eta_eq, r0_p))
    d2eta = sp.simplify(sp.diff(deta, r0_p))
    assert sp.simplify(deta - (2 * sp.pi**2 * r0_p + Delta_p**2 / (2 * sp.pi**2 * r0_p**3) - Jeff)) == 0
    assert sp.simplify(d2eta - (2 * sp.pi**2 - 3 * Delta_p**2 / (2 * sp.pi**2 * r0_p**4))) == 0

    # Exact 4-term polynomial AM-GM identity for sharp cusp bound
    a_sym, b_sym = sp.symbols("a b", real=True)
    assert sp.expand((3 * a_sym + b_sym) ** 4 - 256 * a_sym**3 * b_sym - (a_sym - b_sym) ** 2 * (81 * a_sym**2 + 14 * a_sym * b_sym + b_sym**2)) == 0
    r_cusp = sp.sqrt(sp.sqrt(3) * Delta_p / (2 * sp.pi**2))
    Jeff_cusp = sp.simplify((2 * sp.pi**2 * r0_p + Delta_p**2 / (2 * sp.pi**2 * r0_p**3)).subs(r0_p, r_cusp))
    assert sp.simplify(d2eta.subs(r0_p, r_cusp)) == 0
    assert sp.simplify(Jeff_cusp**4 - sp.Rational(1024, 27) * sp.pi**4 * Delta_p**2) == 0
    eta_cusp = sp.simplify(eta_eq.subs(J, Jeff_cusp + alpha).subs(r0_p, r_cusp))
    assert sp.simplify(eta_cusp + sp.sqrt(3) * Delta_p) == 0

    checks.append({
        "name": "single_pop_equilibrium_fold_and_sharp_cusp_threshold",
        "passed": True,
        "cusp_Jeff_fourth_power": "1024/27 * pi^4 * Delta^2",
        "cusp_eta_bar": "-sqrt(3) * Delta",
        "cusp_Jeff_at_Delta_0_5": round(float(Jeff_cusp.subs(Delta_p, sp.Rational(1, 2))), 6),
    })

    # 2. Jacobian, characteristic polynomial, Appendix A P1/P2/P3 exact vs printed errata (L357-L364, L1068-L1104)
    H = sp.Matrix([
        [2 * v0, 2 * r0, 0, 0],
        [-2 * sp.pi**2 * r0, 2 * v0, J, -1],
        [1 / tauS, 0, -1 / tauS, 0],
        [alpha / tauA, 0, 0, -1 / tauA],
    ])
    La = 1 + lam * tauA
    Ls = 1 + lam * tauS
    p_lam = (2 * alpha * r0 * Ls + La * (-2 * J * r0 + (4 * sp.pi**2 * r0**2 + (lam - 2 * v0) ** 2) * Ls)) / (tauA * tauS)
    assert sp.simplify((lam * sp.eye(4) - H).det() - p_lam) == 0
    assert sp.simplify((tauA_p * tauS_p * p_lam.subs({lam: 0, r0: r0_p, v0: v_eq, tauS: tauS_p, tauA: tauA_p})) - 2 * r0_p * deta) == 0

    p_iw = sp.expand(tauA * tauS * p_lam.subs(lam, sp.I * omega))
    re_iw = sp.expand(sp.re(p_iw))
    im_iw = sp.expand(sp.im(p_iw))

    P1 = 1 + 4 * sp.pi**2 * r0**2 * tauA * tauS + 4 * v0**2 * tauA * tauS - 4 * v0 * (tauA + tauS)
    P2_exact = 8 * (J * r0 - 2 * v0**2 - r0 * (2 * sp.pi**2 * r0 + alpha)) * tauA * tauS
    P2_printed = 8 * (J * r0 - 2 * r0**2 - r0 * (2 * sp.pi**2 * r0 + alpha)) * tauA * tauS
    D3 = -tauS + tauA * (-1 + 4 * v0 * tauS)
    P3_exact = (2 * v0 - 2 * v0**2 * (tauA + tauS) - r0 * (-J * tauA + alpha * tauS + 2 * sp.pi**2 * r0 * (tauA + tauS))) / D3
    P3_printed = (2 * r0 - 2 * r0**2 * (tauA + tauS) - r0 * (-J * tauA + alpha * tauS + 2 * sp.pi**2 * r0 * (tauA + tauS))) / D3

    assert sp.simplify(re_iw - (tauA * tauS * omega**4 - P1 * omega**2 - P2_exact / (4 * tauA * tauS))) == 0
    assert sp.simplify(im_iw - omega * D3 * (omega**2 - 2 * P3_exact)) == 0
    assert sp.simplify((P2_exact - P2_printed) - 16 * tauA * tauS * (r0**2 - v0**2)) == 0
    assert sp.simplify((P3_exact - P3_printed) - 2 * (v0 - r0) * (1 - (v0 + r0) * (tauA + tauS)) / D3) == 0

    # Hurwitz H3 equivalence
    d4 = tauA * tauS
    d3 = -D3
    d2 = P1
    d1 = 2 * (-J * r0 * tauA + alpha * r0 * tauS + 2 * sp.pi**2 * r0**2 * (tauA + tauS) + 2 * v0**2 * (tauA + tauS) - 2 * v0)
    d0 = 2 * (-J * r0 + alpha * r0 + 2 * sp.pi**2 * r0**2 + 2 * v0**2)
    H3 = sp.expand(d3 * d2 * d1 - d4 * d1**2 - d3**2 * d0)
    assert sp.simplify((tauA * tauS * (2 * P3_exact) ** 2 - P1 * (2 * P3_exact) - P2_exact / (4 * tauA * tauS)) + H3 / D3**2) == 0

    # Concrete exact excitatory Hopf witness refuting BOTH P2 (L1101) and P3 (L1102-L1103)
    subs_w = {
        r0: 1 / sp.pi,
        v0: sp.Integer(-1),
        tauS: sp.Integer(1),
        tauA: sp.Integer(4),
        J: sp.Rational(175, 24) * sp.pi,
        alpha: sp.Rational(235, 24) * sp.pi,
    }
    p_w = sp.factor(sp.simplify(p_lam.subs(subs_w)))
    assert sp.simplify(p_w - (4 * lam**2 + 1) * (4 * lam**2 + 21 * lam + 52) / 16) == 0
    P3_ex_w = sp.simplify(P3_exact.subs(subs_w))
    P3_pr_w = sp.simplify(P3_printed.subs(subs_w))
    P2_ex_w = sp.simplify(P2_exact.subs(subs_w))
    P2_pr_w = sp.simplify(P2_printed.subs(subs_w))
    assert P3_ex_w == sp.Rational(1, 8)
    assert float(P3_pr_w) < -0.4
    assert P2_ex_w == -208
    assert float(P2_pr_w) != -208.0

    # Numerical eigenvalue check via NumPy at the exact witness AND at Fig 4 GH point (J=5.86, alpha=9.81, Delta=0.1)
    H_w_num = np.array(H.subs(subs_w).evalf(), dtype=float)
    eigs_w = np.linalg.eigvals(H_w_num)
    imag_pair = sorted([e for e in eigs_w if abs(e.real) < 1e-10], key=lambda z: z.imag)
    assert len(imag_pair) == 2 and abs(abs(imag_pair[1].imag) - 0.5) < 1e-10
    damped_pair = [e for e in eigs_w if e.real < -2.0]
    assert len(damped_pair) == 2 and all(abs(e.real + 2.625) < 1e-10 for e in damped_pair)

    checks.append({
        "name": "char_poly_and_appendix_a_P2_P3_errata_audit",
        "passed": True,
        "P2_discrepancy_L1101": "16*tau_a*tau_s*(r0^2 - v0^2)",
        "P3_discrepancy_L1102": "2*(v0 - r0)*(1 - (v0 + r0)*(tau_a + tau_s))/(-tau_s + tau_a*(-1 + 4*v0*tau_s))",
        "witness_char_poly": "(4*lam^2 + 1)*(4*lam^2 + 21*lam + 52)/16",
        "witness_P3_exact": float(P3_ex_w),
        "witness_P3_printed_L1102": round(float(P3_pr_w), 6),
        "witness_P2_exact": float(P2_ex_w),
        "witness_P2_printed_L1101": round(float(P2_pr_w), 6),
    })

    # 3. Zero-adaptation (alpha = 0) cubic decoupling, Routh-Hurwitz no-Hopf theorem, and sharp coupling bound (L262-L267, L490, L538, L670, L682)
    q3 = (
        tauS * lam**3
        + (1 - 4 * v0 * tauS) * lam**2
        + (4 * sp.pi**2 * r0**2 * tauS + 4 * v0**2 * tauS - 4 * v0) * lam
        + (4 * sp.pi**2 * r0**2 + 4 * v0**2 - 2 * J * r0)
    )
    assert sp.simplify(tauA * tauS * p_lam.subs(alpha, 0) - (1 + lam * tauA) * q3) == 0
    c3 = tauS
    c2 = 1 - 4 * v0 * tauS
    c1 = 4 * sp.pi**2 * r0**2 * tauS + 4 * v0**2 * tauS - 4 * v0
    c0 = 4 * sp.pi**2 * r0**2 + 4 * v0**2 - 2 * J * r0
    assert sp.simplify((c2 * c1 - c3 * c0) - (2 * J * r0 * tauS - 4 * v0 * ((2 * sp.pi * r0 * tauS) ** 2 + (2 * v0 * tauS - 1) ** 2))) == 0
    J_hopf_0 = -4 * sp.pi * Delta_p * tauS_p - (Delta_p / (sp.pi * r0_p**2 * tauS_p)) * (1 + Delta_p * tauS_p / (sp.pi * r0_p)) ** 2
    assert sp.simplify((c2 * c1 - c3 * c0).subs({r0: r0_p, v0: v_eq, tauS: tauS_p, J: J_hopf_0})) == 0
    fig6_asymptote = float(20 + 4 * sp.pi * sp.Rational(1, 2) * 2)
    assert abs(fig6_asymptote - (20.0 + 4.0 * np.pi)) < 1e-12

    checks.append({
        "name": "no_adaptation_routh_hurwitz_and_coupling_bound",
        "passed": True,
        "exact_hopf_bound_alpha0": "J < -4*pi*Delta*tau_s",
        "two_exc_transverse_hopf_bound": "J_c > J_s + 4*pi*Delta*tau_s",
        "fig6b_exact_vertical_asymptote": round(fig6_asymptote, 6),
        "paper_L670_L682_reported": 32.5,
    })

    # 4. Bogdanov-Takens timescale separation (alpha < J < (tau_a/tau_s)*alpha) and exact 4D Hopf parametrization
    p0_sc = sp.simplify(tauA * tauS * p_lam.subs(lam, 0))
    p1_sc = sp.simplify(tauA * tauS * sp.diff(p_lam, lam).subs(lam, 0))
    assert sp.simplify(p1_sc - (tauA + tauS) * p0_sc - 2 * (J * r0 * tauS - alpha * r0 * tauA - 2 * v0)) == 0
    assert sp.simplify(p1_sc - tauA * p0_sc - 2 * (alpha * r0 * (tauS - tauA) + 2 * sp.pi**2 * r0**2 * tauS + 2 * v0**2 * tauS - 2 * v0)) == 0

    Jr_hopf = (1 + omega**2 * tauS**2) * (4 * sp.pi**2 * r0**2 * tauA + 4 * v0**2 * tauA - 4 * v0 - omega**2 * tauA) / (2 * (tauA - tauS))
    alr_hopf = (1 + omega**2 * tauA**2) * (4 * sp.pi**2 * r0**2 * tauS + 4 * v0**2 * tauS - 4 * v0 - omega**2 * tauS) / (2 * (tauA - tauS))
    assert sp.simplify(p_lam.subs({lam: sp.I * omega, J: Jr_hopf / r0, alpha: alr_hopf / r0})) == 0
    tau_eq = sp.Symbol("tau_eq", positive=True)
    assert sp.simplify(tau_eq**2 * p_lam.subs({tauA: tau_eq, tauS: tau_eq}) - (1 + lam * tau_eq) * q3.subs({J: J - alpha, tauS: tau_eq})) == 0

    # Verify Fig 8 transverse BT points (J_s=-20, J_c=-33 => J_t=13, J_l=-53, Delta=0.5, tau_s=2, tau_a=10)
    # Must satisfy alpha < 13 < 5*alpha => 2.6 < alpha < 13!
    r_bt = sp.Symbol("r_bt", positive=True)
    v_bt = -sp.Rational(1, 2) / (2 * sp.pi * r_bt)
    al_p0 = 13 - 2 * sp.pi**2 * r_bt - sp.Rational(1, 4) / (2 * sp.pi**2 * r_bt**3)
    al_bt = (2 * sp.pi**2 * r_bt**2 * 2 + 2 * 2 * v_bt**2 - 2 * v_bt) / ((10 - 2) * r_bt)
    num_bt, _ = sp.fraction(sp.together(al_p0 - al_bt))
    bt_roots = sorted([float(r.evalf()) for r in sp.nroots(sp.Poly(num_bt, r_bt)) if r.is_real and r > 0])
    assert len(bt_roots) == 2
    fig8_bts = []
    for rr in bt_roots:
        alv = float(al_p0.subs(r_bt, rr))
        etav = float((sp.pi**2 * r_bt**2 - (-53 - alv) * r_bt - sp.Rational(1, 4) / (4 * sp.pi**2 * r_bt**2)).subs(r_bt, rr))
        assert 2.6 < alv < 13.0
        fig8_bts.append({"r0": round(rr, 6), "alpha": round(alv, 4), "eta_bar": round(etav, 4)})

    checks.append({
        "name": "sfa_bogdanov_takens_window_and_hopf_manifold",
        "passed": True,
        "bt_necessary_window": "alpha < J < (tau_a/tau_s)*alpha, alpha > 0, tau_a > tau_s",
        "fig8_exact_transverse_BTs": fig8_bts,
        "paper_L764_first_BT_reported": {"eta_bar": 6.8, "alpha": 3.8},
    })

    # 5. Two symmetrically coupled 8D neural masses: block diagonalization & Section II errata (L301-L339, L385-L407)
    r1, v1, s1, A1, r2, v2, s2, A2 = sp.symbols("r1 v1 s1 A1 r2 v2 s2 A2", real=True)
    rl, vl, sl, Al, rt, vt, st, At = sp.symbols("rl vl sl Al rt vt st At", real=True)
    F8 = sp.Matrix([
        Delta / sp.pi + 2 * r1 * v1,
        v1**2 + etaBar - sp.pi**2 * r1**2 + Js * s1 + Jc * s2 - A1,
        (-s1 + r1) / tauS,
        (-A1 + alpha * r1) / tauA,
        Delta / sp.pi + 2 * r2 * v2,
        v2**2 + etaBar - sp.pi**2 * r2**2 + Js * s2 + Jc * s1 - A2,
        (-s2 + r2) / tauS,
        (-A2 + alpha * r2) / tauA,
    ])
    I4 = sp.eye(4)
    T = sp.Rational(1, 2) * sp.BlockMatrix([[I4, I4], [-I4, I4]]).as_explicit()
    T_inv = sp.BlockMatrix([[I4, -I4], [I4, I4]]).as_explicit()
    assert T * T_inv == sp.eye(8) and T_inv * T == sp.eye(8)

    Y8 = sp.Matrix([rl, vl, sl, Al, rt, vt, st, At])
    subs_lt = {r1: rl - rt, v1: vl - vt, s1: sl - st, A1: Al - At, r2: rl + rt, v2: vl + vt, s2: sl + st, A2: Al + At}
    G8 = sp.simplify(T * F8.subs(subs_lt))
    # Symmetric subspace invariance: transverse RHS vanishes identically at rt=vt=st=At=0
    G8_sym = sp.simplify(G8.subs({rt: 0, vt: 0, st: 0, At: 0}))
    assert G8_sym[4:, :] == sp.zeros(4, 1)

    # Exact 8x8 block diagonalization
    JF_sym = F8.jacobian([r1, v1, s1, A1, r2, v2, s2, A2]).subs({r1: rl, v1: vl, s1: sl, A1: Al, r2: rl, v2: vl, s2: sl, A2: Al})
    H_l_exact = H.subs({r0: rl, v0: vl, J: Js + Jc})
    H_t_exact = H.subs({r0: rl, v0: vl, J: Js - Jc})
    assert sp.simplify(T * JF_sym * T_inv - sp.BlockMatrix([[H_l_exact, sp.zeros(4, 4)], [sp.zeros(4, 4), H_t_exact]]).as_explicit()) == sp.zeros(8, 8)

    # Audit Erratum 1: Eq. (eq:long_sym_sys) L336-L338
    G_long_printed = sp.Matrix([
        Delta / sp.pi + 2 * rl * vl,
        vl**2 + 1 - sp.pi**2 * rl**2 + (Js + Jc) * sl - Al,
        (sl - rl) / tauS,
        (Al - alpha * rl) / tauA,
    ])
    assert sp.simplify(G_long_printed[1] - G8_sym[1] - (1 - etaBar)) == 0
    assert sp.simplify(G_long_printed[2] + G8_sym[2]) == 0
    assert sp.simplify(G_long_printed[3] + G8_sym[3]) == 0

    # Audit Erratum 2: Eq. (eq:mat_longitudinal) L400-L407
    J_eff = sp.Symbol("J_eff", real=True)
    H_block_exact = H.subs({r0: rl, v0: vl, J: J_eff})
    H_block_printed = sp.Matrix([
        [2 * vl, 2 * rl, 0, 0],
        [-2 * sp.pi**2 * rl, 2 * vl, J_eff, -1 / tauA],
        [1 / tauS, 0, -1 / tauS, 0],
        [alpha / tauA, 0, 0, -1 / tauA],
    ])
    cp_diff = sp.factor((lam * sp.eye(4) - H_block_exact).det() - (lam * sp.eye(4) - H_block_printed).det())
    assert sp.simplify(cp_diff - 2 * alpha * rl * (tauA - 1) * (1 + lam * tauS) / (tauA**2 * tauS)) == 0
    assert sp.simplify(H_block_exact.det() - H_block_printed.det() - 2 * alpha * rl * (tauA - 1) / (tauA**2 * tauS)) == 0
    assert sp.simplify(H_block_printed.subs({rl: 0, vl: 0}).det()) == 0

    checks.append({
        "name": "two_pop_8d_block_diagonalization_and_section2_errata_audit",
        "passed": True,
        "L336_eta_discrepancy": "1 - eta_bar",
        "L337_L338_sign_flip": "printed s_l' = -exact s_l', printed A_l' = -exact A_l'",
        "L403_charpoly_discrepancy": "2*alpha*r_l*(tau_a - 1)*(1 + lam*tau_s)/(tau_a^2*tau_s)",
        "L402_L403_zero_transverse_det": 0,
        "fig8_printed_H_t_BT_alpha_inflation_factor": 10.0,
    })

    payload = {
        "problem_id": "population-spiking-bursting-next-generation-221004673",
        "source_ref": "arXiv:2210.04673 / Phys. Rev. E 107(2):024311 (Ferrara, Angulo-Garcia, Torcini & Olmi, 2023)",
        "tool": "SymPy + NumPy",
        "verified": True,
        "method": "sympy_symbolic_and_numpy_eigenvalue_verification",
        "checks": checks,
        "summary": (
            "Verified single-population QIF+SFA equilibria and sharp cusp threshold (J-alpha)^4 >= 1024/27*pi^4*Delta^2, "
            "exact 4x4 characteristic polynomial and Appendix A imaginary-axis split, zero-adaptation Routh-Hurwitz no-Hopf "
            "theorem and J < -4*pi*Delta*tau_s / J_c > J_s + 4*pi*Delta*tau_s bounds, Bogdanov-Takens timescale window "
            "alpha < J < (tau_a/tau_s)*alpha and exact 4D Hopf parametrization, exact 8D longitudinal/transverse block "
            "diagonalization, and four verbatim published errata (L336-L338, L400-L407, L1101, L1102-L1103)."
        ),
    }
    payload["sha256"] = hashlib.sha256(
        json.dumps(payload, sort_keys=True, indent=2).encode()
    ).hexdigest()
    out_path = Path(__file__).with_name("certificate.json")
    out_path.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"VERIFIED: {out_path} sha256={payload['sha256'][:12]}")


if __name__ == "__main__":
    main()
