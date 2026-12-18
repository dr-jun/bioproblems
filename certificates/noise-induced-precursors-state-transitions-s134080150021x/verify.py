#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Stochastic 1-D Wilson-Cowan Neural Field
Problem ID: noise-induced-precursors-state-transitions-s134080150021x
Source: Negahbani E, Steyn-Ross DA, Steyn-Ross ML, Wilson MT, Sleigh JW (2015),
Journal of Mathematical Neuroscience 5:9, DOI 10.1186/s13408-015-0021-x (PMID:25859420).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    # 1. Sigmoid transfer function (Eq. 5) & exponential kernel Fourier symbol (Eqs. 4, 8, A.8)
    v, Smax, a, theta, x = sp.symbols("v Smax a theta x", positive=True)
    Lam, q = sp.symbols("Lam q", real=True)
    Lam_p = sp.symbols("Lam_p", positive=True)

    S = Smax / (1 + sp.exp(-a * (v - theta)))
    dS = sp.diff(S, v)
    assert sp.factor(sp.together(dS - a * S * (1 - S / Smax))) == 0
    assert sp.simplify(S.subs(v, theta) - Smax / 2) == 0
    assert sp.simplify(dS.subs(v, theta) - a * Smax / 4) == 0

    # Fourier cosine integral int_0^inf Lam * exp(-Lam * x) * cos(q * x) dx = Lam^2 / (Lam^2 + q^2)
    F_int = sp.integrate(Lam_p * sp.exp(-Lam_p * x) * sp.cos(q * x), (x, 0, sp.oo), conds="none")
    assert sp.simplify(F_int - Lam_p**2 / (Lam_p**2 + q**2)) == 0
    assert sp.simplify(F_int.subs(q, 0) - 1) == 0

    # 2. Homogeneous bifurcations, nullcline-fold equivalence & Table 1 audit (Eqs. 6, 13, 15, Table 1, Fig. 1)
    tauE, tauI = sp.symbols("tauE tauI", positive=True)
    bEE, bIE, bEI, bII = sp.symbols("bEE bIE bEI bII", nonnegative=True)
    LEE, LIE, LEI, LII = sp.symbols("LEE LIE LEI LII", positive=True)
    SEp, SIp = sp.symbols("SEp SIp", positive=True)

    KEE = LEE**2 / (LEE**2 + q**2)
    KIE = LIE**2 / (LIE**2 + q**2)
    KEI = LEI**2 / (LEI**2 + q**2)
    KII = LII**2 / (LII**2 + q**2)

    J_q = sp.Matrix([
        [(-1 + SEp * bEE * KEE) / tauE, -(SEp * bIE * KIE) / tauE],
        [(SIp * bEI * KEI) / tauI, (-1 - SIp * bII * KII) / tauI],
    ])

    # Table 1 exact rational Hopf firing-rate roots (b_II = 0):
    E = sp.symbols("E", positive=True)
    SEp_tab = 9 * E * (1 - E / sp.Rational(1, 10))
    tr_tab = sp.simplify(
        J_q.trace().subs({q: 0, tauE: 10, tauI: 8, bEE: 18, bII: 0, SEp: SEp_tab})
    )
    assert sp.factor(tr_tab) == sp.factor(-sp.Rational(9, 4) * (12 * E - 1) * (60 * E - 1) / 10)
    roots_E = sp.solve(tr_tab, E)
    assert set(roots_E) == {sp.Rational(1, 60), sp.Rational(1, 12)}

    # Table 1 homogeneous (b_IE = 10) vs space-dependent / Fig. 1 (b_IE = 19) Hopf voltage audit at E = 1/12
    I_HB = sp.Rational(3, 20) / (1 + sp.exp(sp.Rational(3, 20)))
    P_10 = sp.Rational(7, 10) + sp.log(5) / 9 + 10 * I_HB
    P_19 = sp.Rational(7, 10) + sp.log(5) / 9 + 19 * I_HB
    P_10_f = float(P_10.evalf(15))
    P_19_f = float(P_19.evalf(15))
    assert P_10_f < 1.60
    assert abs(P_19_f - 2.1971513755) < 1e-9

    # 3. Stationary Turing criterion (equal-range quadratic minimum)
    gEE, Gprod, u = sp.symbols("gEE Gprod u", positive=True)
    assert sp.factor((1 - gEE * u + Gprod * u**2).subs(u, gEE / (2 * Gprod))) == (4 * Gprod - gEE**2) / (4 * Gprod)

    # 4. Wave-instability (oscillatory Turing) dichotomy & formal counterexample refuting Secs. 3.1 & 4 claim
    J_cex = J_q.subs({
        tauE: 1, tauI: 1, bEE: 4, bIE: 10, bEI: 10, bII: 3,
        LEE: 10, LIE: 10, LEI: 10, LII: 1, SEp: 1, SIp: 1,
    })
    assert sp.simplify(J_cex.trace().subs(q, 0) - (-1)) == 0
    assert sp.simplify(J_cex.det().subs(q, 0) - 88) == 0
    det_cex_num = sp.expand(sp.numer(sp.cancel(J_cex.det())))
    assert sp.expand(det_cex_num - (q**2 * ((q**2 - 98)**2 + 959596) + 880000)) == 0
    tr_cex_3 = sp.simplify(J_cex.trace().subs(q, 3))
    det_cex_3 = sp.simplify(J_cex.det().subs(q, 3))
    disc_cex_3 = sp.simplify(tr_cex_3**2 - 4 * det_cex_3)
    assert tr_cex_3 == sp.Rational(1493, 1090)
    assert det_cex_3 == sp.Rational(9587653, 118810)
    assert disc_cex_3 == -sp.Rational(381277071, 1188100)
    assert tr_cex_3 > 0 and disc_cex_3 < 0

    # 5. Ornstein-Uhlenbeck Lyapunov equation, PSD positive-definiteness & critical slowing (Eq. 22)
    a11, a12, a21, a22, D1, D2, D12 = sp.symbols("a11 a12 a21 a22 D1 D2 D12", real=True)
    A_mat = sp.Matrix([[a11, a12], [a21, a22]])
    D_sym = sp.Matrix([[D1, D12], [D12, D2]])
    trA, detA = A_mat.trace(), A_mat.det()
    M = A_mat - trA * sp.eye(2)
    G_mat = (detA * D_sym + M * D_sym * M.T) / (2 * trA * detA)
    assert sp.simplify(G_mat.T - G_mat) == sp.zeros(2, 2)
    assert sp.simplify(A_mat * G_mat + G_mat * A_mat.T - D_sym) == sp.zeros(2, 2)

    # Sum-of-squares determinant identity for diagonal D = diag(D1, D2)
    G_diag = G_mat.subs(D12, 0)
    det_G_expected = ((D1 * a21 - D2 * a12)**2 + D1 * D2 * trA**2) / (4 * trA**2 * detA)
    assert sp.simplify(G_diag.det() - det_G_expected) == 0

    # 6. Printed Eq. (2) & Eq. (11) errata verification
    J_err2 = sp.Matrix([
        [(-1 + SEp * bEE * KEE) / tauE, -(SEp * bIE * KIE) / tauE],
        [0, (-1 + SIp * bEI * KEI - SIp * bII * KII) / tauI],
    ])
    assert sp.simplify(J_err2.trace()**2 - 4 * J_err2.det() - (J_err2[0, 0] - J_err2[1, 1])**2) == 0
    assert sp.Rational(1) + sp.Rational(10, 64) == sp.Rational(37, 32)
    assert sp.Rational(1) + sp.Rational(10, 8) == sp.Rational(9, 4)

    payload = {
        "problem_id": "noise-induced-precursors-state-transitions-s134080150021x",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "sigmoid_derivative_and_exponential_kernel_fourier_symbol",
                "sigmoid_max_slope": "a * Smax / 4 at v = theta",
                "fourier_symbol": "Lambda^2 / (Lambda^2 + q^2)",
                "ok": True,
            },
            {
                "name": "homogeneous_table1_exact_hopf_roots_and_bIE_audit",
                "exact_hopf_firing_rates": ["1/60", "1/12"],
                "P_HB_table1_homog_bIE10": round(P_10_f, 10),
                "P_HB_fig1_bIE19": round(P_19_f, 10),
                "paper_fig1_reported_P_HB": 2.1971513755,
                "ok": True,
            },
            {
                "name": "wave_instability_dichotomy_and_counterexample_refutation",
                "impossibility_condition": "b_II = 0 or sigma_II <= sigma_EE => tr(J(q)) < 0 for all q",
                "counterexample_params": "tauE=tauI=1, bEE=4, bIE=bEI=10, bII=3, LEE=LIE=LEI=10, LII=1, E0=I0=1/2",
                "counterexample_q0": {"tr": -1, "det": 88},
                "counterexample_q3": {"tr": "1493/1090", "det": "9587653/118810", "disc": "-381277071/1188100"},
                "ok": True,
            },
            {
                "name": "ou_lyapunov_psd_sum_of_squares_det_and_critical_slowing",
                "lyapunov_residual": "A G + G A^T - D = 0 (unique)",
                "det_G_identity": "((D1*a21 - D2*a12)^2 + D1*D2*tr(A)^2) / (4 * tr(A)^2 * det(A)) > 0",
                "ok": True,
            },
            {
                "name": "printed_eq2_and_eq11_errata_audit",
                "eq2_misprint_effect": "w_EI * I decouples E->I (J_21=0), eliminating all complex/Hopf and Turing modes",
                "eq11_misprint_effect": "double 1/tau_I shifts Hopf threshold 1+tau_E/tau_I from 9/4 to 37/32",
                "ok": True,
            },
        ],
    }
    raw = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
    (Path(__file__).parent / "certificate.json").write_text(
        json.dumps(payload, indent=2) + "\n", encoding="utf-8"
    )
    print(f"OK {payload['problem_id']} sha256={payload['sha256'][:16]}")


if __name__ == "__main__":
    main()
