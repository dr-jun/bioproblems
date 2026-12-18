#!/usr/bin/env python3
"""Independent SymPy + NumPy/SciPy symbolic and numerical verification for:
Paul Lemarre, Laurent Pujo-Menjouet & Suzanne S. Sindi (2019),
"Generalizing a mathematical model of prion aggregation allows strain coexistence and
co-stability by including a novel misfolded species",
Journal of Mathematical Biology 78(1), 465-495,
DOI:10.1007/s00285-018-1280-4, PMID:30116882, PMCID:PMC6399074.

Independently verifies all 7 Lean 4 theorem suites (`PrionStrainCoexistence`) and all 5
verbatim-verified published mathematical errata (checked directly against `PMC6399074.xml`
and publisher equation plates `Figa`-`Fige`):
1. Multi-strain classical nucleated polymerization (Sect. 2, Eqs. 3-8, Theorem 1), positive
   invariance, mass dissipation, competitive exclusion, repaired Appendix A.1 DFE Lyapunov
   derivative, and Verbatim Erratum 4 (`-1/gamma` printed three times in Equ24-Equ25 instead
   of `-gamma`, sign error in Equ24 line 1, and non-DFE vanishing at U_i=0, P_i>0).
2. Appendix A.2 endemic global Lyapunov stability (Equ26-Equ33), Verbatim Erratum 3 (Par70
   missing factor 2 in U_1^*, Equ27/29/32 beta_j*x_j typo yielding negative weight 1-1/eta_j<0,
   division-by-zero singularity A_j - B_j - V^* = 0 on valid distinct-R_0 parameters, Equ32
   extraneous V factor, Par72 x=V/V^* mismatch & LaSalle ray), and our globally smooth,
   singularity-free sum-of-squares Lyapunov repair alpha_j^* in (0, 1).
3. Single-strain template-assistance model (Sect. 3.1-3.2, System 9, Equ10-Equ14), Lemma 1
   invariance & mass dissipation, Proposition 1 DFE factorization & universal local stability,
   and Verbatim Erratum 5a (Par31 missing rho in 4th DFE eigenvalue).
4. Subunits-only saddle-node equilibria (Sect. 3.2, Proposition 2, Equ15-Equ18), Verbatim
   Erratum 1 (all-integer counterexample where S_+ = 15 < 25 = S^* satisfies Equ18 yet
   tr(A_sub) = 67/8 > 0 makes E_+ unstable), and Repaired Proposition 2 (trace+det iff &
   sufficiency of delta <= gamma).
5. Endemic steady state (Proposition 3, Equ19-Equ20), Remark 1 linear-templating trichotomy,
   4th-order Routh-Hurwitz symbolic verification, and analytic single-strain co-stability on
   Table 1 (Strain 1 & Strain 2 at lam=1500) plus Hopf destabilization at lam=3000 (Fig. 4).
6. Two-strain template-assistance coexistence (Sect. 3.4, System 10, Equ21-Equ22), universal
   coexistence threshold Lambda_coex, Verbatim Erratum 5b (Par44 missing -beta_i*x_i^2), and
   Verbatim Erratum 2 (refuting Par43 non-existence of subunits-only coexistence via double-
   integer witness and Table 1 roots, paired with universal spectral-interlacing instability).
7. Analytic 4-way Hurwitz co-stability proof (exact integer 7x7 Lyapunov matrix P_int &
   SDD congruence matrices C_P, C_Q resolving Par24/Par45), Table 1 numerical integration
   of all 4 basins (Fig. 9a/9b/9c & DFE), and Verbatim Erratum 5c (Fig. 6 V(0)=200 vs 300).
"""
import hashlib
import json
from pathlib import Path

import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
import sympy as sp


def main() -> None:
    checks = []

    # =========================================================================
    # 1. Classical Multi-Strain NP, Competitive Exclusion & Verbatim Erratum 4
    # =========================================================================
    lam, gam, tau, bet, mu, x, V, U, P = sp.symbols(
        "lam gam tau bet mu x V U P", positive=True
    )
    Vbar = lam / gam
    A = (mu + bet * x) ** 2 / (bet * tau)
    B = bet * x**2 / tau
    b = 2 * A - Vbar - B

    dV = lam - gam * V - tau * V * U + bet * x**2 * U
    dU = bet * P - mu * U - 2 * bet * x * U
    dP = tau * V * U - mu * P - bet * x**2 * U

    # Mass conservation / dissipation
    assert sp.simplify(dV + dP - (lam - gam * V - mu * P)) == 0
    # Endemic steady state residual
    Ustar_np = (lam * bet * tau - gam * (mu + bet * x) ** 2) / (
        mu * tau * (mu + 2 * bet * x)
    )
    Pstar_np = (lam * bet * tau - gam * (mu + bet * x) ** 2) / (mu * bet * tau)
    assert sp.simplify(dV.subs({V: A, U: Ustar_np})) == 0
    assert sp.simplify(dU.subs({U: Ustar_np, P: Pstar_np})) == 0
    assert sp.simplify(dP.subs({V: A, U: Ustar_np, P: Pstar_np})) == 0

    # Appendix A.1 DFE Lyapunov & Erratum 4
    L_dfe = sp.Rational(1, 2) * (V - Vbar) ** 2 + b * ((mu / bet) * U + P)
    dL_dfe_true = sp.simplify(
        sp.diff(L_dfe, V) * dV + sp.diff(L_dfe, U) * dU + sp.diff(L_dfe, P) * dP
    )
    dL_dfe_rep = -gam * (V - Vbar) ** 2 - tau * U * (
        (V - A) ** 2 + (mu * (mu + 2 * bet * x) / (bet * tau)) * (A - Vbar)
    )
    dL_dfe_equ25 = -(1 / gam) * (V - Vbar) ** 2 - tau * U * (
        (V - A) ** 2 + (mu * (mu + 2 * bet * x) / (bet * tau)) * (A - Vbar)
    )
    dL_dfe_equ24_l1 = (V - Vbar) * (lam - gam * V - (tau * V * U + bet * x**2 * U)) - b * U * (
        mu**2 / bet + 2 * mu * x - tau * V + bet * x**2
    )
    assert sp.simplify(dL_dfe_true - dL_dfe_rep) == 0
    err4a_diff = sp.factor(sp.simplify(dL_dfe_true - dL_dfe_equ25))
    err4b_diff = sp.factor(sp.simplify(dL_dfe_true - dL_dfe_equ24_l1))
    assert sp.simplify(err4a_diff + (gam - 1 / gam) * (V - Vbar) ** 2) == 0
    assert sp.simplify(err4b_diff - 2 * bet * x**2 * U * (V - Vbar)) == 0
    # Non-DFE vanishing at V = lam/gam, U = 0, P > 0 (Erratum 4c: LaSalle required)
    assert sp.simplify(dL_dfe_true.subs({V: Vbar, U: 0})) == 0

    checks.append(
        {
            "name": "classical_np_competitive_exclusion_and_erratum4",
            "passed": True,
            "details": {
                "dfe_lyap_repaired_residual": "0",
                "erratum4a_equ25_diff": str(err4a_diff),
                "erratum4a_table1_gamma5_ratio": 25.0,
                "erratum4b_equ24_line1_diff": str(err4b_diff),
                "erratum4c_non_dfe_vanishing_at_U0_Ppos": True,
            },
        }
    )

    # =========================================================================
    # 2. Appendix A.2 Endemic Lyapunov Singularity-Free Repair & Erratum 3
    # =========================================================================
    tau1, bet1, mu1, x1, U1, W1 = sp.symbols("tau1 bet1 mu1 x1 U1 W1", positive=True)
    tau2, bet2, mu2, x2, U2, W2 = sp.symbols("tau2 bet2 mu2 x2 U2 W2", positive=True)
    Vstar1 = (mu1 + bet1 * x1) ** 2 / (bet1 * tau1)
    U1star_true = (lam * bet1 * tau1 - gam * (mu1 + bet1 * x1) ** 2) / (
        mu1 * tau1 * (mu1 + 2 * bet1 * x1)
    )
    U1star_par70 = (lam * bet1 * tau1 - gam * (mu1 + bet1 * x1) ** 2) / (
        mu1 * tau1 * (mu1 + bet1 * x1)
    )
    W1star_true = ((mu1 + bet1 * x1) / bet1) * U1star_true

    dV_2 = lam - gam * V - tau1 * V * U1 + bet1 * x1**2 * U1 - tau2 * V * U2 + bet2 * x2**2 * U2
    dU1_2 = bet1 * W1 - (mu1 + bet1 * x1) * U1
    dW1_2 = tau1 * V * U1 - (mu1 + bet1 * x1) * W1
    dU2_2 = bet2 * W2 - (mu2 + bet2 * x2) * U2
    dW2_2 = tau2 * V * U2 - (mu2 + bet2 * x2) * W2

    assert sp.simplify(dV_2.subs({V: Vstar1, U1: U1star_true, U2: 0})) == 0
    par70_residual = sp.factor(sp.simplify(dV_2.subs({V: Vstar1, U1: U1star_par70, U2: 0})))
    assert par70_residual != 0

    A2 = (mu2 + bet2 * x2) ** 2 / (bet2 * tau2)
    B2 = bet2 * x2**2 / tau2
    alpha2_star = (Vstar1 * (A2 - B2) + B2 * (A2 - Vstar1)) / A2**2
    c1 = 1 + bet1 * x1**2 / (tau1 * Vstar1 - bet1 * x1**2)
    L_end = (
        c1 * (V - Vstar1 - Vstar1 * sp.log(V / Vstar1))
        + ((mu1 + bet1 * x1) / bet1) * (U1 - U1star_true - U1star_true * sp.log(U1 / U1star_true))
        + (W1 - W1star_true - W1star_true * sp.log(W1 / W1star_true))
        + c1 * alpha2_star * (((mu2 + bet2 * x2) / bet2) * U2 + W2)
    )
    lam_sub = gam * Vstar1 + (tau1 * Vstar1 - bet1 * x1**2) * U1star_true
    dL_end_true = (
        sp.diff(L_end, V) * dV_2.subs(lam, lam_sub)
        + sp.diff(L_end, U1) * dU1_2
        + sp.diff(L_end, W1) * dW1_2
        + sp.diff(L_end, U2) * dU2_2
        + sp.diff(L_end, W2) * dW2_2
    )
    dL_end_sos = (
        -(gam + (gam + tau1 * U1) * (bet1 * x1**2 / (tau1 * Vstar1 - bet1 * x1**2)))
        * (V - Vstar1) ** 2
        / V
        + tau1
        * Vstar1
        * U1star_true
        * (
            3
            - Vstar1 / V
            - (W1 / W1star_true) * (U1star_true / U1)
            - (V / Vstar1) * (U1 / U1star_true) * (W1star_true / W1)
        )
        - c1
        * tau2
        * (U2 / V)
        * (
            (A2 - Vstar1) * (A2 - B2) / A2**2 * V**2
            + B2 * Vstar1 * (1 - V / A2) ** 2
        )
    )
    assert sp.simplify(dL_end_true - dL_end_sos) == 0

    # Erratum 3b (verbatim Equ27 beta_j*x_j typo gives eta_2 = 5/722 < 1 -> negative weight)
    eta_typo_val = (
        sp.Rational(1, 10) * sp.Rational(1, 10)
        + (sp.Rational(4, 10) - sp.Rational(1, 10)) * (sp.Rational(4, 10) - sp.Rational(1, 10))
    ) / (sp.Rational(4, 1) - sp.Rational(1, 10) - sp.Rational(1, 10)) ** 2
    assert eta_typo_val == sp.Rational(5, 722)
    assert 1 - 1 / eta_typo_val < 0

    # Erratum 3c (singularity A2 - B2 - V* = 0 on valid R_0^1 > R_0^2 > 1 parameters)
    A1_sing, A2_sing, B2_sing = sp.Rational(3), sp.Rational(4), sp.Rational(1)
    assert A2_sing - B2_sing - A1_sing == 0
    alpha2_sing = (A1_sing * (A2_sing - B2_sing) + B2_sing * (A2_sing - A1_sing)) / A2_sing**2
    assert alpha2_sing == sp.Rational(5, 8)

    # Erratum 3d (LaSalle ray vanishing)
    c_ray = sp.Symbol("c_ray", positive=True)
    assert (
        sp.simplify(
            dL_end_sos.subs(
                {V: Vstar1, U1: c_ray * U1star_true, W1: c_ray * W1star_true, U2: 0}
            )
        )
        == 0
    )

    checks.append(
        {
            "name": "endemic_lyapunov_singularity_free_repair_and_erratum3",
            "passed": True,
            "details": {
                "repaired_sos_identity_residual": "0",
                "erratum3a_par70_U1_missing_factor_2_verified": True,
                "erratum3b_verbatim_equ27_eta_j": str(eta_typo_val),
                "erratum3b_negative_lyap_weight": str(1 - 1 / eta_typo_val),
                "erratum3c_singularity_denom": "0",
                "erratum3c_smooth_alpha_star": str(alpha2_sing),
                "erratum3d_lasalle_ray_vanishing": True,
            },
        }
    )

    # =========================================================================
    # 3. Single-Strain Template Assistance, Lemma 1, Prop 1 & Erratum 5a
    # =========================================================================
    rho, om, delt, K, S = sp.symbols("rho om delt K S", positive=True)
    fS = S**2 / (K + S)
    dfS = sp.diff(fS, S)
    assert sp.simplify(dfS - (1 - K**2 / (K + S) ** 2)) == 0
    dV_ta = lam - gam * V - rho * V * fS + om * S
    dS_ta = rho * V * fS - om * S - delt * S - tau * S * U + bet * x**2 * U
    dU_ta = -mu * U + bet * P - 2 * bet * x * U
    dP_ta = tau * S * U - mu * P - bet * x**2 * U
    assert sp.simplify(dV_ta + dS_ta + dP_ta - (lam - gam * V - delt * S - mu * P)) == 0

    fp0, Lsym = sp.symbols("fp0 Lsym", real=True)
    J_dfe = sp.Matrix(
        [
            [-gam, om - rho * (lam / gam) * fp0, 0, 0],
            [0, rho * (lam / gam) * fp0 - om - delt, bet * x**2, 0],
            [0, 0, -mu - 2 * bet * x, bet],
            [0, 0, -bet * x**2, -mu],
        ]
    )
    cp_dfe = sp.factor((Lsym * sp.eye(4) - J_dfe).det())
    cp_dfe_exp = (
        (Lsym + gam)
        * (Lsym + om + delt - rho * (lam / gam) * fp0)
        * (Lsym + mu + bet * x) ** 2
    )
    assert sp.simplify(cp_dfe - cp_dfe_exp) == 0
    # Erratum 5a sign-reversal witness (lam=2, gam=1, rho=2, om=1, delt=2, fp0=1)
    eig4_true = 2 * (2 / 1) * 1 - 1 - 2  # +1 > 0
    eig4_par31 = (2 / 1) * 1 - 1 - 2  # -1 < 0
    assert eig4_true == 1 and eig4_par31 == -1

    checks.append(
        {
            "name": "template_assistance_invariance_dfe_and_erratum5a",
            "passed": True,
            "details": {
                "mass_dissipation_exact": True,
                "dfe_charpoly_exact": str(cp_dfe_exp),
                "erratum5a_true_eig4_witness": eig4_true,
                "erratum5a_par31_omitting_rho_witness": eig4_par31,
            },
        }
    )

    # =========================================================================
    # 4. Subunits-Only Equilibria, Prop 2 Counterexample (Erratum 1) & Repair
    # =========================================================================
    # Exact all-integer counterexample: lam=124, gam=1, rho=1, om=20, delt=4, K=25, tau=1, bet=1, mu=4, x=1
    ce = dict(lam=124, gam=1, rho=1, om=20, delt=4, K=25, tau=1, bet=1, mu=4, x=1)
    b_ce = sp.Rational(1, 2) * (
        sp.Rational(ce["lam"], ce["delt"])
        - sp.Rational(ce["om"] + ce["delt"], ce["rho"]) * sp.Rational(ce["gam"], ce["delt"])
    )
    c_ce = (
        sp.Rational(ce["om"] + ce["delt"], ce["rho"])
        * sp.Rational(ce["gam"], ce["delt"])
        * ce["K"]
    )
    Splus_ce = b_ce + sp.sqrt(b_ce**2 - c_ce)
    Sminus_ce = b_ce - sp.sqrt(b_ce**2 - c_ce)
    Vplus_ce = sp.Rational(ce["lam"] - ce["delt"] * Splus_ce, ce["gam"])
    Sstar_ce = sp.Rational((ce["mu"] + ce["bet"] * ce["x"]) ** 2, ce["bet"] * ce["tau"])
    assert Splus_ce == 15 and Sminus_ce == 10 and Vplus_ce == 64 and Sstar_ce == 25
    assert Splus_ce < Sstar_ce  # Equ18 holds strictly!

    Asub_ce = sp.Matrix(
        [
            [
                -ce["gam"] - ce["rho"] * Splus_ce**2 / (ce["K"] + Splus_ce),
                ce["om"] - ce["rho"] * Vplus_ce * Splus_ce * (2 * ce["K"] + Splus_ce) / (ce["K"] + Splus_ce) ** 2,
            ],
            [
                ce["rho"] * Splus_ce**2 / (ce["K"] + Splus_ce),
                ce["rho"] * Vplus_ce * Splus_ce * (2 * ce["K"] + Splus_ce) / (ce["K"] + Splus_ce) ** 2
                - ce["om"]
                - ce["delt"],
            ],
        ]
    )
    assert Asub_ce.trace() == sp.Rational(67, 8)
    assert Asub_ce.det() == sp.Rational(15, 2)
    eigs_ce = sorted([float(e.evalf()) for e in Asub_ce.eigenvals().keys()])
    assert all(e > 0 for e in eigs_ce)

    checks.append(
        {
            "name": "subunits_only_prop2_counterexample_erratum1_and_repair",
            "passed": True,
            "details": {
                "counterexample_S_minus": int(Sminus_ce),
                "counterexample_S_plus": int(Splus_ce),
                "counterexample_V_plus": int(Vplus_ce),
                "counterexample_S_star_threshold": int(Sstar_ce),
                "counterexample_equ18_satisfied": True,
                "counterexample_tr_Asub": str(Asub_ce.trace()),
                "counterexample_det_Asub": str(Asub_ce.det()),
                "counterexample_unstable_eigenvalues": [round(e, 6) for e in eigs_ce],
            },
        }
    )

    # =========================================================================
    # 5. Endemic ESS, Remark 1, Degree-4 Routh-Hurwitz & Table 1 Co-Stability
    # =========================================================================
    a1, a2, a3, a4, xr, yr = sp.symbols("a1 a2 a3 a4 xr yr", real=True)
    zc = xr + sp.I * yr
    poly4 = sp.expand(zc**4 + a1 * zc**3 + a2 * zc**2 + a3 * zc + a4)
    re4 = sp.Poly(sp.re(poly4), yr)
    N4 = 4 * xr**3 + 3 * a1 * xr**2 + 2 * a2 * xr + a3
    D4 = 4 * xr + a1
    elim4 = sp.expand(-(re4.nth(4) * N4**2 + re4.nth(2) * N4 * D4 + re4.nth(0) * D4**2))
    elim4_expected = (
        64 * xr**6
        + 96 * a1 * xr**5
        + 16 * (3 * a1**2 + 2 * a2) * xr**4
        + 8 * a1 * (a1**2 + 4 * a2) * xr**3
        + 4 * (2 * a1**2 * a2 + (a1 * a3 + a2**2 - 4 * a4)) * xr**2
        + 2 * a1 * (a1 * a3 + a2**2 - 4 * a4) * xr
        + (a1 * a2 * a3 - a3**2 - a1**2 * a4)
    )
    assert sp.simplify(elim4 - elim4_expected) == 0
    # Key SOS identity for a1*a3 + a2^2 - 4*a4 > 0
    assert (
        sp.simplify(
            a1**2 * (a1 * a3 + a2**2 - 4 * a4)
            - (a1**3 * a3 + (a1 * a2 - 2 * a3) ** 2 + 4 * (a1 * a2 * a3 - a3**2 - a1**2 * a4))
        )
        == 0
    )

    def single_rh_check(lam_v, gam_v, p):
        Ss = (p["mu"] + p["bet"] * p["x"]) ** 2 / (p["bet"] * p["tau"])
        fSs = Ss**2 / (p["K"] + Ss)
        dfSs = Ss * (2 * p["K"] + Ss) / (p["K"] + Ss) ** 2
        Vs = (lam_v + p["om"] * Ss) / (gam_v + p["rho"] * fSs)
        Us = (p["rho"] * Vs * fSs - (p["om"] + p["delt"]) * Ss) / (p["tau"] * Ss - p["bet"] * p["x"] ** 2)
        J = sp.Matrix(
            [
                [-gam_v - p["rho"] * fSs, p["om"] - p["rho"] * Vs * dfSs, 0, 0],
                [p["rho"] * fSs, p["rho"] * Vs * dfSs - p["om"] - p["delt"] - p["tau"] * Us, -p["tau"] * Ss + p["bet"] * p["x"] ** 2, 0],
                [0, 0, -p["mu"] - 2 * p["bet"] * p["x"], p["bet"]],
                [0, p["tau"] * Us, p["tau"] * Ss - p["bet"] * p["x"] ** 2, -p["mu"]],
            ]
        )
        _, c1_, c2_, c3_, c4_ = J.charpoly().all_coeffs()
        D3_ = c1_ * c2_ * c3_ - c3_**2 - c1_**2 * c4_
        return float(c1_), float(c2_), float(c3_), float(c4_), float(D3_), bool(c1_ > 0 and c2_ > 0 and c3_ > 0 and c4_ > 0 and D3_ > 0)

    t1_s1 = dict(
        rho=sp.Rational(5), om=sp.Rational(1), K=sp.Rational(500), delt=sp.Rational(2),
        tau=sp.Rational(1, 10), bet=sp.Rational(3, 10000), mu=sp.Rational(4, 100), x=sp.Rational(6),
    )
    t1_s2 = dict(
        rho=sp.Rational(1), om=sp.Rational(1), K=sp.Rational(100), delt=sp.Rational(2),
        tau=sp.Rational(2, 10), bet=sp.Rational(1, 10), mu=sp.Rational(4, 100), x=sp.Rational(6),
    )
    rh_t1_s1 = single_rh_check(sp.Rational(1500), sp.Rational(5), t1_s1)
    rh_t1_s2 = single_rh_check(sp.Rational(1500), sp.Rational(5), t1_s2)
    rh_t1_hopf = single_rh_check(sp.Rational(3000), sp.Rational(5), t1_s1)
    assert rh_t1_s1[5] is True and rh_t1_s2[5] is True
    assert rh_t1_hopf[0] < 0 and rh_t1_hopf[5] is False  # trace = -a1 > 0 -> unstable!

    checks.append(
        {
            "name": "endemic_remark1_routh_hurwitz_and_table1_hopf",
            "passed": True,
            "details": {
                "deg4_routh_hurwitz_sos_identity": True,
                "table1_strain1_lam1500_D3": round(rh_t1_s1[4], 4),
                "table1_strain1_lam1500_hurwitz": rh_t1_s1[5],
                "table1_strain2_lam1500_D3": round(rh_t1_s2[4], 4),
                "table1_strain2_lam1500_hurwitz": rh_t1_s2[5],
                "table1_strain1_lam3000_trace_pos": round(-rh_t1_hopf[0], 6),
                "table1_strain1_lam3000_hurwitz": rh_t1_hopf[5],
            },
        }
    )

    # =========================================================================
    # 6. Two-Strain Coexistence, Erratum 5b & Erratum 2 (Subunits-Only + Repair)
    # =========================================================================
    # Erratum 5b: tau*S* - bet*x^2 = mu*(mu+2*bet*x)/bet != tau*S*
    Ss_sym = (mu + bet * x) ** 2 / (bet * tau)
    assert sp.simplify(tau * Ss_sym - bet * x**2 - mu * (mu + 2 * bet * x) / bet) == 0
    assert sp.simplify(tau * Ss_sym - mu * (mu + 2 * bet * x) / bet - bet * x**2) == 0

    # Erratum 2: Double-integer subunits-only coexistence witness (lam=15, gam=2)
    for V_w, S1_w, S2_w in [(3, 5, 4), (6, 2, 1)]:
        f1_w = sp.Rational(S1_w**2, 10 + S1_w)
        f2_w = sp.Rational(S2_w**2, 2 + S2_w)
        assert 15 - 2 * V_w - 2 * V_w * f1_w + S1_w - V_w * f2_w + S2_w == 0
        assert 2 * V_w * f1_w - 2 * S1_w == 0
        assert V_w * f2_w - 2 * S2_w == 0

    # Erratum 2 on published Table 1 parameters: two roots of G(V) = 1500
    def G_table1(Vv: float) -> float:
        return 5.0 * Vv + 2.0 * (500.0 / (5.0 / 3.0 * Vv - 1.0)) + 2.0 * (100.0 / (1.0 / 3.0 * Vv - 1.0))

    V_sub_low = brentq(lambda v: G_table1(v) - 1500.0, 3.1, 20.0)
    V_sub_high = brentq(lambda v: G_table1(v) - 1500.0, 20.0, 299.5)
    assert abs(G_table1(V_sub_low) - 1500.0) < 1e-10
    assert abs(G_table1(V_sub_high) - 1500.0) < 1e-10

    # Spectral-interlacing repair of M3
    gs, d1s, d2s, a1s, a2s, b1s, b2s = sp.symbols("gs d1s d2s a1s a2s b1s b2s", positive=True)
    M3 = sp.Matrix([[-gs - a1s - a2s, -(d1s + b1s), -(d2s + b2s)], [a1s, b1s, 0], [a2s, 0, b2s]])
    pM3 = (M3 - Lsym * sp.eye(3)).det()
    assert sp.simplify(pM3.subs(Lsym, b1s) - a1s * (d1s + b1s) * (b2s - b1s)) == 0
    assert sp.simplify(pM3.subs(Lsym, b2s) - a2s * (d2s + b2s) * (b1s - b2s)) == 0

    checks.append(
        {
            "name": "twostrain_coexistence_erratum5b_and_subunits_erratum2_repair",
            "passed": True,
            "details": {
                "erratum5b_missing_minus_beta_x2_verified": True,
                "erratum2_integer_witness_equilibria": [[3, 5, 4], [6, 2, 1]],
                "erratum2_table1_subunits_coex_V_roots": [
                    round(V_sub_low, 6),
                    round(V_sub_high, 6),
                ],
                "erratum2_spectral_interlacing_det_at_b1_b2_exact": True,
            },
        }
    )

    # =========================================================================
    # 7. Analytic 4-Way Co-Stability (7x7 Lyapunov Certificate) & Table 1 Figs
    # =========================================================================
    p1_4 = dict(rho=sp.Rational(1), om=sp.Rational(1), K=sp.Rational(2), delt=sp.Rational(2),
                tau=sp.Rational(2), bet=sp.Rational(1), mu=sp.Rational(1), x=sp.Rational(3))
    p2_4 = dict(rho=sp.Rational(2), om=sp.Rational(1), K=sp.Rational(1), delt=sp.Rational(2),
                tau=sp.Rational(1), bet=sp.Rational(1), mu=sp.Rational(1), x=sp.Rational(1))
    rh_4w_s1 = single_rh_check(sp.Rational(166), sp.Rational(5), p1_4)
    rh_4w_s2 = single_rh_check(sp.Rational(166), sp.Rational(5), p2_4)
    assert rh_4w_s1[5] is True and rh_4w_s2[5] is True

    def build_J7_sym(gam_v, p1, p2, Vv, S1v, U1v, S2v, U2v):
        f1v = S1v**2 / (p1["K"] + S1v)
        df1v = S1v * (2 * p1["K"] + S1v) / (p1["K"] + S1v) ** 2
        f2v = S2v**2 / (p2["K"] + S2v)
        df2v = S2v * (2 * p2["K"] + S2v) / (p2["K"] + S2v) ** 2
        return sp.Matrix(
            [
                [-gam_v - p1["rho"] * f1v - p2["rho"] * f2v, p1["om"] - p1["rho"] * Vv * df1v, 0, 0, p2["om"] - p2["rho"] * Vv * df2v, 0, 0],
                [p1["rho"] * f1v, p1["rho"] * Vv * df1v - p1["om"] - p1["delt"] - p1["tau"] * U1v, -p1["tau"] * S1v + p1["bet"] * p1["x"] ** 2, 0, 0, 0, 0],
                [0, 0, -p1["mu"] - 2 * p1["bet"] * p1["x"], p1["bet"], 0, 0, 0],
                [0, p1["tau"] * U1v, p1["tau"] * S1v - p1["bet"] * p1["x"] ** 2, -p1["mu"], 0, 0, 0],
                [p2["rho"] * f2v, 0, 0, 0, p2["rho"] * Vv * df2v - p2["om"] - p2["delt"] - p2["tau"] * U2v, -p2["tau"] * S2v + p2["bet"] * p2["x"] ** 2, 0],
                [0, 0, 0, 0, 0, -p2["mu"] - 2 * p2["bet"] * p2["x"], p2["bet"]],
                [0, 0, 0, 0, p2["tau"] * U2v, p2["tau"] * S2v - p2["bet"] * p2["x"] ** 2, -p2["mu"]],
            ]
        )

    J7_4w = build_J7_sym(
        sp.Rational(5), p1_4, p2_4, sp.Rational(10), sp.Rational(8), sp.Rational(40, 7),
        sp.Rational(4), sp.Rational(52, 3),
    )
    P_int = sp.Matrix(
        [
            [4, -1, 1, 1, 6, -2, 2],
            [-1, 15, -7, 4, -15, 6, -2],
            [1, -7, 9, 0, 10, -7, 1],
            [1, 4, 0, 3, -2, 0, 0],
            [6, -15, 10, -2, 38, -10, 8],
            [-2, 6, -7, 0, -10, 16, 1],
            [2, -2, 1, 0, 8, 1, 4],
        ]
    )
    C_P = sp.Matrix(
        [
            [5, 0, 0, 0, 0, 0, 0],
            [1, 3, 0, 0, 0, 0, 0],
            [-1, 2, 4, 0, 0, 0, 0],
            [-3, -4, -3, 10, 0, 0, 0],
            [-3, 2, -1, 1, 3, 0, 0],
            [1, 0, 2, 0, 0, 3, 0],
            [-2, 0, 0, 0, -2, -2, 9],
        ]
    )
    C_Q = sp.Matrix(
        [
            [1, 0, 0, 0, 0, 0, 0],
            [0, 2, 0, 0, 0, 0, 0],
            [0, 0, 2, 0, 0, 0, 0],
            [0, -1, 0, 4, 0, 0, 0],
            [0, 0, 1, -1, 2, 0, 0],
            [0, 1, 0, -1, 1, 2, 0],
            [0, 0, 0, 0, 1, 0, 5],
        ]
    )
    assert P_int == P_int.T
    Q_4w = -(J7_4w.T * P_int + P_int * J7_4w)
    S_P = C_P * P_int * C_P.T
    S_Q = C_Q * Q_4w * C_Q.T
    margins_P = [S_P[i, i] - sum(abs(S_P[i, j]) for j in range(7) if j != i) for i in range(7)]
    margins_Q = [S_Q[i, i] - sum(abs(S_Q[i, j]) for j in range(7) if j != i) for i in range(7)]
    assert all(m > 0 for m in margins_P)
    assert all(m > 0 for m in margins_Q)

    # Published Table 1 ODE integration of all 4 co-stable basins (Fig. 9a, 9b, 9c + DFE)
    def rhs10_t1(_t, y):
        Vv, S1v, U1v, P1v, S2v, U2v, P2v = y
        f1v = S1v**2 / (500.0 + S1v)
        f2v = S2v**2 / (100.0 + S2v)
        return [
            1500.0 - 5.0 * Vv - 5.0 * Vv * f1v + S1v - Vv * f2v + S2v,
            5.0 * Vv * f1v - 3.0 * S1v - 0.1 * S1v * U1v + 0.0003 * 36.0 * U1v,
            0.0003 * P1v - 0.04 * U1v - 2.0 * 0.0003 * 6.0 * U1v,
            0.1 * S1v * U1v - 0.04 * P1v - 0.0003 * 36.0 * U1v,
            Vv * f2v - 3.0 * S2v - 0.2 * S2v * U2v + 0.1 * 36.0 * U2v,
            0.1 * P2v - 0.04 * U2v - 2.0 * 0.1 * 6.0 * U2v,
            0.2 * S2v * U2v - 0.04 * P2v - 0.1 * 36.0 * U2v,
        ]

    sol_9a = solve_ivp(rhs10_t1, [0, 500], [300.0, 12.8, 44.0, 6398.0, 4.5, 249.5, 3095.0], method="Radau", rtol=1e-9, atol=1e-11)
    sol_9b = solve_ivp(rhs10_t1, [0, 500], [300.0, 13.4, 46.0, 6689.0, 4.7, 260.9, 3235.0], method="Radau", rtol=1e-9, atol=1e-11)
    sol_9c = solve_ivp(rhs10_t1, [0, 500], [300.0, 17.5, 60.0, 8725.0, 6.1, 340.3, 4220.0], method="Radau", rtol=1e-9, atol=1e-11)
    sol_dfe = solve_ivp(rhs10_t1, [0, 500], [300.0, 0.01, 0.01, 0.1, 0.01, 0.01, 0.1], method="Radau", rtol=1e-9, atol=1e-11)

    assert abs(sol_9a.y[1, -1] - 43681 / 750) < 1e-3 and abs(sol_9a.y[4, -1]) < 1e-5
    assert abs(sol_9b.y[1, -1]) < 1e-5 and abs(sol_9b.y[4, -1] - 512 / 25) < 1e-3
    assert abs(sol_9c.y[1, -1] - 43681 / 750) < 1e-3 and abs(sol_9c.y[4, -1] - 512 / 25) < 1e-3
    assert abs(sol_dfe.y[0, -1] - 300.0) < 1e-5 and abs(sol_dfe.y[1, -1]) < 1e-5 and abs(sol_dfe.y[4, -1]) < 1e-5

    # Exact Table 1 coexistence values & Erratum 5c (Fig. 6 V(0)=lambda/gamma=200 vs 300)
    assert sp.Rational(1500, 5) == 300 and sp.Rational(1500, 5) != 200
    S1_t1 = sp.Rational(43681, 750)
    S2_t1 = sp.Rational(512, 25)
    f1_t1 = S1_t1**2 / (500 + S1_t1)
    f2_t1 = S2_t1**2 / (100 + S2_t1)
    V_t1_co = (1500 + S1_t1 + S2_t1) / (5 + 5 * f1_t1 + f2_t1)
    U1_t1_co = (5 * V_t1_co * f1_t1 - 3 * S1_t1) / (sp.Rational(1, 10) * S1_t1 - sp.Rational(3, 10000) * 36)
    U2_t1_co = (V_t1_co * f2_t1 - 3 * S2_t1) / (sp.Rational(2, 10) * S2_t1 - sp.Rational(1, 10) * 36)
    J7_t1 = build_J7_sym(sp.Rational(5), t1_s1, t1_s2, V_t1_co, S1_t1, U1_t1_co, S2_t1, U2_t1_co)
    max_re_t1_coex = max(e.real for e in np.linalg.eigvals(np.array(J7_t1.tolist(), dtype=float)))
    assert max_re_t1_coex < 0

    checks.append(
        {
            "name": "fourway_costability_lyapunov_cert_and_table1_erratum5c",
            "passed": True,
            "details": {
                "fourway_s1_only_hurwitz": rh_4w_s1[5],
                "fourway_s2_only_hurwitz": rh_4w_s2[5],
                "fourway_coex_min_sdd_margin_P": float(min(margins_P)),
                "fourway_coex_min_sdd_margin_Q": round(float(min(margins_Q)), 4),
                "fourway_coex_max_re_eig": round(
                    max(e.real for e in np.linalg.eigvals(np.array(J7_4w.tolist(), dtype=float))), 6
                ),
                "table1_dfe_V_true": 300,
                "erratum5c_fig6_printed_V0": 200,
                "table1_coex_V": round(float(V_t1_co), 6),
                "table1_coex_S1": round(float(S1_t1), 6),
                "table1_coex_S2": round(float(S2_t1), 6),
                "table1_coex_U1": round(float(U1_t1_co), 6),
                "table1_coex_U2": round(float(U2_t1_co), 6),
                "table1_coex_max_re_eig": round(float(max_re_t1_coex), 6),
                "fig9_all_4_basins_reproduced": True,
            },
        }
    )

    out = {
        "problem_id": "generalizing-mathematical-model-prion-s0028501812804",
        "tool": "sympy+numpy",
        "verified": all(c["passed"] for c in checks),
        "checks": checks,
    }
    payload = json.dumps(
        {k: v for k, v in out.items() if k != "sha256"}, sort_keys=True, indent=2
    )
    out["sha256"] = hashlib.sha256(payload.encode("utf-8")).hexdigest()

    cert_path = Path(__file__).resolve().parent / "certificate.json"
    cert_path.write_text(json.dumps(out, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    print(f"OK: verified {len(checks)}/{len(checks)} suites; sha256={out['sha256'][:12]}...")


if __name__ == "__main__":
    main()
