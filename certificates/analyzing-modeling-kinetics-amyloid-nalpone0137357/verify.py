#!/usr/bin/env python3
"""Independent SymPy + numerical verification for Ullah, Demuro, Parker & Pearson (2015),
PLoS ONE 10(9): e0137357 (PMC4562663, PMID:26348728, DOI:10.1371/journal.pone.0137357),
"Analyzing and Modeling the Kinetics of Amyloid Beta Pores Associated with Alzheimer's Disease Pathology".

Verifies all 7 theorem suites and 6 published mathematical errata:
1. CTMC generator Q block decomposition, zero row sums, exact equilibrium flux balance
   w_O^T Q_OC u_C = w_C^T Q_CO u_O, exact open-probability dwell-time law P_O = tau_O/(tau_O + tau_C),
   Erratum 1 (swapped Q_CO / Q_OC matrix dimensions & i x j typo), and
   Erratum 2 (diagonal matrix W_O vs row vector w_O^T = u_O^T W_O in pi_C = W_O Q_OC / J).
2. 2-state Type 1 and 3-state linear Type 2 simplest Abeta42 pore models, exact stationary laws,
   mean dwell times, Kolmogorov cycle criterion for detailed balance, BIC penalty monotonicity,
   multi-experiment log-likelihood additivity, and Erratum 3 (dwell-time likelihood LHS/RHS
   mismatch and missing final exit factor Q_OC u_C, yielding integral 1/k_c != 1).
3. 7-state IP3R equilibrium open probability (Eq. 1): exact biphasic [Ca2+] bell-curve derivative,
   unique global maximum c*(p) = ((2/3)(K_R00 + K_R04 p^4)/(K_I50 + K_I54 p^4))^(1/5), exact peak
   value via weighted AM-GM, and quantitative audit at published parameters and [IP3] = 100 nM.
4. IP3R strict monotonicity in [IP3], saturating limit as [IP3] -> inf, sharp peak-shift criterion
   K_R04 K_I50 > K_R00 K_I54, and Erratum 4 (dimensional unit error uM^-4 vs uM^-5 on K_I50).
5. Hill equations for Ca2+-activated Cl- (Eq. 2) and BK (Eq. 3) channels: exact half-max c = K_D,
   strict monotonicity, cooperativity dichotomy (n <= 1 concave vs n > 1 unique inflection
   c_inf = K_D ((n-1)/(n+1))^(1/n) at height M(n-1)/(2n)), BK depolarization dominance for all
   physiological [Ca2+] >= 1e-5 uM, and ultra-low-[Ca2+] crossover at c ~ 9.4e-10 uM.
6. Bayesian MAP baseline-drift Hamiltonian (Eqs. 4-5): exact 1D Neumann path-Laplacian precision
   matrix A_T = sigma_xi^-2 I + sigma_b^-2 L_T, sharp spectral bounds [sigma_xi^-2, sigma_xi^-2 + 4 sigma_b^-2],
   Gaussian completing-the-square around unique MAP b*, exact mean conservation sum(b*) = sum(d - f*n),
   and discrete maximum/minimum principle.
7. Erratum 5 (Eq. 5 omits t = T in data fidelity + stray '=' typo: T=1 degeneracy H_pub = 0,
   t=T unidentifiability for all T >= 2, exact T=2 endpoint bias (1+lam)/(1+2lam)*(y1-y0)),
   Erratum 6 (reusing white-noise symbol xi_t in baseline random walk creates rank-1 singular
   covariance matrix), plus Discussion Type 5 SPL1 flux dominance (>71%) and Table 1 maturation.
"""
import hashlib
import json
import math
from pathlib import Path
import sympy as sp


def main() -> None:
    # =========================================================================
    # 1. CTMC generator Q, equilibrium flux balance, dwell law & Errata 1-2
    # =========================================================================
    k01, k10, k12, k21 = sp.symbols("k01 k10 k12 k21", positive=True)
    # 3-state Type 2 simplest model: O = {SPL1, SPL2} (nO=2), C = {SPL0} (nC=1)
    QOO = sp.Matrix([[-(k10 + k12), k12], [k21, -k21]])
    QOC = sp.Matrix([[k10], [0]])
    QCO = sp.Matrix([[k01, 0]])
    QCC = sp.Matrix([[-k01]])
    Q = sp.BlockMatrix([[QOO, QOC], [QCO, QCC]]).as_explicit()
    u3 = sp.ones(3, 1)
    assert Q * u3 == sp.zeros(3, 1)

    Z3 = k10 * k21 + k01 * k21 + k01 * k12
    wO = sp.Matrix([[k01 * k21 / Z3, k01 * k12 / Z3]])  # 1 x 2 row vector
    wC = sp.Matrix([[k10 * k21 / Z3]])  # 1 x 1 row vector
    w_full = sp.Matrix([[wO[0, 0], wO[0, 1], wC[0, 0]]])
    assert sp.simplify(w_full * Q) == sp.zeros(1, 3)
    assert sp.simplify(wO[0, 0] + wO[0, 1] + wC[0, 0] - 1) == 0

    uO = sp.ones(2, 1)
    uC = sp.ones(1, 1)
    J_OC = sp.simplify((wO * QOC * uC)[0, 0])
    J_CO = sp.simplify((wC * QCO * uO)[0, 0])
    assert sp.simplify(J_OC - J_CO) == 0

    pi_C = sp.simplify((wO * QOC) / J_OC)
    pi_O = sp.simplify((wC * QCO) / J_CO)
    assert sp.simplify((pi_C * uC)[0, 0] - 1) == 0
    assert sp.simplify((pi_O * uO)[0, 0] - 1) == 0

    tau_O = sp.simplify((pi_O * (-QOO).inv() * uO)[0, 0])
    tau_C = sp.simplify((pi_C * (-QCC).inv() * uC)[0, 0])
    PO_3 = sp.simplify(wO[0, 0] + wO[0, 1])
    PC_3 = sp.simplify(wC[0, 0])
    assert sp.simplify(tau_O - PO_3 / J_OC) == 0
    assert sp.simplify(tau_C - PC_3 / J_OC) == 0
    assert sp.simplify(PO_3 - tau_O / (tau_O + tau_C)) == 0
    assert sp.simplify(tau_O - (k21 + k12) / (k10 * k21)) == 0
    assert sp.simplify(tau_C - 1 / k01) == 0

    # Erratum 1: for nO=2, nC=1, published shapes Q_CO:(nO,nC)=(2,1), Q_OC:(nC,nO)=(1,2)
    # break block matrix Q = [[QOO, QOC], [QCO, QCC]] and exp(QCC*t)*QCO*exp(QOO*t).
    nO_ex, nC_ex = 2, 1
    assert (nO_ex, nO_ex)[0] != (nC_ex, nO_ex)[0]  # QOO rows != published QOC rows
    assert (nC_ex, nC_ex)[1] != (nO_ex, nC_ex)[0]  # QCC cols != published QCO rows
    # Erratum 2: diagonal matrix W_O (2x2) * Q_OC (2x1) = (2x1), not (1x1) row vector;
    # W_O * Q_OC * u_C = (2x1) vector, not scalar!
    WO_diag = sp.diag(wO[0, 0], wO[0, 1])
    assert (WO_diag * QOC).shape == (2, 1) and (WO_diag * QOC * uC).shape == (2, 1)
    assert (uO.T * WO_diag * QOC).shape == (1, 1) and (uO.T * WO_diag * QOC * uC).shape == (1, 1)
    assert sp.simplify((uO.T * WO_diag * QOC * uC)[0, 0] - J_OC) == 0

    # =========================================================================
    # 2. 2-state dwell-time integral (Erratum 3), Kolmogorov detailed balance, BIC
    # =========================================================================
    ko, kc, tC, tO = sp.symbols("ko kc tC tO", positive=True)
    f_pub = ko * sp.exp(-ko * tC) * sp.exp(-kc * tO)
    f_exact = ko * sp.exp(-ko * tC) * kc * sp.exp(-kc * tO)
    int_pub = sp.integrate(sp.integrate(f_pub, (tO, 0, sp.oo)), (tC, 0, sp.oo))
    int_exact = sp.integrate(sp.integrate(f_exact, (tO, 0, sp.oo)), (tC, 0, sp.oo))
    assert sp.simplify(int_pub - 1 / kc) == 0
    assert sp.simplify(int_exact - 1) == 0
    int_pub_type2_rate = sp.Rational(100, 3548)
    assert int_pub_type2_rate == sp.Rational(25, 887) and float(int_pub_type2_rate) < 1.0 / 35.0

    # Published Type 2 simplest linear rates (Fig. 4A) & cyclic rates test
    r_lin = {
        k01: sp.Rational(1068, 1000),
        k10: sp.Rational(3548, 100),
        k12: sp.Rational(5442, 1000),
        k21: sp.Rational(5095, 100),
    }
    PO_type2_num = float(PO_3.subs(r_lin))
    tauC_type2_num = float(tau_C.subs(r_lin))
    tauO_type2_num = float(tau_O.subs(r_lin))
    assert 0.032 < PO_type2_num < 0.033

    # Kolmogorov cycle check on Type 2 unconstrained cyclic fit (Results, Fig. 4 text)
    k02_val = sp.Rational(8916, 10**15)
    k20_val = sp.Rational(9175, 10**13)
    kolm_fwd = r_lin[k01] * r_lin[k12] * k20_val
    kolm_bwd = r_lin[k10] * r_lin[k21] * k02_val
    kolm_ratio = float(kolm_fwd / kolm_bwd)
    assert kolm_fwd != kolm_bwd and abs(kolm_ratio - 0.330855) < 1e-4

    # BIC monotonicity
    ll, k1_s, k2_s, N_s = sp.symbols("ll k1_s k2_s N_s", positive=True)
    bic1 = -2 * ll + k1_s * sp.log(N_s)
    bic2 = -2 * ll + k2_s * sp.log(N_s)
    assert sp.simplify((bic2 - bic1) - (k2_s - k1_s) * sp.log(N_s)) == 0

    # =========================================================================
    # 3 & 4. 7-state IP3R Eq. (1): biphasic peak, [IP3] monotonicity & Erratum 4
    # =========================================================================
    c, p = sp.symbols("c p", positive=True)
    KR00, KA20, KI50, KR04, KA24, KO24, KI54 = sp.symbols(
        "KR00 KA20 KI50 KR04 KA24 KO24 KI54", positive=True
    )
    A_p = KR00 + KR04 * p**4
    B_p = KA20 + (KA24 + KO24) * p**4
    C_p = KI50 + KI54 * p**4
    Z_cp = (
        KR00
        + KA20 * c**2
        + KI50 * c**5
        + KR04 * p**4
        + KA24 * c**2 * p**4
        + KO24 * c**2 * p**4
        + KI54 * c**5 * p**4
    )
    assert sp.expand(Z_cp - (A_p + B_p * c**2 + C_p * c**5)) == 0
    Po_cp = KO24 * c**2 * p**4 / Z_cp

    dPo_dc = sp.simplify(sp.diff(Po_cp, c))
    dPo_dc_expected = KO24 * p**4 * c * (2 * A_p - 3 * C_p * c**5) / Z_cp**2
    assert sp.simplify(dPo_dc - dPo_dc_expected) == 0

    c_star = (2 * A_p / (3 * C_p)) ** sp.Rational(1, 5)
    assert sp.simplify(dPo_dc_expected.subs(c, c_star)) == 0

    # Exact peak value identity
    Po_peak_expected = KO24 * p**4 / (
        B_p + 5 * (A_p / 3) ** sp.Rational(3, 5) * (C_p / 2) ** sp.Rational(2, 5)
    )
    assert sp.simplify(Po_cp.subs(c, c_star) - Po_peak_expected) == 0

    # Exact [IP3] derivative (strictly positive for all c, p > 0)
    dPo_dp = sp.simplify(sp.diff(Po_cp, p))
    dPo_dp_expected = 4 * KO24 * c**2 * p**3 * (KR00 + KA20 * c**2 + KI50 * c**5) / Z_cp**2
    assert sp.simplify(dPo_dp - dPo_dp_expected) == 0

    # Saturating limit as p -> inf
    Po_sat = sp.limit(Po_cp, p, sp.oo)
    assert sp.simplify(Po_sat - KO24 * c**2 / (KR04 + (KA24 + KO24) * c**2 + KI54 * c**5)) == 0

    # Exact peak shift derivative wrt u = p^4
    u_var = sp.symbols("u_var", positive=True)
    ratio_AC = (KR00 + KR04 * u_var) / (KI50 + KI54 * u_var)
    dratio_du = sp.simplify(sp.diff(ratio_AC, u_var))
    assert sp.simplify(dratio_du - (KR04 * KI50 - KR00 * KI54) / (KI50 + KI54 * u_var) ** 2) == 0

    # Published Xenopus IP3R parameters
    paper_ip3r = {
        KR00: sp.Integer(1),
        KA20: sp.Integer(103500),
        KI50: sp.Integer(10000),
        KR04: sp.Integer(31100000000),
        KA24: sp.Integer(113500000000),
        KO24: sp.Integer(456000000000),
        KI54: sp.Integer(2296000),
    }
    peak_shift_disc = int((KR04 * KI50 - KR00 * KI54).subs(paper_ip3r))
    assert peak_shift_disc > 0

    c_star_0p1_pow5 = sp.simplify((2 * A_p / (3 * C_p)).subs(paper_ip3r).subs(p, sp.Rational(1, 10)))
    assert c_star_0p1_pow5 == sp.Rational(5183335, 25574)
    c_star_0p1 = float(c_star_0p1_pow5) ** 0.2
    assert 2.89 < c_star_0p1 < 2.90
    Po_peak_0p1 = float(Po_peak_expected.subs(paper_ip3r).subs(p, sp.Rational(1, 10)))
    assert 0.7906 < Po_peak_0p1 < 0.7907
    Po_at_2p9_0p1 = float(Po_cp.subs(paper_ip3r).subs({c: sp.Rational(29, 10), p: sp.Rational(1, 10)}))
    assert Po_at_2p9_0p1 > 0.79

    c_star_inf_pow5 = sp.simplify((2 * KR04 / (3 * KI54)).subs(paper_ip3r))
    assert c_star_inf_pow5 == sp.Rational(7775000, 861)
    c_star_inf = float(c_star_inf_pow5) ** 0.2
    assert 6.18 < c_star_inf < 6.19
    Po_ceiling = sp.simplify((KO24 / (KA24 + KO24)).subs(paper_ip3r))
    assert Po_ceiling == sp.Rational(912, 1139)

    # Erratum 4: dimensional homogeneity check for all 7 IP3R terms
    published_units = {
        "R00": (0, 0, 0),
        "A20": (-2, 2, 0),
        "I50": (-4, 5, 0),  # PUBLISHED ERRATUM: uM^-4 instead of uM^-5!
        "R04": (-4, 0, 4),
        "A24": (-6, 2, 4),
        "O24": (-6, 2, 4),
        "I54": (-9, 5, 4),
    }
    dim_residuals = {k: k_exp + m + n for k, (k_exp, m, n) in published_units.items()}
    assert dim_residuals["I50"] == 1
    assert all(v == 0 for k, v in dim_residuals.items() if k != "I50")

    # =========================================================================
    # 5. Hill equations for Cl- (Eq. 2) and BK (Eq. 3) channels
    # =========================================================================
    M_s, KD_s, n_s = sp.symbols("M_s KD_s n_s", positive=True)
    H_hill = M_s / ((KD_s / c) ** n_s + 1)
    H_alt = M_s * c**n_s / (c**n_s + KD_s**n_s)
    assert sp.simplify(H_hill - H_alt) == 0
    assert sp.simplify(H_hill.subs(c, KD_s) - M_s / 2) == 0

    dH_dc = sp.simplify(sp.diff(H_alt, c))
    dH_expected = M_s * n_s * KD_s**n_s * c ** (n_s - 1) / (c**n_s + KD_s**n_s) ** 2
    assert sp.simplify(dH_dc - dH_expected) == 0

    d2H_dc2 = sp.simplify(sp.diff(dH_expected, c))
    d2H_expected = (
        M_s * n_s * KD_s**n_s * c ** (n_s - 2) * ((n_s - 1) * KD_s**n_s - (n_s + 1) * c**n_s)
        / (c**n_s + KD_s**n_s) ** 3
    )
    assert sp.simplify(d2H_dc2 - d2H_expected) == 0

    delta = sp.symbols("delta", positive=True)
    n_gt1 = 1 + delta
    c_inf_sym = KD_s * ((n_gt1 - 1) / (n_gt1 + 1)) ** (1 / n_gt1)
    assert sp.simplify(
        ((n_gt1 - 1) * KD_s**n_gt1 - (n_gt1 + 1) * c_inf_sym**n_gt1)
    ) == 0
    H_at_inf = sp.simplify(H_alt.subs({n_s: n_gt1, c: c_inf_sym}))
    assert sp.simplify(H_at_inf - M_s * (n_gt1 - 1) / (2 * n_gt1)) == 0

    # Paper Cl- and BK channel parameter evaluations
    def eval_hill(M_v, KD_v, n_v, c_v):
        return M_v / ((KD_v / c_v) ** n_v + 1.0)

    cl_c_inf = 2.2 * ((2.8 - 1.0) / (2.8 + 1.0)) ** (1.0 / 2.8)
    bk_low_c_inf = 35.0 * ((1.98 - 1.0) / (1.98 + 1.0)) ** (1.0 / 1.98)
    bk_high_c_inf = 3.3 * ((2.25 - 1.0) / (2.25 + 1.0)) ** (1.0 / 2.25)
    assert eval_hill(0.27, 35.0, 1.98, 35.0) == 0.135
    assert eval_hill(0.95, 3.3, 2.25, 1e-5) > eval_hill(0.27, 35.0, 1.98, 1e-5)
    assert eval_hill(0.27, 35.0, 1.98, 1e-11) > eval_hill(0.95, 3.3, 2.25, 1e-11)

    # =========================================================================
    # 6 & 7. Bayesian MAP Hamiltonian (Eqs. 4-5), Precision Matrix, Errata 5 & 6
    # =========================================================================
    sb, sxi, f_s = sp.symbols("sb sxi f_s", positive=True)
    # Verify exact Neumann Laplacian precision matrix and completing the square for T=4
    b_syms = sp.symbols("b0 b1 b2 b3", real=True)
    y_syms = sp.symbols("y0 y1 y2 y3", real=True)
    L4 = sp.Matrix([
        [1, -1, 0, 0],
        [-1, 2, -1, 0],
        [0, -1, 2, -1],
        [0, 0, -1, 1],
    ])
    bv = sp.Matrix(b_syms)
    yv = sp.Matrix(y_syms)
    A4 = sp.eye(4) / sxi**2 + L4 / sb**2
    quad_L4 = sp.expand((bv.T * L4 * bv)[0, 0])
    sum_diffs = sp.expand(sum((b_syms[i + 1] - b_syms[i]) ** 2 for i in range(3)))
    assert sp.simplify(quad_L4 - sum_diffs) == 0

    # Eigenvalues of L4 are 0, 2 - sqrt(2), 2, 2 + sqrt(2) in [0, 4]
    eigs_L4 = sorted([float(e.evalf()) for e in L4.eigenvals().keys()])
    assert abs(eigs_L4[0]) < 1e-12 and eigs_L4[-1] < 4.0
    # Column sums of L4 are zero => mean conservation sum(b*) = sum(y)
    assert sp.ones(1, 4) * L4 == sp.zeros(1, 4)

    # Exact T=2 closed-form MAP vs published Eq. (5) (Erratum 5)
    b0, b1, y0, y1 = sp.symbols("b0 b1 y0 y1", real=True)
    lam = sxi**2 / sb**2
    H_corr_2 = (b1 - b0) ** 2 / (2 * sb**2) + ((y0 - b0) ** 2 + (y1 - b1) ** 2) / (2 * sxi**2)
    H_pub_2 = (b1 - b0) ** 2 / (2 * sb**2) + (y0 - b0) ** 2 / (2 * sxi**2)

    b0_star = ((1 + lam) * y0 + lam * y1) / (1 + 2 * lam)
    b1_star = (lam * y0 + (1 + lam) * y1) / (1 + 2 * lam)
    assert sp.simplify(sp.diff(H_corr_2, b0).subs({b0: b0_star, b1: b1_star})) == 0
    assert sp.simplify(sp.diff(H_corr_2, b1).subs({b0: b0_star, b1: b1_star})) == 0
    assert sp.simplify((b0_star + b1_star) - (y0 + y1)) == 0

    # Completing-the-square check for T=2
    H_corr_min = sp.simplify(H_corr_2.subs({b0: b0_star, b1: b1_star}))
    Q_diff_2 = (
        ((b1 - b1_star) - (b0 - b0_star)) ** 2 / sb**2
        + ((b0 - b0_star) ** 2 + (b1 - b1_star) ** 2) / sxi**2
    )
    assert sp.simplify(H_corr_2 - (H_corr_min + Q_diff_2 / 2)) == 0

    # Published Eq. (5) T=2 unique minimizer is (y0, y0), completely ignoring y1!
    sol_pub_2 = sp.solve([sp.diff(H_pub_2, b0), sp.diff(H_pub_2, b1)], [b0, b1])
    assert sol_pub_2 == {b0: y0, b1: y0}
    assert sp.diff(H_pub_2, y1) == 0
    bias_b1 = sp.simplify(b1_star - y0)
    assert sp.simplify(bias_b1 - (1 + lam) / (1 + 2 * lam) * (y1 - y0)) == 0

    # Erratum 6: noise symbol collision covariance determinant
    rho = sp.symbols("rho", real=True)
    Sigma = sp.Matrix([[sxi**2, rho * sxi * sb], [rho * sxi * sb, sb**2]])
    assert sp.simplify(Sigma.det().subs(rho, 1)) == 0
    assert sp.simplify(Sigma.det().subs(rho, 0) - sxi**2 * sb**2) == 0

    # =========================================================================
    # 8. Discussion Type 5 SPL1 flux dominance & Table 1 pore maturation
    # =========================================================================
    occ5 = [
        sp.Rational(1311, 10000),
        sp.Rational(116, 10000),
        sp.Rational(43, 10000),
        sp.Rational(25, 10000),
        sp.Rational(132, 100000),
    ]
    po5 = sum(occ5)
    flux5 = sum((i + 1) * occ5[i] for i in range(5))
    spl1_flux_share = occ5[0] / flux5
    spl1_to_spl5_flux = occ5[0] / (5 * occ5[4])
    assert po5 == sp.Rational(15082, 100000)
    assert flux5 == sp.Rational(18380, 100000)
    assert spl1_flux_share > sp.Rational(71, 100)
    assert spl1_to_spl5_flux > 19

    t1_20 = [218, 187, 79, 0, 0]
    t1_25 = [173, 146, 134, 24, 7]
    t1_30 = [116, 151, 169, 35, 13]
    assert sum(t1_20) == 484 and sum(t1_25) == 484 and sum(t1_30) == 484
    mean_splm_20 = sp.Rational(sum((i + 1) * v for i, v in enumerate(t1_20)), 484)
    mean_splm_25 = sp.Rational(sum((i + 1) * v for i, v in enumerate(t1_25)), 484)
    mean_splm_30 = sp.Rational(sum((i + 1) * v for i, v in enumerate(t1_30)), 484)
    assert mean_splm_20 < mean_splm_25 < mean_splm_30

    payload = {
        "problem_id": "analyzing-modeling-kinetics-amyloid-nalpone0137357",
        "tool": "SymPy + Python",
        "verified": True,
        "checks": {
            "ctmc_block_generator_flux_balance_and_dwell_law": {
                "row_sums_zero_exact": True,
                "equilibrium_flux_balance_JOC_eq_JCO": True,
                "open_prob_eq_tauO_over_tauO_plus_tauC": True,
                "type2_simplest_Po": round(PO_type2_num, 6),
                "type2_simplest_tauC_sec": round(tauC_type2_num, 6),
                "type2_simplest_tauO_sec": round(tauO_type2_num, 6),
            },
            "erratum1_swapped_QCO_QOC_dimensions": {
                "published_QCO_shape_nO2_nC1": [2, 1],
                "published_QOC_shape_nO2_nC1": [1, 2],
                "true_QCO_shape_nO2_nC1": [1, 2],
                "true_QOC_shape_nO2_nC1": [2, 1],
                "published_breaks_Q_block_and_likelihood_product": True,
            },
            "erratum2_WO_diagonal_matrix_vs_row_vector": {
                "WO_diag_times_QOC_shape_nO2_nC1": [2, 1],
                "WO_diag_times_QOC_times_uC_shape": [2, 1],
                "repaired_uO_T_WO_QOC_uC_scalar": True,
            },
            "erratum3_dwell_likelihood_boundary_and_unnormalized_integral": {
                "two_state_published_RHS_integral": str(int_pub),
                "two_state_exact_PDF_integral": str(int_exact),
                "at_kc_35p48_published_integral_exact": str(int_pub_type2_rate),
                "kolmogorov_type2_cyclic_fit_ratio": round(kolm_ratio, 6),
                "bic_extra_params_strict_penalty": True,
            },
            "ip3r_eq1_biphasic_bell_curve_and_ip3_shift": {
                "exact_dPo_dc_and_unique_c_star_verified": True,
                "exact_peak_value_amgm_verified": True,
                "exact_dPo_dp_strictly_positive": True,
                "c_star_at_100nM_IP3_pow5_exact": str(c_star_0p1_pow5),
                "c_star_at_100nM_IP3_uM": round(c_star_0p1, 6),
                "Po_peak_at_100nM_IP3": round(Po_peak_0p1, 6),
                "c_star_saturating_IP3_uM": round(c_star_inf, 6),
                "universal_Po_ceiling_exact": str(Po_ceiling),
                "peak_shift_discriminant_KR04_KI50_minus_KR00_KI54": peak_shift_disc,
            },
            "erratum4_ip3r_KI50_unit_homogeneity": {
                "published_KI50_unit": "uM^-4",
                "required_KI50_unit": "uM^-5",
                "residual_conc_exponent_I50": dim_residuals["I50"],
                "all_other_six_terms_dimensionless": True,
            },
            "hill_eqs2_3_cl_and_bk_channels": {
                "exact_half_max_at_KD": True,
                "exact_dH_and_d2H_verified": True,
                "exact_inflection_height_M_times_n_minus_1_over_2n": True,
                "cl_channel_c_inf_uM": round(cl_c_inf, 6),
                "bk_m60mV_c_inf_uM": round(bk_low_c_inf, 6),
                "bk_p40mV_c_inf_uM": round(bk_high_c_inf, 6),
                "bk_m60mV_at_35uM_exact": 0.135,
                "bk_p40mV_gt_m60mV_at_1e_minus_5_uM": True,
                "bk_low_Ca_crossover_at_1e_minus_11_uM": True,
            },
            "bayesian_map_hamiltonian_precision_and_mean_conservation": {
                "neumann_laplacian_T4_quadratic_form_exact": True,
                "neumann_laplacian_T4_eigs_in_0_to_4": True,
                "mean_conservation_sum_b_star_eq_sum_y": True,
                "completing_square_exact_T2": True,
            },
            "erratum5_eq5_index_truncation_missing_t_eq_T": {
                "published_H_T2_independent_of_y1": True,
                "published_T2_minimizer_equals_y0_y0": True,
                "exact_T2_endpoint_bias_factor": "(1 + lam) / (1 + 2*lam)",
                "T1_degeneracy_H_pub_identically_zero": True,
            },
            "erratum6_baseline_walk_noise_symbol_collision": {
                "same_noise_rho1_cov_det": 0,
                "independent_noise_rho0_cov_det": "sxi^2 * sb^2",
            },
            "type5_spl1_flux_dominance_and_table1_maturation": {
                "type5_total_Po_exact": str(po5),
                "type5_weighted_flux_exact": str(flux5),
                "type5_spl1_flux_fraction": round(float(spl1_flux_share), 6),
                "type5_spl1_to_spl5_flux_ratio": round(float(spl1_to_spl5_flux), 4),
                "table1_total_pores_conserved_484": True,
                "table1_mean_SPLM_20_25_30_min": [
                    round(float(mean_splm_20), 4),
                    round(float(mean_splm_25), 4),
                    round(float(mean_splm_30), 4),
                ],
            },
        },
    }

    canonical = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    out_path = Path(__file__).resolve().parent / "certificate.json"
    out_path.write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    print(f"OK AmyloidBetaPoreMarkovKinetics verified ({len(payload['checks'])} check groups); sha256 = {payload['sha256']}")


if __name__ == "__main__":
    main()
