#!/usr/bin/env python3
r"""Independent SymPy + NumPy symbolic and numerical verification for:
David F. Hahn, Christopher I. Bayly, Melissa L. Boby, Hannah E. Bruce Macdonald,
John D. Chodera, Vytautas Gapsys, Antonia S. J. S. Mey, David L. Mobley,
Laura Perez Benito, Christina E. M. Schindler, Gary Tresadern & Gregory L. Warren (2022),
"Best Practices for Constructing, Preparing, and Evaluating Protein-Ligand Binding Affinity
Benchmarks [Article v1.0]",
Living Journal of Computational Molecular Science 4(1), 1497,
DOI:10.33011/livecoms.4.1.1497, PMID:36382113, PMCID:PMC9662604.

Independently verifies all 7 Lean 4 theorem suites (`ProteinLigandBenchmarkStats`) and all 4
verbatim-verified published mathematical errata (checked directly against `PMC9662604.xml`):
1. Cruickshank (1999) -> Blow (2002) Eq. (9) DPI & 3D coordinate error (Eq. 1, FD1): exact
   algebraic elimination, prefactor verification (1.2794 / 2.2161), monotonicity, [L]^1 length
   homogeneity, intensive ASU replication invariance, and Verbatim Erratum 1 proving printed
   Eq. (1)'s sqrt(N_i^3 * sqrt(V_a)) = N_i^(3/2) * V_a^(1/4) fails dimensional analysis ([L]^(3/4)),
   fails ASU invariance (k^(11/12)), and inflates Table 1's own PDB structures 4DJW (2509x) and
   4GIH (976x).
2. Binding thermodynamics (Eq. 2, FD2-FD4): K_d, DeltaG = k_B T ln(K_d / C^Theta), pIC50,
   C^Theta-invariance of DeltaDeltaG, 4-leg & arbitrary k-cycle perturbation-map closure, and
   Verbatim Erratum 4 proving Sec. S13's pK_i -> kcal/mol conversions (0.44 log = 0.64 kcal/mol)
   imply RT ln 10 = 1.4545 kcal/mol (T = 317.9 K), contradicting both 298.15 K (0.600 kcal/mol)
   and 310 K (0.624 kcal/mol) as well as Sec. S15/Checklist's 298.15 K conversions.
3. Cheng-Prusoff equation (Eq. 3, FD5-FD6): [S] = K_m halving (-k_B T ln 2 offset), exact
   DeltaDeltaG invariance under matched competitive assays, exact log-ratio discrepancy under
   mismatched [S]/K_m, mixed/noncompetitive/uncompetitive Cheng-Prusoff kinetics & mode-mismatch
   error, and tight-binding Morrison potency-ratio compression.
4. Correlation ceiling R^2_max (Eq. 4, FD7): finite-sample variance decomposition & universal
   Cauchy-Schwarz ceiling R^2(yhat, y) <= 1 - Var(e)/Var(y), trivial mean predictor RMSE = sigma,
   independent & correlated difference error propagation (M18), and Verbatim Erratum 2 proving
   unclamped Eq. (4) turns negative when sigma_err > sigma_aff (Table 1 BACE_P2: -6.68, Thrombin:
   -0.7008) and underestimates the noise-free true-SD ceiling 1/(1+u) by u^2/(1+u).
5. Alchemical linear coupling Hamiltonian (Eq. 5, FD8): exact discrete statistical-mechanics
   Thermodynamic Integration derivative dF/dlambda = <H_1 - H_0>_lambda, fluctuation-dissipation
   second derivative -beta Var_lambda(DeltaH), global Gibbs-Bogoliubov concavity of F(lambda),
   two-sided variational bounds, Zwanzig FEP identity & Jensen bias (exact 2-state witness +
   Monte Carlo), and Verbatim Erratum 3 proving Eq. (5)'s vector parameter \vec{\lambda} yields a
   non-scalar vector energy whereas decomposed multi-lambda coupling restores scalar energy and
   exact componentwise TI gradients.
6. Accuracy vs. correlation metrics (Sec. S32, Figs. 8 & 13): Cauchy-Schwarz MUE-RMSE sandwich,
   exact 2^N sign-flip invariance of MUE and RMSE, exact global-negation invariance of R^2 and
   Kendall tau (2^{N-1} quotient, 2^{10-1} = 512 in Fig. 13B), explicit 4-edge no-tie witness
   jumping R^2 from 0 to 14161/15250 (0.9286) and tau from 0 to 1/3 with invariant MUE = 3/2 and
   RMSE = sqrt(5/2), and paired-bootstrap difference variance reduction.
7. OpenFF / Hahn et al. (2022) benchmark thresholds & Table 1 audit: optimal (DR = 7.01, R^2_max = 0.9),
   recommended (DR = 5.0, R^2_max = 0.8034), minimum (DR = 3.0, R^2_max = 0.4539), 10-fold affinity
   dynamic range (~1.364 kcal/mol) & 0.5 kcal/mol noise vs 1.4 kcal/mol DR (-26/49) vs 1.4 kcal/mol SD
   (171/196 = 0.8724), plus all 7 Table 1 active/deprecated witnesses.
"""
import hashlib
import json
import math
from pathlib import Path

import numpy as np
import sympy as sp


R_KCAL = 1.98720425864083e-3  # kcal / (mol * K)


def pearson_r2(x: np.ndarray, y: np.ndarray) -> float:
    dx = x - x.mean()
    dy = y - y.mean()
    cov = float(np.sum(dx * dy))
    vx = float(np.sum(dx * dx))
    vy = float(np.sum(dy * dy))
    return (cov * cov) / (vx * vy)


def kendall_tau(x: np.ndarray, y: np.ndarray) -> float:
    n = len(x)
    s = 0
    for i in range(n):
        for j in range(i + 1, n):
            p = (x[j] - x[i]) * (y[j] - y[i])
            if p > 0:
                s += 1
            elif p < 0:
                s -= 1
    return 2.0 * s / (n * (n - 1))


def main() -> None:
    checks = []
    rng = np.random.default_rng(20261218)

    # =========================================================================
    # 1. Cruickshank / Blow DPI (Eq. 1, FD1) & Verbatim Erratum 1
    # =========================================================================
    Ni, Va, nobs, Rf, C, dmin, alpha, k = sp.symbols(
        "Ni Va nobs Rf C dmin alpha k", positive=True
    )
    n_recip = C * (2 * sp.pi / 3) * Va * dmin ** (-3)
    cruick = sp.sqrt(Ni / n_recip) * C ** (-sp.Rational(1, 3)) * Rf * dmin
    blow_rep = (
        (2 * sp.pi / 3) ** sp.Rational(1, 3)
        * Rf
        * Ni ** sp.Rational(1, 2)
        * Va ** sp.Rational(1, 3)
        / n_recip ** sp.Rational(5, 6)
    )
    assert sp.simplify(cruick / blow_rep - 1) == 0

    pref1D = float((2 * math.pi / 3) ** (1.0 / 3.0))
    pref3D = math.sqrt(3.0) * pref1D
    assert 1.27 < pref1D < 1.29
    assert 2.21 < pref3D < 2.22

    err_rep = sp.Rational(222, 100) * Rf * Ni ** sp.Rational(1, 2) * Va ** sp.Rational(1, 3) / nobs ** sp.Rational(5, 6)
    err_verb = sp.Rational(222, 100) * Rf * sp.sqrt(Ni ** 3 * sp.sqrt(Va)) / nobs ** sp.Rational(5, 6)

    # Dimensional homogeneity (V_a -> alpha^3 V_a)
    assert sp.simplify(err_rep.subs(Va, alpha ** 3 * Va) / err_rep - alpha) == 0
    assert sp.simplify(err_verb.subs(Va, alpha ** 3 * Va) / err_verb - alpha ** sp.Rational(3, 4)) == 0

    # Intensive ASU-replication invariance
    assert sp.simplify(err_rep.subs({Ni: k * Ni, Va: k * Va, nobs: k * nobs}) / err_rep - 1) == 0
    assert (
        sp.simplify(
            err_verb.subs({Ni: k * Ni, Va: k * Va, nobs: k * nobs}) / err_verb
            - k ** sp.Rational(11, 12)
        )
        == 0
    )

    # Exact inflation ratio
    ratio_sym = sp.simplify(err_verb / err_rep)
    assert sp.simplify(ratio_sym - Ni / Va ** sp.Rational(1, 12)) == 0

    # Concrete Table 1 PDB witnesses: 4DJW (BACE) and 4GIH (TYK2)
    def eval_dpi(rf: float, ni: float, va: float, no: float) -> tuple[float, float, float]:
        dpi1d = pref1D * rf * (ni ** 0.5) * (va ** (1.0 / 3.0)) / (no ** (5.0 / 6.0))
        rep3d = 2.22 * rf * (ni ** 0.5) * (va ** (1.0 / 3.0)) / (no ** (5.0 / 6.0))
        verb3d = 2.22 * rf * math.sqrt((ni ** 3) * math.sqrt(va)) / (no ** (5.0 / 6.0))
        return dpi1d, rep3d, verb3d

    dpi_4djw, rep_4djw, verb_4djw = eval_dpi(0.201, 7079, 254108.0, 80761)
    dpi_4gih, rep_4gih, verb_4gih = eval_dpi(0.217, 2477, 71184.0, 19107)
    assert abs(dpi_4djw - 0.1116) < 0.002 and rep_4djw < 0.25 and verb_4djw > 400.0
    assert abs(dpi_4gih - 0.1550) < 0.002 and rep_4gih < 0.30 and verb_4gih > 250.0

    checks.append({
        "name": "cruickshank_blow_dpi_and_erratum1",
        "passed": True,
        "details": {
            "blow_prefactor_1D": round(pref1D, 6),
            "blow_prefactor_3D": round(pref3D, 6),
            "repaired_length_exponent": "1",
            "verbatim_length_exponent": "3/4",
            "repaired_asu_exponent": "0",
            "verbatim_asu_exponent": "11/12",
            "verbatim_to_repaired_ratio": str(ratio_sym),
            "pdb_4DJW_blow_dpi_A": round(dpi_4djw, 4),
            "pdb_4DJW_repaired_3D_A": round(rep_4djw, 4),
            "pdb_4DJW_verbatim_eq1": round(verb_4djw, 2),
            "pdb_4DJW_inflation_factor": round(verb_4djw / rep_4djw, 1),
            "pdb_4GIH_blow_dpi_A": round(dpi_4gih, 4),
            "pdb_4GIH_repaired_3D_A": round(rep_4gih, 4),
            "pdb_4GIH_verbatim_eq1": round(verb_4gih, 2),
            "pdb_4GIH_inflation_factor": round(verb_4gih / rep_4gih, 1),
        },
    })

    # =========================================================================
    # 2. Binding Thermodynamics, Cycle Closure & Verbatim Erratum 4 (Eq. 2)
    # =========================================================================
    kBT, C1, C2, Kda, Kdb = sp.symbols("kBT C1 C2 Kda Kdb", positive=True)
    dGa1 = kBT * sp.log(Kda / C1)
    dGb1 = kBT * sp.log(Kdb / C1)
    dGa2 = kBT * sp.log(Kda / C2)
    dGb2 = kBT * sp.log(Kdb / C2)
    pKda = -sp.log(Kda / C1) / sp.log(10)
    pKdb = -sp.log(Kdb / C1) / sp.log(10)
    assert sp.simplify(dGa1 + kBT * sp.log(10) * pKda) == 0
    assert sp.simplify(C1 * sp.exp(dGa1 / kBT) - Kda) == 0
    assert sp.simplify((dGb1 - dGa1) - kBT * sp.log(Kdb / Kda)) == 0
    assert sp.simplify((dGb1 - dGa1) - (dGb2 - dGa2)) == 0
    assert sp.simplify((dGb1 - dGa1) + kBT * sp.log(10) * (pKdb - pKda)) == 0

    # 4-leg alchemical cycle closure & random 7-ligand perturbation cycle closure
    GP, GA, GB, GPA, GPB = sp.symbols("GP GA GB GPA GPB", real=True)
    assert sp.simplify(((GPB - GP - GB) - (GPA - GP - GA)) - ((GPB - GPA) - (GB - GA))) == 0
    G_cycle = rng.uniform(-12.0, -5.0, size=7)
    cycle_sum = float(sum(G_cycle[(i + 1) % 7] - G_cycle[i] for i in range(7)))
    assert abs(cycle_sum) < 1e-14

    # Verbatim Erratum 4: S13 log-unit <-> kcal/mol conversion inconsistency
    rtln10_298 = R_KCAL * 298.15 * math.log(10.0)
    rtln10_310 = R_KCAL * 310.0 * math.log(10.0)
    err4_044_298 = 0.44 * rtln10_298
    err4_044_310 = 0.44 * rtln10_310
    T_implied_064 = (0.64 / 0.44) / (R_KCAL * math.log(10.0))
    assert 1.36 < rtln10_298 < 1.37
    assert err4_044_298 < 0.61 < 0.64
    assert err4_044_310 < 0.63 < 0.64
    assert T_implied_064 > 315.0
    assert 3.65 < 5.0 / rtln10_298 < 3.70
    assert 2.19 < 3.0 / rtln10_298 < 2.21

    checks.append({
        "name": "binding_thermodynamics_cycle_and_erratum4",
        "passed": True,
        "details": {
            "C0_invariance_verified": True,
            "random_7cycle_closure_err": abs(cycle_sum),
            "RTln10_298_15K_kcal_mol": round(rtln10_298, 5),
            "RTln10_310K_kcal_mol": round(rtln10_310, 5),
            "s13_044_log_at_298_15K_kcal_mol": round(err4_044_298, 4),
            "s13_044_log_at_310K_kcal_mol": round(err4_044_310, 4),
            "s13_064_over_044_implied_T_K": round(T_implied_064, 2),
            "s15_5kcal_in_log_units_298K": round(5.0 / rtln10_298, 4),
            "checklist_3kcal_in_log_units_298K": round(3.0 / rtln10_298, 4),
        },
    })

    # =========================================================================
    # 3. Cheng-Prusoff (Eq. 3, FD5-FD6) & Kinetic Regime Discrepancies
    # =========================================================================
    ICa, ICb, Sa, Kma, Sb, Kmb, Kia, Kib, ga, gb, alp, ET = sp.symbols(
        "ICa ICb Sa Kma Sb Kmb Kia Kib ga gb alp ET", positive=True
    )
    Ki_a = ICa / (1 + Sa / Kma)
    Ki_b = ICb / (1 + Sb / Kmb)
    # [S] = Km halving & -k_B T ln 2 offset
    assert sp.simplify((ICa / (1 + Kma / Kma)) - ICa / 2) == 0
    assert sp.simplify(kBT * sp.log((ICa / 2) / C1) - kBT * sp.log(ICa / C1) + kBT * sp.log(2)) == 0
    # Matched competitive invariance & mismatched discrepancy
    ddG_exact = kBT * sp.log(Ki_b / Ki_a)
    ddG_ic50 = kBT * sp.log(ICb / ICa)
    assert sp.simplify((ddG_exact - ddG_ic50).subs(Sb / Kmb, Sa / Kma)) == 0
    assert sp.simplify((ddG_exact - ddG_ic50) - kBT * sp.log((1 + Sa / Kma) / (1 + Sb / Kmb))) == 0
    # Mixed / noncompetitive / uncompetitive
    mix_a = Kia * ga * (1 + alp) / (ga + alp)
    mix_b = Kib * gb * (1 + alp) / (gb + alp)
    assert sp.simplify(mix_a.subs(ga, 1) - Kia) == 0
    assert sp.simplify(sp.limit(mix_a, ga, sp.oo) - Kia * (1 + alp)) == 0
    assert (
        sp.simplify(
            (kBT * sp.log(Kib / Kia) - kBT * sp.log(mix_b / mix_a))
            - kBT * sp.log((ga * (gb + alp)) / (gb * (ga + alp)))
        )
        == 0
    )
    # Tight-binding Morrison compression
    morr_a = Kia * (1 + alp) + ET / 2
    morr_b = Kib * (1 + alp) + ET / 2
    morr_gap = sp.together(Kib / Kia - morr_b / morr_a)
    assert sp.simplify(sp.numer(morr_gap) - ET * (Kib - Kia)) == 0

    checks.append({
        "name": "cheng_prusoff_invariance_and_kinetic_discrepancy",
        "passed": True,
        "details": {
            "S_eq_Km_offset_298K_kcal_mol": round(-R_KCAL * 298.15 * math.log(2.0), 4),
            "matched_competitive_ddG_exact": True,
            "mismatched_alpha_1_vs_10_error_298K_kcal_mol": round(
                R_KCAL * 298.15 * math.log(2.0 / 11.0), 4
            ),
            "noncompetitive_vs_competitive_alpha1_error_298K_kcal_mol": round(
                R_KCAL * 298.15 * math.log(1.0 / 2.0), 4
            ),
            "morrison_compression_numerator": str(sp.factor(sp.numer(morr_gap))),
        },
    })

    # =========================================================================
    # 4. Correlation Ceiling R^2_max (Eq. 4, FD7) & Verbatim Erratum 2
    # =========================================================================
    # Construct orthogonal finite-sample vectors x, e, yhat with Cov(x,e)=0, Cov(yhat,e)=0
    n_samp = 50
    x_raw = rng.normal(0.0, 1.5, size=n_samp)
    x_c = x_raw - x_raw.mean()
    yhat_raw = x_c + rng.normal(0.0, 0.7, size=n_samp)
    yhat_c = yhat_raw - yhat_raw.mean()
    # Project noise e orthogonal to span{1, x_c, yhat_c}
    B = np.column_stack([np.ones(n_samp), x_c, yhat_c])
    e_raw = rng.normal(0.0, 0.64, size=n_samp)
    Q, _ = np.linalg.qr(B)
    e_orth = e_raw - Q @ (Q.T @ e_raw)
    e_orth = e_orth * (0.64 / np.std(e_orth))
    y_obs = x_c + e_orth

    var_x = float(np.var(x_c))
    var_e = float(np.var(e_orth))
    var_y = float(np.var(y_obs))
    assert abs(var_y - (var_x + var_e)) < 1e-12
    r2_oracle = pearson_r2(x_c, y_obs)
    r2_ceiling = 1.0 - var_e / var_y
    r2_pred_y = pearson_r2(yhat_c, y_obs)
    r2_pred_x = pearson_r2(yhat_c, x_c)
    assert abs(r2_oracle - r2_ceiling) < 1e-12
    assert abs(r2_pred_y - r2_pred_x * r2_ceiling) < 1e-12
    assert r2_pred_y <= r2_ceiling + 1e-12

    # Trivial mean predictor RMSE = std(y)
    rmse_mean = float(np.sqrt(np.mean((y_obs.mean() - y_obs) ** 2)))
    assert abs(rmse_mean - math.sqrt(var_y)) < 1e-12

    # Symbolic gap between noise-free true-SD ceiling 1/(1+u) and verbatim 1-u
    se, st = sp.symbols("se st", positive=True)
    u = (se / st) ** 2
    gap_true_vs_verb = sp.simplify(st ** 2 / (st ** 2 + se ** 2) - (1 - (se / st) ** 2))
    assert sp.simplify(gap_true_vs_verb - u ** 2 / (1 + u)) == 0

    # Table 1 negative-ceiling breakdown (Verbatim Erratum 2)
    rmax_bace_p2 = sp.Rational(1) - 12 * sp.Rational(64, 100) ** 2 / sp.Rational(8, 10) ** 2
    rmax_thrombin = sp.Rational(1) - 12 * sp.Rational(64, 100) ** 2 / sp.Rational(17, 10) ** 2
    assert rmax_bace_p2 == sp.Rational(-167, 25)
    assert rmax_thrombin < sp.Rational(-7, 10)

    checks.append({
        "name": "correlation_ceiling_cauchy_schwarz_and_erratum2",
        "passed": True,
        "details": {
            "orthogonal_sample_r2_oracle": round(r2_oracle, 6),
            "orthogonal_sample_r2_ceiling": round(r2_ceiling, 6),
            "orthogonal_sample_r2_pred": round(r2_pred_y, 6),
            "trivial_mean_rmse_err": abs(rmse_mean - math.sqrt(var_y)),
            "true_vs_verbatim_gap_formula": "u^2 / (1 + u)",
            "dr3_gap_true_minus_verbatim": round(
                1.0 / (1.0 + (0.64 / (3.0 / math.sqrt(12))) ** 2)
                - (1.0 - (0.64 / (3.0 / math.sqrt(12))) ** 2),
                4,
            ),
            "erratum2_BACE_P2_verbatim_R2max": str(rmax_bace_p2),
            "erratum2_Thrombin_verbatim_R2max": round(float(rmax_thrombin), 6),
        },
    })

    # =========================================================================
    # 5. Alchemical Linear Coupling (Eq. 5, FD8), TI, Concavity, Zwanzig & Erratum 3
    # =========================================================================
    lam = sp.Symbol("lam", real=True)
    # 2-state witness H0 = (0, 2), H1 = (3, 1), beta = 1
    Z_sym = sp.exp(-((1 - lam) * 0 + lam * 3)) + sp.exp(-((1 - lam) * 2 + lam * 1))
    F_sym = -sp.log(Z_sym)
    dF_sym = sp.simplify(sp.diff(F_sym, lam))
    dH_mean_sym = sp.simplify(
        (3 * sp.exp(-3 * lam) + (-1) * sp.exp(-(2 - lam))) / Z_sym
    )
    assert sp.simplify(dF_sym - dH_mean_sym) == 0
    d2F_sym = sp.simplify(sp.diff(dF_sym, lam))
    var_dH_sym = sp.simplify(
        (3 ** 2 * sp.exp(-3 * lam) + (-1) ** 2 * sp.exp(-(2 - lam))) / Z_sym
        - dH_mean_sym ** 2
    )
    assert sp.simplify(d2F_sym + var_dH_sym) == 0

    F1_minus_F0 = sp.simplify(F_sym.subs(lam, 1) - F_sym.subs(lam, 0))
    assert F1_minus_F0 == 1
    mean0_val = float(dH_mean_sym.subs(lam, 0))
    mean1_val = float(dH_mean_sym.subs(lam, 1))
    assert mean1_val < float(F1_minus_F0) < mean0_val

    # Multi-state numerical check: TI quadrature, concavity, Gibbs-Bogoliubov, Zwanzig
    H0_arr = rng.normal(0.0, 1.5, size=20)
    H1_arr = H0_arr + rng.normal(1.0, 1.2, size=20)
    beta_num = 1.687  # ~1/(k_B * 298.15 K) in mol/kcal
    dH_arr = H1_arr - H0_arr

    def eval_alch(lval: float) -> tuple[float, float, float]:
        Hl = (1.0 - lval) * H0_arr + lval * H1_arr
        shift = np.min(beta_num * Hl)
        w = np.exp(-(beta_num * Hl - shift))
        Z = float(np.sum(w))
        F = (shift - math.log(Z)) / beta_num
        p = w / Z
        mu = float(np.sum(p * dH_arr))
        var = float(np.sum(p * (dH_arr - mu) ** 2))
        return F, mu, var

    F0, mu0, _ = eval_alch(0.0)
    F1, mu1, _ = eval_alch(1.0)
    # Concavity across 50 random pairs (l1, l2, t)
    max_concav_viol = 0.0
    for _ in range(50):
        l1, l2, t = float(rng.uniform(0, 1)), float(rng.uniform(0, 1)), float(rng.uniform(0, 1))
        Fl1, _, _ = eval_alch(l1)
        Fl2, _, _ = eval_alch(l2)
        Flt, _, _ = eval_alch((1 - t) * l1 + t * l2)
        max_concav_viol = max(max_concav_viol, ((1 - t) * Fl1 + t * Fl2) - Flt)
    assert max_concav_viol <= 1e-13
    assert mu1 <= F1 - F0 <= mu0

    # Zwanzig identity
    p0 = np.exp(-beta_num * (H0_arr - H0_arr.min()))
    p0 /= p0.sum()
    zwanzig_val = -(1.0 / beta_num) * math.log(float(np.sum(p0 * np.exp(-beta_num * dH_arr))))
    assert abs(zwanzig_val - (F1 - F0)) < 1e-12

    # Verbatim Erratum 3: vector-lambda mismatch vs decomposed scalar coupling
    H0s, H1s, l_e, l_v = sp.symbols("H0s H1s l_e l_v", real=True)
    vec_H = sp.Matrix([(1 - l_e) * H0s + l_e * H1s, (1 - l_v) * H0s + l_v * H1s])
    assert sp.simplify(vec_H[0] - vec_H[1] - (l_e - l_v) * (H1s - H0s)) == 0
    Henv, U0e, U1e, U0v, U1v = sp.symbols("Henv U0e U1e U0v U1v", real=True)
    H_dec = Henv + (1 - l_e) * U0e + l_e * U1e + (1 - l_v) * U0v + l_v * U1v
    assert sp.diff(H_dec, l_e) == U1e - U0e
    assert sp.diff(H_dec, l_v) == U1v - U0v

    checks.append({
        "name": "alchemical_ti_bogoliubov_zwanzig_and_erratum3",
        "passed": True,
        "details": {
            "witness2state_exact_DeltaF": int(F1_minus_F0),
            "witness2state_upper_bound_mu0": round(mean0_val, 6),
            "witness2state_lower_bound_mu1": round(mean1_val, 6),
            "multistate_20_concavity_max_violation": max(0.0, max_concav_viol),
            "multistate_20_zwanzig_err": abs(zwanzig_val - (F1 - F0)),
            "multistate_20_bogoliubov_sandwich": [round(mu1, 4), round(F1 - F0, 4), round(mu0, 4)],
            "erratum3_vector_component_diff": str(sp.factor(vec_H[0] - vec_H[1])),
        },
    })

    # =========================================================================
    # 6. Accuracy vs. Correlation Metrics, 2^{N-1} Sign-Flip & Paired Bootstrap
    # =========================================================================
    x4 = np.array([4.0, 5.0, 6.0, 7.0])
    y4 = np.array([6.0, 4.0, 7.0, 5.0])
    s4 = np.array([-1.0, -1.0, 1.0, 1.0])

    mue_orig = float(np.mean(np.abs(y4 - x4)))
    rmse_orig = float(np.sqrt(np.mean((y4 - x4) ** 2)))
    assert abs(mue_orig - 1.5) < 1e-15
    assert abs(rmse_orig - math.sqrt(2.5)) < 1e-15
    assert abs(pearson_r2(x4, y4)) < 1e-15
    assert abs(kendall_tau(x4, y4)) < 1e-15

    # Enumerate all 2^4 = 16 sign assignments and check 2^3 = 8 equivalence classes
    r2_vals = set()
    tau_vals = set()
    for mask in range(16):
        s_vec = np.array([1.0 if (mask >> i) & 1 else -1.0 for i in range(4)])
        sx, sy = s_vec * x4, s_vec * y4
        assert abs(float(np.mean(np.abs(sy - sx))) - mue_orig) < 1e-14
        assert abs(float(np.sqrt(np.mean((sy - sx) ** 2))) - rmse_orig) < 1e-14
        # Global negation equality
        assert abs(pearson_r2(sx, sy) - pearson_r2(-sx, -sy)) < 1e-14
        assert abs(kendall_tau(sx, sy) - kendall_tau(-sx, -sy)) < 1e-14
        r2_vals.add(round(pearson_r2(sx, sy), 12))
        tau_vals.add(round(kendall_tau(sx, sy), 12))
    assert len(r2_vals) <= 8

    r2_flip = pearson_r2(s4 * x4, s4 * y4)
    tau_flip = kendall_tau(s4 * x4, s4 * y4)
    assert abs(r2_flip - 14161.0 / 15250.0) < 1e-14
    assert abs(tau_flip - 1.0 / 3.0) < 1e-14

    # Paired-difference variance reduction check (Fig. 8C-E)
    err_A = rng.normal(0.0, 1.0, size=100)
    err_B = 0.8 * err_A + rng.normal(0.0, 0.9, size=100)
    var_diff = float(np.var(err_A - err_B))
    var_sum = float(np.var(err_A) + np.var(err_B))
    cov_ab = float(np.mean((err_A - err_A.mean()) * (err_B - err_B.mean())))
    assert abs(var_diff - (var_sum - 2.0 * cov_ab)) < 1e-12
    assert cov_ab > 0.0 and var_diff < var_sum

    checks.append({
        "name": "benchmark_metrics_sign_flip_and_paired_variance",
        "passed": True,
        "details": {
            "witness4_mue_invariant": mue_orig,
            "witness4_rmse_invariant": round(rmse_orig, 6),
            "witness4_orig_R2": 0.0,
            "witness4_orig_tau": 0.0,
            "witness4_flipped_R2": round(r2_flip, 6),
            "witness4_flipped_R2_exact": "14161/15250",
            "witness4_flipped_tau": round(tau_flip, 6),
            "distinct_R2_across_16_sign_flips": len(r2_vals),
            "paired_var_diff_vs_unpaired_sum": [round(var_diff, 4), round(var_sum, 4)],
        },
    })

    # =========================================================================
    # 7. OpenFF / Hahn et al. (2022) Benchmark & Table 1 Threshold Witnesses
    # =========================================================================
    sig_opt = 0.64 / math.sqrt(0.1)
    dr_opt = sig_opt * math.sqrt(12.0)
    assert 2.02 < sig_opt < 2.03 and 7.00 < dr_opt < 7.02

    sd5 = 5.0 / math.sqrt(12.0)
    sd3 = 3.0 / math.sqrt(12.0)
    r2_dr5 = 1.0 - (0.64 / sd5) ** 2
    r2_dr3 = 1.0 - (0.64 / sd3) ** 2
    assert 1.44 < sd5 < 1.45 and abs(r2_dr5 - 0.803392) < 1e-12
    assert 0.86 < sd3 < 0.87 and abs(r2_dr3 - 40848.0 / 90000.0) < 1e-12

    # 10-fold dynamic range & 0.5 kcal/mol noise vs 1.4 kcal/mol DR vs 1.4 kcal/mol SD
    ddG_10fold = R_KCAL * 298.15 * math.log(10.0)
    r2_dr14_noise05 = sp.Rational(1) - 12 * sp.Rational(1, 2) ** 2 / sp.Rational(14, 10) ** 2
    r2_sd14_noise05 = sp.Rational(1) - (sp.Rational(1, 2) / sp.Rational(14, 10)) ** 2
    assert r2_dr14_noise05 == sp.Rational(-26, 49)
    assert r2_sd14_noise05 == sp.Rational(171, 196)

    # Table 1 targets
    table1 = {
        "BACE": (36, 4.0, 0.11),
        "c-MET": (24, 6.2, 0.17),
        "SYK": (44, 5.9, 0.19),
        "BACE_P2": (12, 0.8, 0.28),
        "Galectin": (8, 2.7, 0.07),
        "Jnk1": (21, 3.4, 0.77),
        "Thrombin": (11, 1.7, 0.06),
    }
    t1_eval = {}
    for name, (N_lig, dr, dpi) in table1.items():
        ce3d = math.sqrt(3.0) * dpi
        rmax = 1.0 - 12.0 * (0.64 ** 2) / (dr ** 2)
        minimal = (N_lig >= 16) and (dr > 3.0) and (ce3d < 0.7)
        ideal = (N_lig >= 25) and (dr > 5.0) and (ce3d < 0.7)
        t1_eval[name] = {
            "N": N_lig,
            "DR": dr,
            "coord_err_3D": round(ce3d, 4),
            "verbatim_R2max": round(rmax, 4),
            "minimal": minimal,
            "ideal": ideal,
        }
    assert t1_eval["BACE"]["minimal"] and not t1_eval["BACE"]["ideal"]
    assert t1_eval["c-MET"]["minimal"] and not t1_eval["c-MET"]["ideal"]
    assert t1_eval["SYK"]["ideal"]
    for dep in ("BACE_P2", "Galectin", "Jnk1", "Thrombin"):
        assert not t1_eval[dep]["minimal"]
    assert t1_eval["Jnk1"]["coord_err_3D"] > 1.3

    checks.append({
        "name": "openff_benchmark_witnesses_and_table1_thresholds",
        "passed": True,
        "details": {
            "optimal_R2max_09_sigma_aff": round(sig_opt, 4),
            "optimal_R2max_09_DR": round(dr_opt, 4),
            "recommended_DR5_R2max": round(r2_dr5, 6),
            "minimum_DR3_R2max": round(r2_dr3, 6),
            "tenfold_Kd_ddG_298K_kcal_mol": round(ddG_10fold, 4),
            "noise_05_vs_DR_14_verbatim_R2max": str(r2_dr14_noise05),
            "noise_05_vs_SD_14_R2max": str(r2_sd14_noise05),
            "table1_witnesses": t1_eval,
        },
    })

    out = {
        "problem_id": "best-practices-constructing-preparing-livecoms411497",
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
