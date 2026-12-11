#!/usr/bin/env python3
"""
Tier L2 Symbolic & Numerical Certificate:
Amyloid and Tau PET Biomarker Staging & Cox Proportional-Hazards Cognitive Progression Model
Problem ID: amyloid-tau-pet-positive-4159102202049x
Source: Ossenkoppele R et al. (2022), Nature Medicine 28:2381-2387 (PMC9671808,
        DOI 10.1038/s41591-022-02049-x).
"""
import hashlib
import json
import math
from pathlib import Path
import sympy as sp


def main() -> None:
    # -------------------------------------------------------------------------
    # Check 1: Cox survival S(t|x) = S0(t)^HR = exp(-HR * H0), cumulative risk
    # F(t|x) = 1 - S0(t)^HR, positive HR sensitivity, median conversion H0_50,
    # and strict ordering across the 4 published AT PET biomarker stages.
    # -------------------------------------------------------------------------
    S0, H0, HR = sp.symbols("S0 H0 HR", positive=True)
    S_cum = sp.exp(-HR * H0)
    S_pow = sp.exp(-H0) ** HR
    assert sp.simplify(S_cum - S_pow) == 0

    F_expr = 1 - S0**HR
    dF_dHR = sp.diff(F_expr, HR)
    assert sp.simplify(dF_dHR - (-S0**HR * sp.log(S0))) == 0

    # Median conversion cumulative hazard H0_50 = ln(2) / HR
    H0_50 = sp.log(2) / HR
    assert sp.simplify(S_cum.subs(H0, H0_50) - sp.Rational(1, 2)) == 0

    # Published MCI HRs (Abstract & Results 1-decimal, Table 2 2-decimal) and dementia HRs (Table 2)
    mci_hr = {
        "A-T-": sp.Rational(1),
        "A+T-": sp.Rational(24, 10),
        "A+T_MTL+": sp.Rational(146, 10),
        "A+T_NEO-T+": sp.Rational(192, 10),
    }
    mci_hr_t2 = {
        "A-T-": sp.Rational(1),
        "A+T-": sp.Rational(243, 100),
        "A+T_MTL+": sp.Rational(1460, 100),
        "A+T_NEO-T+": sp.Rational(1919, 100),
    }
    dem_hr_t2 = {
        "A-T-": sp.Rational(1),
        "A+T-": sp.Rational(158, 100),
        "A+T_MTL+": sp.Rational(622, 100),
        "A+T_NEO-T+": sp.Rational(4126, 100),
    }
    order = ["A-T-", "A+T-", "A+T_MTL+", "A+T_NEO-T+"]
    for table in (mci_hr, mci_hr_t2, dem_hr_t2):
        vals = [table[k] for k in order]
        assert vals[0] < vals[1] < vals[2] < vals[3]

    # Calibrate baseline S0 to observed A-T- MCI progression: 26/781 progressed => S0 = 755/781
    S0_obs = sp.Rational(755, 781)
    assert sp.N(1 - S0_obs) == sp.N(sp.Rational(26, 781))
    mci_cum_risk_at_S0_obs = {
        k: float(sp.N(1 - S0_obs ** mci_hr[k], 12)) for k in order
    }
    assert (
        0.0
        < mci_cum_risk_at_S0_obs["A-T-"]
        < mci_cum_risk_at_S0_obs["A+T-"]
        < mci_cum_risk_at_S0_obs["A+T_MTL+"]
        < mci_cum_risk_at_S0_obs["A+T_NEO-T+"]
        < 1.0
    )
    # 50% conversion cumulative-hazard ratio A+T_MTL+ / A+T_NEO-T+ = 19.2 / 14.6 = 96/73
    h50_ratio = sp.simplify(
        (sp.log(2) / mci_hr["A+T_MTL+"]) / (sp.log(2) / mci_hr["A+T_NEO-T+"])
    )
    assert h50_ratio == sp.Rational(96, 73)

    # -------------------------------------------------------------------------
    # Check 2: Log-hazard linearity and covariate-adjusted reference-group
    # re-anchoring invariance (Fig. 2b/c & 2e/f: A-T- ref -> A+T- ref).
    # -------------------------------------------------------------------------
    h0_sym = sp.Symbol("h0", positive=True)
    bg1, bg2, ba, bs, be, bc = sp.symbols("bg1 bg2 ba bs be bc", real=True)
    age, sex, edu, cohort = sp.symbols("age sex edu cohort", real=True)
    eta_z = ba * age + bs * sex + be * edu + bc * cohort
    haz_g1 = h0_sym * sp.exp(bg1 + eta_z)
    haz_g2 = h0_sym * sp.exp(bg2 + eta_z)
    assert sp.simplify(sp.expand_log(sp.log(haz_g1), force=True) - (sp.log(h0_sym) + bg1 + eta_z)) == 0
    assert sp.simplify(haz_g2 / haz_g1 - sp.exp(bg2 - bg1)) == 0

    # Check paper's dual-reference MCI HR ratios against A+T- (Table 2 -> Fig. 2c)
    ratio_mtl_vs_apos = mci_hr_t2["A+T_MTL+"] / mci_hr_t2["A+T-"]
    ratio_neot_vs_apos = mci_hr_t2["A+T_NEO-T+"] / mci_hr_t2["A+T-"]
    assert ratio_mtl_vs_apos == sp.Rational(1460, 243)
    assert ratio_neot_vs_apos == sp.Rational(1919, 243)
    assert abs(float(ratio_mtl_vs_apos) - 6.0) < 0.02
    assert abs(float(ratio_neot_vs_apos) - 7.9) < 0.02

    # -------------------------------------------------------------------------
    # Check 3: Wald 95% CI positivity, exact geometric-mean symmetry, full
    # audit of all 27 Cox CIs in Results & Table 2, and Table 2 erratum proof.
    # -------------------------------------------------------------------------
    beta_hat = sp.Symbol("beta_hat", real=True)
    se, z = sp.symbols("se z", positive=True)
    ci_L = sp.exp(beta_hat - z * se)
    ci_U = sp.exp(beta_hat + z * se)
    hr_sym = sp.exp(beta_hat)
    assert sp.simplify(ci_L * ci_U - hr_sym**2) == 0
    assert sp.simplify(sp.sqrt(ci_L * ci_U) - hr_sym) == 0
    assert sp.simplify((sp.log(ci_L) + sp.log(ci_U)) / 2 - beta_hat) == 0

    # Audit all 27 published Cox HRs and 95% CIs from Results & Table 2
    published_cis = [
        ("MCI_All_A+T-_vs_A-T-", 2.43, 1.38, 4.26),
        ("MCI_All_A+TMTL+_vs_A-T-", 14.60, 8.06, 26.41),
        ("MCI_All_A+TNEOT+_vs_A-T-", 19.19, 10.93, 33.71),
        ("MCI_All_A+TMTL+_vs_A+T-", 6.0, 3.4, 10.6),
        ("MCI_All_A+TNEOT+_vs_A+T-", 7.9, 4.7, 13.5),
        ("MCI_50-69_A+T-", 0.94, 0.25, 3.59),
        ("MCI_50-69_A+TMTL+", 17.19, 5.98, 49.42),
        ("MCI_50-69_A+TNEOT+", 17.21, 4.54, 65.19),
        ("MCI_70-79_A+T-", 2.93, 1.16, 7.39),
        ("MCI_70-79_A+TMTL+", 21.94, 8.51, 56.56),
        ("MCI_70-79_A+TNEOT+", 26.07, 10.79, 62.99),
        ("MCI_80+_A+T-", 2.41, 0.90, 6.42),
        ("MCI_80+_A+TMTL+", 5.14, 1.39, 18.94),
        ("MCI_80+_A+TNEOT+", 11.28, 3.91, 32.57),
        ("Dem_All_A+T-_vs_A-T-", 1.58, 0.46, 5.41),
        ("Dem_All_A+TMTL+_vs_A-T-", 6.22, 1.44, 26.79),
        ("Dem_All_A+TNEOT+_vs_A-T-", 41.26, 16.70, 101.93),
        ("Dem_All_A+TMTL+_vs_A+T-", 3.8, 0.9, 16.2),
        ("Dem_All_A+TNEOT+_vs_A+T-", 26.7, 10.4, 68.1),
        ("Dem_50-69_A+T-", 2.50, 0.27, 23.00),
        ("Dem_50-69_A+TMTL+", 18.09, 1.99, 165.0),
        ("Dem_50-69_A+TNEOT+", 28.17, 4.47, 177.0),
        ("Dem_70-79_A+T-", 1.33, 0.16, 10.84),
        ("Dem_70-79_A+TNEOT+", 47.62, 9.55, 237.0),
        ("Dem_80+_A+T-", 0.90, 0.50, 15.98),  # Table 2 erratum: 0.50 should be 0.05
        ("Dem_80+_A+TMTL+", 6.26, 0.34, 116.0),
        ("Dem_80+_A+TNEOT+", 27.69, 2.49, 307.56),
    ]
    anomalies = []
    max_non_anomalous_rel_err = 0.0
    for label, hr_v, lo_v, hi_v in published_cis:
        gm = math.sqrt(lo_v * hi_v)
        rel_err = abs(gm - hr_v) / hr_v
        if rel_err > 0.02:
            anomalies.append((label, hr_v, lo_v, hi_v, gm, rel_err))
        else:
            max_non_anomalous_rel_err = max(max_non_anomalous_rel_err, rel_err)

    assert len(anomalies) == 1 and anomalies[0][0] == "Dem_80+_A+T-"
    assert max_non_anomalous_rel_err < 0.01

    # Exact rational audit of the Table 2 erratum (80+ years, all-cause dementia, A+T-)
    hr_err = sp.Rational(90, 100)
    lo_printed = sp.Rational(50, 100)
    hi_printed = sp.Rational(1598, 100)
    lo_exact_corr = hr_err**2 / hi_printed
    assert lo_exact_corr == sp.Rational(81, 1598)
    assert sp.Rational(50, 1000) < lo_exact_corr < sp.Rational(51, 1000)
    # Worst-case +-0.005 rounding impossibility check
    assert sp.Rational(495, 1000) * sp.Rational(15975, 1000) > 9 * sp.Rational(905, 1000) ** 2
    # Check two-sided Wald P-value with corrected L = 81/1598 matches published P = 0.94
    z95 = 1.959963984540054
    se_corr = math.log(15.98 / 0.90) / z95
    z_stat_corr = math.log(0.90) / se_corr
    p_val_corr = math.erfc(abs(z_stat_corr) / math.sqrt(2.0))
    assert abs(p_val_corr - 0.94) < 0.005

    # -------------------------------------------------------------------------
    # Check 4: Competing-risk CIF exact symbolic integration, conservation,
    # integration-by-parts identity, positive hazard derivative, and clinical
    # 3.5-year competing-mortality risk bounds across the 4 AT PET stages.
    # -------------------------------------------------------------------------
    h1, h2, t, u = sp.symbols("h1 h2 t u", positive=True)
    cif1_int = sp.integrate(sp.exp(-(h1 + h2) * u) * h1, (u, 0, t))
    cif2_int = sp.integrate(sp.exp(-(h1 + h2) * u) * h2, (u, 0, t))
    cif1_closed = (h1 / (h1 + h2)) * (1 - sp.exp(-(h1 + h2) * t))
    cif2_closed = (h2 / (h1 + h2)) * (1 - sp.exp(-(h1 + h2) * t))
    assert sp.simplify(cif1_int - cif1_closed) == 0
    assert sp.simplify(cif2_int - cif2_closed) == 0
    assert sp.simplify(cif1_closed + cif2_closed + sp.exp(-(h1 + h2) * t) - 1) == 0

    # Integration-by-parts decomposition
    ibp_rhs = sp.exp(-h2 * t) * (1 - sp.exp(-h1 * t)) + sp.integrate(
        (1 - sp.exp(-h1 * u)) * sp.exp(-h2 * u) * h2, (u, 0, t)
    )
    assert sp.simplify(cif1_closed - ibp_rhs) == 0

    # Exact partial derivative w.r.t. h1 is strictly positive for h1, h2, t > 0
    dcif1_dh1 = sp.simplify(sp.diff(cif1_closed, h1))
    expected_dcif1 = (h2 / (h1 + h2) ** 2) * (1 - sp.exp(-(h1 + h2) * t)) + (
        h1 / (h1 + h2)
    ) * t * sp.exp(-(h1 + h2) * t)
    assert sp.simplify(dcif1_dh1 - expected_dcif1) == 0

    # Quantitative competing-risk evaluation at mean study follow-up t = 41.8/12 = 3.4833 yr
    # Baseline progression rate h0 calibrated to observed A-T- conversion 26/781 over t_mean
    t_mean = 41.8 / 12.0
    h0_mci = -math.log(755.0 / 781.0) / t_mean
    h2_elderly = 0.05  # 5%/yr competing death rate (typical age ~76 cohort)
    stage_competing = {}
    prev_cif = -1.0
    for stage in order:
        hr_f = float(mci_hr[stage])
        h1_f = h0_mci * hr_f
        f_naive = 1.0 - math.exp(-h1_f * t_mean)
        s_death = math.exp(-h2_elderly * t_mean)
        cif1_f = (h1_f / (h1_f + h2_elderly)) * (1.0 - math.exp(-(h1_f + h2_elderly) * t_mean))
        ceil_f = h1_f / (h1_f + h2_elderly)
        assert s_death * f_naive < cif1_f < f_naive < 1.0
        assert cif1_f < ceil_f < 1.0
        assert cif1_f > prev_cif
        prev_cif = cif1_f
        stage_competing[stage] = {
            "HR": hr_f,
            "naive_cox_risk": round(f_naive, 4),
            "lower_sandwich": round(s_death * f_naive, 4),
            "true_cif1": round(cif1_f, 4),
            "lifetime_ceiling": round(ceil_f, 4),
            "relative_overestimation_pct": round(100.0 * (f_naive - cif1_f) / cif1_f, 2),
        }

    # -------------------------------------------------------------------------
    # Check 5: Secondary Table 1 proportion audit (transposed A-T- / A+T- %)
    # -------------------------------------------------------------------------
    p_aneg_exact = sp.Rational(26, 781)
    p_apos_exact = sp.Rational(26, 292)
    assert abs(float(100 * p_aneg_exact) - 3.3) < 0.05
    assert abs(float(100 * p_apos_exact) - 8.9) < 0.05
    assert p_aneg_exact < p_apos_exact

    payload = {
        "problem_id": "amyloid-tau-pet-positive-4159102202049x",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "cox_survival_risk_ordering_and_sensitivity",
                "baseline_S0_obs": "755/781",
                "mci_cum_risk_at_S0_obs": {k: round(v, 5) for k, v in mci_cum_risk_at_S0_obs.items()},
                "median_H0_ratio_MTL_to_NEOT": "96/73",
                "ok": True,
            },
            {
                "name": "log_hazard_linearity_and_reference_invariance",
                "mci_ratio_AposTMTL_vs_AposTneg": "1460/243",
                "mci_ratio_AposTNEOT_vs_AposTneg": "1919/243",
                "ok": True,
            },
            {
                "name": "wald_ci_geometric_symmetry_and_table2_erratum",
                "audited_intervals": len(published_cis),
                "non_anomalous_max_rel_err": round(max_non_anomalous_rel_err, 5),
                "erratum_entry": "Table 2 (80+ years, all-cause dementia, A+T-): HR=0.90, printed CI=(0.50, 15.98)",
                "corrected_lower_exact": "81/1598",
                "corrected_lower_decimal": round(float(lo_exact_corr), 5),
                "corrected_two_sided_P": round(p_val_corr, 4),
                "ok": True,
            },
            {
                "name": "competing_risk_cif_symbolic_identities_and_bounds",
                "follow_up_years": round(t_mean, 4),
                "competing_mortality_rate_per_yr": h2_elderly,
                "stage_competing_bounds": stage_competing,
                "ok": True,
            },
            {
                "name": "table1_mci_proportion_transposition_audit",
                "AnegTneg_exact": "26/781",
                "AposTneg_exact": "26/292",
                "note": "Table 1 prints 8.9% for A-T- and 3.3% for A+T-, transposed relative to Results text (3.3% and 8.9%).",
                "ok": True,
            },
        ],
    }
    raw = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()

    out = Path(__file__).parent / "certificate.json"
    out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"OK {payload['problem_id']} sha256={payload['sha256'][:16]}")


if __name__ == "__main__":
    main()
