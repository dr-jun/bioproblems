#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Esaxerenone Phase I Non-Compartmental PK/PD
Problem ID: single-multiple-dose-escalation-101111bcp13616
Source: Kato M, Furuie H, Shimizu T, Miyazaki A, Kobayashi F, Ishizuka H (2018),
        Br. J. Clin. Pharmacol. 84(8):1821-1829 (PMC6046505, DOI 10.1111/bcp.13616).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    # 1. Exact symbolic NCA identities: t_{1/2}, CL/F, V_z/F, mass balance, scaling invariance
    D, auc, lam, tau, k = sp.symbols("D auc lam tau k", positive=True)
    t_half = sp.log(2) / lam
    cl_f = D / auc
    vz_f = cl_f / lam

    assert sp.simplify(sp.log(2) / t_half - lam) == 0
    assert sp.simplify(sp.diff(t_half, lam) - (-sp.log(2) / lam**2)) == 0
    assert sp.simplify(vz_f - cl_f * t_half / sp.log(2)) == 0
    assert sp.simplify(vz_f * lam * auc - D) == 0
    assert sp.simplify((k * D) / (k * auc) - cl_f) == 0
    assert sp.simplify(((k * D) / (k * auc)) / lam - vz_f) == 0

    # 2. Table 1 cohort Cauchy-Schwarz audit for V_z/F = (CL_ss/F) * t_{1/2} / ln(2)
    #    and formal erratum proof for the 50 mg Day 10 cohort (n = 8)
    # Table 1 Day 10: (dose_mg, n, cl_mean, cl_tol, cl_sd, cl_sd_tol, t_mean, t_tol, t_sd, t_sd_tol, vz_rep)
    cohorts = [
        (10, 7, sp.Rational(441, 100), sp.Rational(5, 1000), sp.Rational(90, 100), sp.Rational(5, 1000),
                sp.Rational(251, 10), sp.Rational(5, 100), sp.Rational(54, 10), sp.Rational(5, 100), sp.Rational(1546, 10)),
        (20, 8, sp.Rational(399, 100), sp.Rational(5, 1000), sp.Rational(87, 100), sp.Rational(5, 1000),
                sp.Rational(242, 10), sp.Rational(5, 100), sp.Rational(63, 10), sp.Rational(5, 100), sp.Rational(1365, 10)),
        (50, 8, sp.Rational(481, 100), sp.Rational(5, 1000), sp.Rational(58, 100), sp.Rational(5, 1000),
                sp.Rational(224, 10), sp.Rational(5, 100), sp.Rational(25, 10), sp.Rational(5, 100), sp.Rational(2836, 10)),
        (100, 7, sp.Rational(521, 100), sp.Rational(5, 1000), sp.Rational(12, 10), sp.Rational(5, 100),
                 sp.Rational(223, 10), sp.Rational(5, 100), sp.Rational(44, 10), sp.Rational(5, 100), sp.Rational(1683, 10)),
    ]
    cohort_audit = {}
    for dose_mg, n_subj, cl_m, cl_t, cl_s, cl_st, t_m, t_t, t_s, t_st, vz_rep in cohorts:
        fac = sp.Rational(n_subj - 1, n_subj)
        nom = float((cl_m * t_m / sp.log(2)).evalf(12))
        lo_exact = float(((cl_m * t_m - fac * cl_s * t_s) / sp.log(2)).evalf(12))
        hi_exact = float(((cl_m * t_m + fac * cl_s * t_s) / sp.log(2)).evalf(12))
        lo_round = float((((cl_m - cl_t) * (t_m - t_t) - (cl_s + cl_st) * (t_s + t_st)) / sp.log(2)).evalf(12))
        hi_round = float((((cl_m + cl_t) * (t_m + t_t) + (cl_s + cl_st) * (t_s + t_st)) / sp.log(2)).evalf(12))
        in_exact = lo_exact <= float(vz_rep) <= hi_exact
        in_round = lo_round <= float(vz_rep) <= hi_round
        if dose_mg in (10, 20, 100):
            assert in_exact and in_round
        else:
            # 50 mg erratum: Table 1 prints 283.6 L (Abstract: 283.7 L), impossible under CS envelope
            assert not in_exact and not in_round
            assert 152.0 < lo_round < hi_round < 159.0 < float(vz_rep)
        cohort_audit[f"{dose_mg}mg"] = {
            "nominal_Vz_L": round(nom, 2),
            "exact_CS_interval_L": [round(lo_exact, 2), round(hi_exact, 2)],
            "rounding_CS_interval_L": [round(lo_round, 2), round(hi_round, 2)],
            "reported_Table1_Vz_L": float(vz_rep),
            "consistent": in_round,
        }

    # 3. Steady-state accumulation ratio R_ac = 1 / (1 - exp(-lam * tau)), calculus & published regime
    r_ac = 1 / (1 - sp.exp(-lam * tau))
    assert sp.simplify(r_ac - (1 + sp.exp(-lam * tau) * r_ac)) == 0
    dr_dlam = sp.diff(r_ac, lam)
    expected_dr = -tau * sp.exp(-lam * tau) / (1 - sp.exp(-lam * tau)) ** 2
    assert sp.simplify(sp.together(dr_dlam - expected_dr)) == 0
    assert sp.simplify(r_ac.subs(lam, sp.log(2) / tau) - 2) == 0

    # Published single-dose t_{1/2} in [18.7, 22.9] h with once-daily tau = 24 h
    r_ac_187 = float(r_ac.subs({lam: sp.log(2) / sp.Rational(187, 10), tau: 24}).evalf(12))
    r_ac_229 = float(r_ac.subs({lam: sp.log(2) / sp.Rational(229, 10), tau: 24}).evalf(12))
    assert 1.36 < r_ac_187 < r_ac_229 < 1.98

    # Steady-state attainment by end of Day 4 (4 intervals = 96 h) and Day 10 (9 intervals = 216 h)
    # Worst case (longest half-life) across single & multiple-dose ranges: t_{1/2} = 25.1 h
    fss_day4_min = float((1 - sp.exp(-(sp.log(2) / sp.Rational(251, 10)) * 96)).evalf(12))
    fss_day10_min = float((1 - sp.exp(-(sp.log(2) / sp.Rational(251, 10)) * 216)).evalf(12))
    assert fss_day4_min > 0.90
    assert fss_day10_min > 0.99

    # 4. Power-model dose proportionality Y = alpha * D^beta & Table 1 Day 10 OLS audit
    alpha = sp.Symbol("alpha", positive=True)
    beta = sp.Symbol("beta", real=True)
    Y = alpha * D**beta
    assert sp.simplify(sp.expand_log(sp.log(Y), force=True) - (sp.log(alpha) + beta * sp.log(D))) == 0
    assert sp.simplify(D * sp.diff(Y, D) / Y - beta) == 0
    assert sp.simplify((D / Y).subs(beta, 1) - 1 / alpha) == 0

    # Gough-Smith [0.80, 1.25] equivalence interval for 10-fold escalation (10 -> 100 mg)
    gs_lo = float((1 + sp.log(sp.Rational(4, 5)) / sp.log(10)).evalf(12))
    gs_hi = float((1 + sp.log(sp.Rational(5, 4)) / sp.log(10)).evalf(12))
    assert abs(gs_lo - 0.90309) < 1e-4 and abs(gs_hi - 1.09691) < 1e-4

    # Exact log-log OLS on Table 1 Day 10 arithmetic means: doses [10, 20, 50, 100] mg
    doses = [sp.Integer(10), sp.Integer(20), sp.Integer(50), sp.Integer(100)]
    auc10 = [sp.Integer(2353), sp.Integer(5224), sp.Integer(10520), sp.Integer(20170)]
    cmax10 = [sp.Rational(1744, 10), sp.Rational(3934, 10), sp.Rational(7448, 10), sp.Integer(1416)]

    def log_ols(xs, ys):
        lx = [sp.log(v) for v in xs]
        ly = [sp.log(v) for v in ys]
        mx = sum(lx) / len(lx)
        my = sum(ly) / len(ly)
        sxx = sum((a - mx) ** 2 for a in lx)
        sxy = sum((a - mx) * (b - my) for a, b in zip(lx, ly))
        syy = sum((b - my) ** 2 for b in ly)
        b_hat = float((sxy / sxx).evalf(12))
        r2 = float((sxy**2 / (sxx * syy)).evalf(12))
        return b_hat, r2

    beta_auc10, r2_auc10 = log_ols(doses, auc10)
    beta_cmax10, r2_cmax10 = log_ols(doses, cmax10)
    assert gs_lo < beta_auc10 < gs_hi
    assert r2_auc10 > 0.99 and r2_cmax10 > 0.99

    # 5. Table 1 Jensen clearance inequality E[D/AUC] >= D/E[AUC] & observed R_obs cross-check
    auc1 = [1722, 2651, 6294, 11300]
    auc10_f = [2353, 5224, 10520, 20170]
    cl_rep = [4.41, 3.99, 4.81, 5.21]
    robs_rep = [1.36, 1.98, 1.71, 1.82]
    dose_f = [10, 20, 50, 100]
    jensen_margins = []
    for d_val, a1, a10, cl_val, r_val in zip(dose_f, auc1, auc10_f, cl_rep, robs_rep):
        # D [mg] = D * 1000 [(ng/mL)*L]; CL/F [L/h] = D*1000 / AUC [ng*h/mL]
        cl_jensen_lb = (d_val * 1000.0) / a10
        assert cl_val >= cl_jensen_lb
        jensen_margins.append({
            "dose_mg": d_val,
            "CL_reported_L_per_h": cl_val,
            "D_over_mean_AUC_L_per_h": round(cl_jensen_lb, 3),
            "R_obs_reported": r_val,
            "mean_AUC10_over_AUC1": round(a10 / a1, 3),
        })

    payload = {
        "problem_id": "single-multiple-dose-escalation-101111bcp13616",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "nca_identities_and_derivatives",
                "t_half_dual_residual": 0,
                "mass_balance_residual": 0,
                "scaling_invariance_residual": 0,
                "ok": True,
            },
            {
                "name": "table1_cohort_cauchy_schwarz_erratum_audit",
                "erratum_detected": True,
                "erratum_cohort": "50mg Day 10 (n=8)",
                "abstract_vs_table1_mismatch_L": [283.7, 283.6],
                "cohorts": cohort_audit,
                "ok": True,
            },
            {
                "name": "steady_state_accumulation_calculus_and_regime",
                "doubling_threshold_t_half_eq_tau": 2,
                "R_ac_single_dose_range": [round(r_ac_187, 4), round(r_ac_229, 4)],
                "published_R_obs_range": [1.36, 1.98],
                "min_fss_day4_96h": round(fss_day4_min, 4),
                "min_fss_day10_216h": round(fss_day10_min, 4),
                "ok": True,
            },
            {
                "name": "power_model_dose_proportionality_and_ols",
                "elasticity_exact": "beta",
                "gough_smith_10x_interval": [round(gs_lo, 4), round(gs_hi, 4)],
                "day10_AUC_beta_ols": round(beta_auc10, 4),
                "day10_AUC_R2": round(r2_auc10, 4),
                "day10_Cmax_beta_ols": round(beta_cmax10, 4),
                "day10_Cmax_R2": round(r2_cmax10, 4),
                "ok": True,
            },
            {
                "name": "table1_jensen_clearance_and_robs_audit",
                "all_cohorts_satisfy_jensen": True,
                "cohorts": jensen_margins,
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
