#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: AlphaFold-Metainference Structural Ensemble Prediction
Problem ID: alphafold-prediction-structural-ensemb-41467025565729
Source: Brotzakis ZF, Zhang S, Murtada MH, Vendruscolo M (2025),
        Nature Communications 16:1632 (PMC11829000, DOI 10.1038/s41467-025-56572-9).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    # 1. Methods Eqs. (1)-(2): 64-bin AlphaFold distogram geometry & sharp Popoviciu bound
    d_min = sp.Rational(69, 32)       # 2.15625 A
    d_max = sp.Rational(699, 32)      # 21.84375 A
    bin_width = sp.Rational(5, 16)    # 0.3125 A
    bins = [d_min + b * bin_width for b in range(64)]
    assert bins[0] == d_min == sp.Rational(215625, 100000)
    assert bins[63] == d_max == sp.Rational(2184375, 100000)

    midpoint = (d_min + d_max) / 2
    assert midpoint == 12
    popoviciu_var_max = (d_max - d_min) ** 2 / 4
    popoviciu_std_max = (d_max - d_min) / 2
    assert popoviciu_var_max == sp.Rational(99225, 1024)
    assert popoviciu_std_max == sp.Rational(315, 32)

    # Extremal two-point boundary distogram attaining exact Popoviciu ceiling
    p_ext = [sp.Rational(1, 2) if b in (0, 63) else sp.Integer(0) for b in range(64)]
    assert sum(p_ext) == 1
    mean_ext = sum(d * p for d, p in zip(bins, p_ext))
    var_ext = sum((d - mean_ext) ** 2 * p for d, p in zip(bins, p_ext))
    assert mean_ext == 12
    assert var_ext == popoviciu_var_max
    assert sp.sqrt(var_ext) == popoviciu_std_max

    # Uniform 64-bin distogram check (strictly below Popoviciu ceiling)
    p_unif = [sp.Rational(1, 64)] * 64
    mean_unif = sum(d * p for d, p in zip(bins, p_unif))
    var_unif = sum((d - mean_unif) ** 2 * p for d, p in zip(bins, p_unif))
    assert mean_unif == 12
    assert var_unif == sp.Rational(34125, 1024)
    assert var_unif < popoviciu_var_max

    # 2. Methods Eqs. (4)-(5): Gaussian Metainference likelihood, -k_B T log p bridge & convexity
    kBT, r, r1, r2, t = sp.symbols("kBT r r1 r2 t", real=True)
    kBT_pos = sp.Symbol("kBT", positive=True)
    sB = sp.Symbol("sB", positive=True)
    sSEM = sp.Symbol("sSEM", positive=True)
    v = sB ** 2 + sSEM ** 2

    like = (1 / (sp.sqrt(2 * sp.pi) * sp.sqrt(v))) * sp.exp(-sp.Rational(1, 2) * r ** 2 / v)
    nll = sp.expand_log(-kBT_pos * sp.log(like), force=True)
    expected_nll = (kBT_pos / 2) * r ** 2 / v + (kBT_pos / 2) * sp.log(2 * sp.pi * v)
    assert sp.simplify(sp.expand_log(nll - expected_nll, force=True)) == 0

    E_res = (kBT_pos / 2) * r ** 2 / v
    d1_E = sp.diff(E_res, r)
    d2_E = sp.diff(E_res, r, 2)
    assert sp.simplify(d1_E - kBT_pos * r / v) == 0
    assert sp.simplify(d2_E - kBT_pos / v) == 0

    # Exact Jensen strict-convexity defect identity
    E_conv = (kBT_pos / 2) * (t * r1 + (1 - t) * r2) ** 2 / v
    E_lin = t * ((kBT_pos / 2) * r1 ** 2 / v) + (1 - t) * ((kBT_pos / 2) * r2 ** 2 / v)
    jensen_defect = sp.simplify(E_lin - E_conv)
    assert sp.simplify(jensen_defect - (kBT_pos / (2 * v)) * t * (1 - t) * (r1 - r2) ** 2) == 0

    # 3. Erratum in printed Eq. (6) vs sign-corrected scale-Jeffreys energy
    e_printed = r ** 2 / (2 * v) - sp.log(sB) + sp.Rational(1, 2) * sp.log(v)
    de_printed = sp.factor(sp.diff(e_printed, sB))
    expected_de_printed = -(r ** 2 * sB ** 2 + sSEM ** 2 * (sB ** 2 + sSEM ** 2)) / (sB * v ** 2)
    assert sp.simplify(de_printed - expected_de_printed) == 0

    # Explicit counterexample inside the paper's Gibbs sampling box [0.0001, 10]
    val_sB1 = e_printed.subs({r: 2, sB: 1, sSEM: 1})
    val_sB10 = e_printed.subs({r: 2, sB: 10, sSEM: 1})
    assert sp.simplify(val_sB1 - (1 + sp.Rational(1, 2) * sp.log(2))) == 0
    assert sp.simplify(val_sB10 - (sp.Rational(2, 101) + sp.Rational(1, 2) * sp.log(sp.Rational(101, 100)))) == 0
    assert float(val_sB1.evalf()) > 1.34
    assert float(val_sB10.evalf()) < 0.025
    assert float(val_sB10.evalf()) < float(val_sB1.evalf())

    # Sign-corrected Eq. (6) (+log sB from Jeffreys prior p(sB) proportional to 1/sB)
    e_scale = r ** 2 / (2 * v) + sp.log(sB) + sp.Rational(1, 2) * sp.log(v)
    de_scale = sp.factor(sp.diff(e_scale, sB))
    expected_de_scale = (2 * sB ** 4 + (3 * sSEM ** 2 - r ** 2) * sB ** 2 + sSEM ** 4) / (sB * v ** 2)
    assert sp.simplify(de_scale - expected_de_scale) == 0
    # Zero-SEM exact optimum: sB* = |r| / sqrt(2)
    de_scale_zero_sem = sp.simplify(de_scale.subs(sSEM, 0))
    assert sp.simplify(de_scale_zero_sem.subs(sB, sp.Abs(r) / sp.sqrt(2))) == 0

    # 4. Exact two-regime variance-pooling tradeoff between sigma_B^2 and sigma_SEM^2
    c = sp.Symbol("c", positive=True)
    e_pooled = r ** 2 / (2 * v) + c * sp.log(v)
    de_pooled = sp.factor(sp.diff(e_pooled, sB))
    assert sp.simplify(de_pooled - sB * (2 * c * v - r ** 2) / v ** 2) == 0

    # Stationary point in data-dominated regime r^2 > 2 c sSEM^2: (sB*)^2 = r^2/(2c) - sSEM^2
    sB_star_sq = r ** 2 / (2 * c) - sSEM ** 2
    assert sp.simplify(de_pooled.subs(sB ** 2, sB_star_sq)) == 0
    d2e_pooled = sp.simplify(sp.diff(e_pooled, sB, 2))
    d2_at_star = sp.simplify(d2e_pooled.subs(sB ** 2, sB_star_sq))
    assert sp.simplify(d2_at_star - 16 * c ** 3 * (r ** 2 / (2 * c) - sSEM ** 2) / r ** 4) == 0

    # Concrete pooling checks inside [0.0001, 10] for r = 2, sSEM = 1
    # c = 1/2 (Eq. 4 Gaussian NLL): (sB*)^2 = 4 - 1 = 3
    assert sB_star_sq.subs({c: sp.Rational(1, 2), r: 2, sSEM: 1}) == 3
    # c = 1 (PLUMED MGAUSS Jeffreys prior on pooled sigma): (sB*)^2 = 2 - 1 = 1
    assert sB_star_sq.subs({c: 1, r: 2, sSEM: 1}) == 1
    # SEM-dominated regime at r = 1, sSEM = 1, c = 1: derivative > 0 for all sB > 0
    de_sat = sp.simplify(de_pooled.subs({c: 1, r: 1, sSEM: 1}))
    assert sp.simplify(de_sat - sB * (2 * sB ** 2 + 1) / (sB ** 2 + 1) ** 2) == 0

    # 5. Methods Eq. (7): KL divergence Gibbs inequality & published SAXS D_KL audit
    p1, q1 = sp.symbols("p1 q1", positive=True)
    # 2-bin simplex check: D_KL((p1, 1-p1) || (q1, 1-q1)) vanishes at q1 = p1 with positive curvature
    dkl_2 = p1 * sp.log(p1 / q1) + (1 - p1) * sp.log((1 - p1) / (1 - q1))
    assert sp.simplify(dkl_2.subs(q1, p1)) == 0
    assert sp.simplify(sp.diff(dkl_2, q1).subs(q1, p1)) == 0
    d2_dkl = sp.simplify(sp.diff(dkl_2, q1, 2).subs(q1, p1))
    assert sp.simplify(d2_dkl - 1 / (p1 * (1 - p1))) == 0

    # Published SAXS D_KL reductions (Results, Figs. 3-6)
    saxs_benchmarks = {
        "TDP-43": (sp.Rational(582, 1000), sp.Rational(18, 1000)),
        "ataxin-3": (sp.Rational(653, 1000), sp.Rational(20, 1000)),
        "human_prion": (sp.Rational(100, 1000), sp.Rational(53, 1000)),
    }
    reductions = {}
    for name, (d_af, d_afmi) in saxs_benchmarks.items():
        assert d_afmi < d_af
        reductions[name] = round(float((d_af - d_afmi) / d_af) * 100.0, 2)

    payload = {
        "problem_id": "alphafold-prediction-structural-ensemb-41467025565729",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "distogram_64bin_popoviciu",
                "d_min_A": "69/32",
                "d_max_A": "699/32",
                "bin_width_A": "5/16",
                "popoviciu_var_max_A2": "99225/1024",
                "popoviciu_std_max_A": "315/32",
                "uniform_var_A2": "34125/1024",
                "ok": True,
            },
            {
                "name": "gaussian_likelihood_energy_bridge_and_convexity",
                "nll_bridge_residual": 0,
                "jensen_defect_residual": 0,
                "stiffness_formula": "kBT/(sB^2 + sSEM^2)",
                "ok": True,
            },
            {
                "name": "printed_eq6_sign_erratum_counterexample",
                "erratum_found": True,
                "printed_e_at_r2_sB1_sSEM1": round(float(val_sB1.evalf()), 6),
                "printed_e_at_r2_sB10_sSEM1": round(float(val_sB10.evalf()), 6),
                "strictly_decreasing_for_all_positive_sB": True,
                "corrected_scale_jeffreys_zero_sem_opt": "|r|/sqrt(2)",
                "ok": True,
            },
            {
                "name": "variance_pooling_tradeoff",
                "nll_c_half_opt_sB_sq_at_r2_sSEM1": 3,
                "plumed_mgauss_c1_opt_sB_sq_at_r2_sSEM1": 1,
                "sem_dominated_boundary_opt": 0,
                "ok": True,
            },
            {
                "name": "saxs_kl_divergence_and_paper_benchmarks",
                "gibbs_curvature_at_equal": "1/(p1*(1 - p1))",
                "dkl_reduction_pct": reductions,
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
