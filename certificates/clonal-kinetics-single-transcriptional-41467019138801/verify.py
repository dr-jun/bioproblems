#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: CD19 CAR-T Clonal Kinetics & TCRB Repertoire Diversity
Problem ID: clonal-kinetics-single-transcriptional-41467019138801
Source: Sheih A, Voillet V, Hanafi L-A, et al. (2020),
        Clonal kinetics and single-cell transcriptional profiling of CAR-T cells in patients
        undergoing CD19 CAR-T immunotherapy, Nature Communications 11:219 (PMC6954177).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    # 1. Shannon entropy bounds, uniform maximum, and strict concavity
    M = sp.Symbol("M", positive=True)
    p_sym = sp.Symbol("p", positive=True)
    H_uniform = sp.simplify(-M * (1 / M) * sp.log(1 / M))
    assert sp.simplify(H_uniform - sp.log(M)) == 0
    C_uniform = sp.simplify(1 - H_uniform / sp.log(M))
    assert C_uniform == 0
    d2_entropy_term = sp.diff(-p_sym * sp.log(p_sym), p_sym, 2)
    assert sp.simplify(d2_entropy_term + 1 / p_sym) == 0

    # 2. Normalized clonality along dominant-clone family & Sheih et al. patient dominance data
    q = sp.Symbol("q", positive=True)
    H_dom = -q * sp.log(q) - (1 - q) * sp.log((1 - q) / (M - 1))
    C_dom = 1 - H_dom / sp.log(M)
    dC_dq = sp.simplify(sp.diff(C_dom, q))
    expected_dC = sp.log(((M - 1) * q) / (1 - q)) / sp.log(M)
    # Check derivative identity by taking exponential of log difference
    assert sp.simplify(sp.expand_log(dC_dq * sp.log(M) - expected_dC * sp.log(M), force=True)) == 0

    # Concrete M = 10 top-clonotype comparison (Results Fig. 1d & integration-site section):
    # Uniform q = 1/10, NHL-2 dominant TCRB = 16.8%, ALL-2 dominant TCRB = 46.0%
    C_unif_10 = float(C_dom.subs({M: 10, q: sp.Rational(1, 10)}).evalf())
    C_nhl2 = float(C_dom.subs({M: 10, q: sp.Rational(168, 1000)}).evalf())
    C_all2 = float(C_dom.subs({M: 10, q: sp.Rational(46, 100)}).evalf())
    assert abs(C_unif_10) < 1e-12
    assert 0.0 < C_nhl2 < C_all2 < 1.0
    # TCRB dominant clonotype vs top integration site frequency ratios (ALL-2: 46.0% vs 2.75%; NHL-2: 16.8% vs 5.2%)
    all2_tcr_isa_ratio = sp.Rational(4600, 275)
    nhl2_tcr_isa_ratio = sp.Rational(168, 52)
    assert all2_tcr_isa_ratio == sp.Rational(184, 11)
    assert nhl2_tcr_isa_ratio == sp.Rational(42, 13)

    # 3. Pairwise clonal-dominance mass transfer derivative and concavity
    pa, pb, t_shift = sp.symbols("pa pb t_shift", positive=True)
    g = -(pa + t_shift) * sp.log(pa + t_shift) - (pb - t_shift) * sp.log(pb - t_shift)
    dg = sp.simplify(sp.diff(g, t_shift))
    expected_dg = sp.log(pb - t_shift) - sp.log(pa + t_shift)
    assert sp.simplify(dg - expected_dg) == 0
    d2g = sp.simplify(sp.diff(g, t_shift, 2))
    assert sp.simplify(d2g + 1 / (pa + t_shift) + 1 / (pb - t_shift)) == 0

    # 4. Two-clone differential exponential expansion ratio, ODE, overtaking time & shift invariance
    N10, N20 = sp.symbols("N10 N20", positive=True)
    r1, r2, c, t = sp.symbols("r1 r2 c t", real=True)
    N1 = N10 * sp.exp(r1 * t)
    N2 = N20 * sp.exp(r2 * t)
    R = sp.simplify(N1 / N2)
    assert sp.simplify(R - (N10 / N20) * sp.exp((r1 - r2) * t)) == 0
    assert sp.simplify(sp.diff(R, t) - (r1 - r2) * R) == 0

    t_star = sp.log(N20 / N10) / (r1 - r2)
    assert sp.simplify(R.subs(t, t_star) - 1) == 0

    f1 = N1 / (N1 + N2)
    assert sp.simplify(sp.diff(f1, t) - (r1 - r2) * f1 * (1 - f1)) == 0

    # Common growth-rate shift invariance: r_i -> r_i + c
    R_shifted = (N10 * sp.exp((r1 + c) * t)) / (N20 * sp.exp((r2 + c) * t))
    f1_shifted = (N10 * sp.exp((r1 + c) * t)) / (N10 * sp.exp((r1 + c) * t) + N20 * sp.exp((r2 + c) * t))
    assert sp.simplify(R_shifted - R) == 0
    assert sp.simplify(f1_shifted - f1) == 0

    # Concrete witness: 10-fold initial IP disadvantage, differential rate 0.2/day -> t* = 5 log 10 ~ 11.51 days
    t_star_val = float(t_star.subs({N10: 1, N20: 10, r1: sp.Rational(3, 10), r2: sp.Rational(1, 10)}).evalf())
    assert 7.0 < t_star_val < 14.0

    # 5. Methods Day-0 blood volume & Table 1 IRF vs DRF persistence fractions
    blood_vol_man_70kg = 70 * sp.Integer(75)
    blood_vol_woman_60kg = 60 * sp.Integer(65)
    assert sp.Rational(52500000, blood_vol_man_70kg) == 10000
    assert sp.Rational(39000000, blood_vol_woman_60kg) == 10000

    # Table 1 exact persistence ratios
    nhl6_irf_late = sp.Rational(29, 29)
    nhl6_drf_late = sp.Rational(15, 67)
    nhl6_drf_vlate = sp.Rational(6, 67)
    nhl7_irf_late = sp.Rational(19, 19)
    nhl7_irf_vlate = sp.Rational(10, 19)
    nhl7_drf_late = sp.Rational(3, 59)
    nhl7_drf_vlate = sp.Rational(2, 59)
    assert nhl6_irf_late > nhl6_drf_late > nhl6_drf_vlate
    assert nhl7_irf_late > nhl7_irf_vlate > nhl7_drf_late > nhl7_drf_vlate
    # Cluster 2+4 enrichment among IRF clones (Results Fig. 7c vs Fig. 6b)
    nhl6_cluster24_enrich = sp.Rational(856, 427)
    nhl7_cluster24_enrich = sp.Rational(846, 271)
    assert nhl6_cluster24_enrich > 2
    assert nhl7_cluster24_enrich > 3

    payload = {
        "problem_id": "clonal-kinetics-single-transcriptional-41467019138801",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "shannon_entropy_uniform_and_concavity",
                "H_uniform": "log(M)",
                "C_uniform": 0,
                "d2_term": "-1/p",
                "ok": True,
            },
            {
                "name": "normalized_clonality_dominant_clone_family",
                "C_uniform_M10": round(C_unif_10, 6),
                "C_nhl2_16_8pct_M10": round(C_nhl2, 6),
                "C_all2_46_0pct_M10": round(C_all2, 6),
                "all2_tcr_to_isa_ratio": "184/11",
                "nhl2_tcr_to_isa_ratio": "42/13",
                "ok": True,
            },
            {
                "name": "pairwise_clonal_transfer_entropy_drop",
                "dg_dt": "log(pb - t_shift) - log(pa + t_shift)",
                "d2g_dt2": "-1/(pa + t_shift) - 1/(pb - t_shift)",
                "ok": True,
            },
            {
                "name": "two_clone_exponential_ratio_ode_and_shift_invariance",
                "ode_residual": 0,
                "logistic_ode_residual": 0,
                "shift_invariance_residuals": [0, 0],
                "crossover_days_10x_dr0_2": round(t_star_val, 4),
                "ok": True,
            },
            {
                "name": "methods_day0_blood_volume_and_table1_irf_persistence",
                "day0_conc_man_70kg_ml": 10000,
                "day0_conc_woman_60kg_ml": 10000,
                "nhl6_irf_vs_drf_late": ["29/29", "15/67"],
                "nhl7_irf_vs_drf_vlate": ["10/19", "2/59"],
                "cluster24_irf_enrichment": [round(float(nhl6_cluster24_enrich), 3), round(float(nhl7_cluster24_enrich), 3)],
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
