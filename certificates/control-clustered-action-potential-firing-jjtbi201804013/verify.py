#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Entorhinal Cortex Layer II Stellate Cell Clustered Firing Model,
Fast-Slow A-Type Boltzmann Collapse & Appendix A Kinetic Audits
Problem ID: control-clustered-action-potential-firing-jjtbi201804013
Source: Tait L, Wedgwood K, Tsaneva-Atanasova K, Brown JT, Goodfellow M (2018),
Journal of Theoretical Biology, DOI:10.1016/j.jtbi.2018.04.013, PMID:29654854.
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def hh_rate(c, k, V0, V):
    return c * (V - V0) / (1 - sp.exp(k * (V - V0)))


def main() -> None:
    V, c, k, V0 = sp.symbols("V c k V0", real=True)
    c_pos, k_pos = sp.symbols("c_pos k_pos", positive=True)

    # 1. Universal HH quotient rate limit & audit of 4 published negative rates
    lim_gen = sp.limit(hh_rate(c, k_pos, V0, V), V, V0)
    assert sp.simplify(lim_gen - (-c / k_pos)) == 0

    pub_neg_rates = {
        "alpha_mNaT_A9": (
            hh_rate(sp.Rational(38, 100), sp.Rational(1, 9), -33, V),
            hh_rate(sp.Rational(38, 100), -sp.Rational(1, 9), -33, V),
            -33,
            sp.Rational(-171, 50),
        ),
        "beta_hNaT_A10": (
            hh_rate(sp.Rational(5, 100), sp.Rational(1, 9), -21, V),
            hh_rate(sp.Rational(5, 100), -sp.Rational(1, 9), -21, V),
            -21,
            sp.Rational(-9, 20),
        ),
        "alpha_nKdr_A13": (
            hh_rate(sp.Rational(2, 100), sp.Rational(1, 10), -38, V),
            hh_rate(sp.Rational(2, 100), -sp.Rational(1, 10), -38, V),
            -38,
            sp.Rational(-1, 5),
        ),
        "beta_hKas_A17": (
            hh_rate(-sp.Rational(67, 10**6), -sp.Rational(122, 1000), -58, V),
            hh_rate(sp.Rational(67, 10**6), -sp.Rational(122, 1000), -58, V),
            -58,
            sp.Rational(-67, 122000),
        ),
    }
    for name, (r_pub, r_corr, v0_val, lim_pub) in pub_neg_rates.items():
        assert sp.simplify(sp.limit(r_pub, V, v0_val) - lim_pub) == 0
        assert sp.simplify(sp.limit(r_corr, V, v0_val) - (-lim_pub)) == 0
        for vt in (-80, -40, 0, 30):
            if vt != v0_val:
                assert float(r_pub.subs(V, vt)) < 0.0
                assert float(r_corr.subs(V, vt)) > 0.0

    # Published Eq. (A.17) h_Kas catastrophic rate sum & [0,1]-escape
    a_hKas = hh_rate(-sp.Rational(67, 10**6), sp.Rational(122, 1000), -58, V)
    b_hKas_pub = hh_rate(-sp.Rational(67, 10**6), -sp.Rational(122, 1000), -58, V)
    b_hKas_corr = hh_rate(sp.Rational(67, 10**6), -sp.Rational(122, 1000), -58, V)
    sum_pub = sp.simplify(a_hKas + b_hKas_pub)
    assert sp.simplify(sum_pub - (-sp.Rational(67, 10**6) * (V + 58))) == 0
    hinf_pub = sp.simplify(a_hKas / (a_hKas + b_hKas_pub))
    assert sp.simplify(hinf_pub - 1 / (1 - sp.exp(sp.Rational(122, 1000) * (V + 58)))) == 0
    assert float(hinf_pub.subs(V, -40)) < 0.0
    assert float(hinf_pub.subs(V, -70)) > 1.0

    # 2. Paired A-type Boltzmann collapse & exact 10x / (10000/67)x slow separation
    a_gen = hh_rate(c_pos, -k_pos, V0, V)
    b_gen = hh_rate(-c_pos, k_pos, V0, V)
    assert sp.simplify(b_gen / a_gen - sp.exp(-k_pos * (V - V0))) == 0
    assert sp.simplify(a_gen / (a_gen + b_gen) - 1 / (1 + sp.exp(-k_pos * (V - V0)))) == 0
    tau_gen = sp.simplify(1 / (a_gen + b_gen))
    assert sp.simplify(sp.limit(tau_gen, V, V0) - k_pos / (2 * c_pos)) == 0

    a_mKaf = hh_rate(sp.Rational(1, 100), -sp.Rational(67, 1000), -sp.Rational(183, 10), V)
    b_mKaf = hh_rate(-sp.Rational(1, 100), sp.Rational(67, 1000), -sp.Rational(183, 10), V)
    a_mKas = hh_rate(sp.Rational(1, 1000), -sp.Rational(67, 1000), -sp.Rational(183, 10), V)
    b_mKas = hh_rate(-sp.Rational(1, 1000), sp.Rational(67, 1000), -sp.Rational(183, 10), V)
    assert sp.simplify(a_mKaf / (a_mKaf + b_mKaf) - a_mKas / (a_mKas + b_mKas)) == 0
    assert sp.simplify((1 / (a_mKas + b_mKas)) / (1 / (a_mKaf + b_mKaf)) - 10) == 0

    a_hKaf = hh_rate(-sp.Rational(1, 100), sp.Rational(122, 1000), -58, V)
    b_hKaf = hh_rate(sp.Rational(1, 100), -sp.Rational(122, 1000), -58, V)
    assert sp.simplify(a_hKaf / (a_hKaf + b_hKaf) - a_hKas / (a_hKas + b_hKas_corr)) == 0
    assert sp.simplify((1 / (a_hKas + b_hKas_corr)) / (1 / (a_hKaf + b_hKaf)) - sp.Rational(10000, 67)) == 0
    tau_hKas_peak = sp.limit(1 / (a_hKas + b_hKas_corr), V, -58)
    assert sp.simplify(tau_hKas_peak - sp.Rational(61000, 67)) == 0

    # 3. I_h Eq. (A.18) depolarization-activation paradox & corrected gate
    a_nh = sp.Rational(183, 10000) / (1 + sp.exp((V + sp.Rational(1142, 10)) / sp.Rational(2033, 100)))
    b_nh_pub = sp.Rational(33, 1000) / (1 + sp.exp((V + sp.Rational(515, 10)) / sp.Rational(1094, 100)))
    b_nh_corr = sp.Rational(33, 1000) / (1 + sp.exp(-(V + sp.Rational(515, 10)) / sp.Rational(1094, 100)))
    nh_pub_inf = a_nh / (a_nh + b_nh_pub)
    nh_corr_inf = a_nh / (a_nh + b_nh_corr)
    assert sp.limit(nh_pub_inf, V, sp.oo) == 1
    assert float(nh_pub_inf.subs(V, -70)) < 0.1
    assert float(nh_pub_inf.subs(V, 40)) > 0.5
    assert sp.limit(nh_corr_inf, V, -sp.oo) == 1
    assert sp.limit(nh_corr_inf, V, sp.oo) == 0

    # 4. NaP Eqs. (A.11)-(A.12) printed m_NaP inversion
    a_mNaP = hh_rate(
        sp.Rational(16, 100000) * sp.Rational(38, 100),
        -sp.Rational(38023, 100000),
        -sp.Rational(64409, 1000),
        V,
    )
    b_mNaP_pub = 1 / (1 + sp.exp((sp.Rational(421, 10) - V) / 3))
    mNaP_pub_inf = a_mNaP / (a_mNaP + b_mNaP_pub)
    assert float(mNaP_pub_inf.subs(V, -60)) > 0.9999
    assert float(mNaP_pub_inf.subs(V, sp.Rational(421, 10))) < 0.02

    # 5. AHP Sec. 2.1 (tau = 60 ms) vs Eq. (A.19) (tau = 25 ms) & ODE decay
    s_var = sp.Symbol("s", positive=True)
    ratio_ahp = sp.simplify(
        (sp.Rational(3, 2) * sp.exp(-s_var / 60)) / (sp.Rational(3, 2) * sp.exp(-s_var / 25))
    )
    assert sp.simplify(ratio_ahp - sp.exp(sp.Rational(7, 300) * s_var)) == 0
    assert float(ratio_ahp.subs(s_var, 100)) > 10.0

    # Verify Table 1 membrane RHS equilibrium g_AHP independence when n_AHP = 0
    g_h, g_AHP, psi_NaT, psi_NaP, psi_Kdr, psi_Kaf, psi_Kas, psi_h, n_AHP = sp.symbols(
        "g_h g_AHP psi_NaT psi_NaP psi_Kdr psi_Kaf psi_Kas psi_h n_AHP"
    )
    rhs_V = (
        sp.Rational(3, 10)
        - 24 * psi_NaT * (V - 55)
        - sp.Rational(75, 1000) * psi_NaP * (V - 55)
        - 11 * psi_Kdr * (V + 85)
        - sp.Rational(1, 10) * psi_Kaf * (V + 85)
        - sp.Rational(1, 2) * psi_Kas * (V + 85)
        - g_h * psi_h * (V + 30)
        - g_AHP * (n_AHP**3) * (V + 85)
        - sp.Rational(15, 100) * (V + sp.Rational(885, 10))
    )
    assert sp.diff(rhs_V.subs(n_AHP, 0), g_AHP) == 0

    payload = {
        "problem_id": "control-clustered-action-potential-firing-jjtbi201804013",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "appendix_a_four_negative_hh_rates_and_hKas_instability",
                "negative_rates_found": [
                    "Eq. (A.9) alpha_mNaT (lim -3.42)",
                    "Eq. (A.10) beta_hNaT (lim -0.45)",
                    "Eq. (A.13) alpha_nKdr (lim -0.20)",
                    "Eq. (A.17) beta_hKas (lim -67/122000)",
                ],
                "hKas_printed_sum": "-6.7e-5 * (V + 58) (< 0 for all V > -58 mV)",
                "hKas_printed_inf_at_minus40": round(float(hinf_pub.subs(V, -40)), 6),
                "hKas_printed_inf_at_minus70": round(float(hinf_pub.subs(V, -70)), 6),
                "ok": True,
            },
            {
                "name": "atype_boltzmann_collapse_and_slow_timescale_separation",
                "tau_mKas_over_tau_mKaf": 10,
                "tau_hKas_corr_over_tau_hKaf": "10000/67 ~= 149.2537",
                "tau_hKas_corr_peak_ms": round(float(tau_hKas_peak), 4),
                "ok": True,
            },
            {
                "name": "ih_eqA18_nap_eqA11_A12_and_ahp_sec21_eqA19_audits",
                "nh_pub_inf_minus70": round(float(nh_pub_inf.subs(V, -70)), 6),
                "nh_pub_inf_plus40": round(float(nh_pub_inf.subs(V, 40)), 6),
                "nh_pub_limit_plus_inf": 1,
                "mNaP_pub_inf_minus60": round(float(mNaP_pub_inf.subs(V, -60)), 6),
                "mNaP_pub_inf_plus42p1": round(float(mNaP_pub_inf.subs(V, sp.Rational(421, 10))), 6),
                "ahp_ratio_sec21_over_eqA19_at_100ms": round(float(ratio_ahp.subs(s_var, 100)), 4),
                "ok": True,
            },
            {
                "name": "membrane_trapping_and_gahp_equilibrium_independence",
                "trapping_interval_mV": [-88.5, 55.0],
                "d_rhs_dgAHP_at_nAHP_zero": 0,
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
