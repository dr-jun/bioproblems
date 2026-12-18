#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Alzheimer 18F-Flortaucipir Tau PET Dual-Reference SRTM2 Kinetics,
SUVR Bias Laws, LRSC-Logan Eq. (7) Audit & Table 1 Cohen's d Verification
Problem ID: spatially-constrained-kinetic-modeling-0025902005134w
Source: Yun Zhou, Shaney Flores, Syahir Mansor, Russ C. Hornbeck, Zhude Tu (2021),
European Journal of Nuclear Medicine and Molecular Imaging, DOI:10.1007/s00259-020-05134-w.
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    # 1. Exact 1TCM -> SRTM2 Eqs. (2), (3), (5), (6) symbolic identities
    K1, K1R, k2R, k2p, lam, AREF, C0, t, c = sp.symbols(
        "K1 K1R k2R k2p lam AREF C0 t c", positive=True
    )
    R1 = K1 / K1R
    k2 = R1 * k2R
    dvr = R1 * k2R / k2p
    delta = 1 / k2p

    # SRTM equilibrium DV_{F+NS} = DV_{REF}
    assert sp.simplify(K1 / k2 - K1R / k2R) == 0
    # DVR = (K1/k2') / (K1R/k2R) = k2 / k2'
    assert sp.simplify(dvr - (K1 / k2p) / (K1R / k2R)) == 0
    assert sp.simplify(dvr - k2 / k2p) == 0

    # Constant bolus exact 1TCM convolution solutions
    s = sp.Symbol("s", nonnegative=True)
    CT_const = sp.integrate(K1 * C0 * sp.exp(-k2p * (t - s)), (s, 0, t))
    CREF_const = sp.integrate(K1R * C0 * sp.exp(-k2R * (t - s)), (s, 0, t))
    intCT = sp.integrate(CT_const, (t, 0, t))
    intCREF = sp.integrate(CREF_const, (t, 0, t))

    # Verify Eq. (2) identically for constant bolus
    rhs_eq2 = R1 * (CREF_const + k2R * intCREF) - k2p * intCT
    assert sp.simplify(CT_const - rhs_eq2) == 0

    # Verify Eq. (3) identically
    rhs_eq3 = dvr * (intCREF + CREF_const / k2R) - delta * CT_const
    assert sp.simplify(intCT - rhs_eq3) == 0

    # Verify Eq. (5) (Logan plot) with tau = -delta
    lhs_eq5 = intCT / CT_const
    rhs_eq5 = dvr * (intCREF + CREF_const / k2R) / CT_const - delta
    assert sp.simplify(lhs_eq5 - rhs_eq5) == 0

    # Verify early-phase & late-phase limits of CT_const / CREF_const
    ratio_const = sp.simplify(CT_const / CREF_const)
    assert sp.simplify(ratio_const - dvr * (1 - sp.exp(-k2p * t)) / (1 - sp.exp(-k2R * t))) == 0
    assert sp.simplify(sp.limit(ratio_const, t, 0, dir="+") - R1) == 0
    assert sp.limit(1 - sp.exp(-k2p * t), t, sp.oo) == 1
    assert sp.limit(1 - sp.exp(-k2R * t), t, sp.oo) == 1
    eps = sp.Symbol("eps", positive=True)
    assert sp.simplify(sp.limit(ratio_const.subs(k2p, k2R + eps), t, sp.oo) - dvr.subs(k2p, k2R + eps)) == 0
    assert sp.simplify(sp.limit(ratio_const.subs(k2R, k2p + eps), t, sp.oo) - dvr.subs(k2R, k2p + eps)) == 0

    # 2. Dual-reference late-phase SUVR_LP vs DVR trichotomy & convexity
    R1s, k2Rs, dvrs, lams = sp.symbols("R1s k2Rs dvrs lams", positive=True)
    suvr_lp = dvrs * (R1s * (k2Rs - lams)) / (R1s * k2Rs - lams * dvrs)
    bias = sp.simplify(suvr_lp - dvrs)
    assert sp.simplify(bias - lams * dvrs * (dvrs - R1s) / (R1s * k2Rs - lams * dvrs)) == 0

    dbias = sp.simplify(sp.diff(bias, dvrs))
    d2bias = sp.simplify(sp.diff(bias, dvrs, 2))
    assert sp.simplify(dbias - (R1s**2 * k2Rs * (k2Rs - lams) / (R1s * k2Rs - lams * dvrs) ** 2 - 1)) == 0
    assert sp.simplify(d2bias - 2 * lams * R1s**2 * k2Rs * (k2Rs - lams) / (R1s * k2Rs - lams * dvrs) ** 3) == 0

    # Evaluate on clinical Inferior Temporal CI values (Tables 1-3, lambda = 0.005/min)
    cer_bias = float(bias.subs({R1s: sp.Rational(86, 100), k2Rs: sp.Rational(344, 10000),
                                dvrs: sp.Rational(131, 100), lams: sp.Rational(5, 1000)}))
    cs_bias = float(bias.subs({R1s: sp.Rational(235, 100), k2Rs: sp.Rational(122, 10000),
                               dvrs: sp.Rational(152, 100), lams: sp.Rational(5, 1000)}))
    assert cer_bias > 0.0
    assert cs_bias < 0.0

    # 3. LRSC Eq. (7) asymmetric-denominator audit
    alpha, XREF_sym, CT_sym, Cbar, sigma = sp.symbols("alpha XREF_sym CT_sym Cbar sigma", positive=True)
    intCT_sym = dvrs * XREF_sym - delta * CT_sym
    U_sym = XREF_sym / (alpha * CT_sym)
    # Printed Eq. (7) LHS/RHS slope distortion = alpha * DVR
    assert sp.simplify(intCT_sym / CT_sym - ((alpha * dvrs) * U_sym - delta)) == 0
    # Symmetric Eq. (4)/S preserves exact slope DVR
    assert sp.simplify(intCT_sym / (alpha * CT_sym) - (dvrs * U_sym - delta / alpha)) == 0
    # Reciprocal-noise Jensen bias factor 1 / (1 - (sigma/Cbar)^2) > 1
    jensen_lhs = sp.Rational(1, 2) * (1 / (Cbar + sigma) + 1 / (Cbar - sigma))
    jensen_rhs = (1 / Cbar) * (1 / (1 - (sigma / Cbar) ** 2))
    assert sp.simplify(jensen_lhs - jensen_rhs) == 0

    # 4. Published Table 1 Cohen's d audit (n_CN = 104, n_CI = 16)
    n1, n2 = sp.Integer(104), sp.Integer(16)

    def cohen_d_both(m1, s1, m2, s2):
        vp = ((n1 - 1) * s1**2 + (n2 - 1) * s2**2) / (n1 + n2 - 2)
        vt = ((n1 - 1) * s1**2 + (n2 - 1) * s2**2 + (n1 * n2 / (n1 + n2)) * (m2 - m1) ** 2) / (n1 + n2 - 1)
        return float((m2 - m1) / sp.sqrt(vp)), float((m2 - m1) / sp.sqrt(vt))

    d_k2r_cs_pool, d_k2r_cs_tot = cohen_d_both(
        sp.Rational(117, 100), sp.Rational(24, 100),
        sp.Rational(122, 100), sp.Rational(22, 100),
    )
    assert 0.20 < d_k2r_cs_pool < 0.22 and 0.20 < d_k2r_cs_tot < 0.22

    d_suvep_cer_pool, d_suvep_cer_tot = cohen_d_both(
        sp.Rational(321, 100), sp.Rational(59, 100),
        sp.Rational(319, 100), sp.Rational(82, 100),
    )
    assert -0.04 < d_suvep_cer_pool < -0.03 and -0.04 < d_suvep_cer_tot < -0.03
    assert 10.0 * abs(d_suvep_cer_pool) < 0.34

    payload = {
        "problem_id": "spatially-constrained-kinetic-modeling-0025902005134w",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "srtm2_eq2_eq3_logan_eq5_eq6_equivalence",
                "constant_bolus_t0_limit": "R1",
                "constant_bolus_tinf_limit": "DVR",
                "logan_intercept_tau": "-1/k2'",
                "ok": True,
            },
            {
                "name": "dual_reference_suvr_lp_trichotomy_and_convexity",
                "bias_formula": "lam * DVR * (DVR - R1) / (R1 * k2R - lam * DVR)",
                "cerebellum_inf_temp_ci_bias_at_lam_0p005": round(cer_bias, 6),
                "centrum_semiovale_inf_temp_ci_bias_at_lam_0p005": round(cs_bias, 6),
                "ok": True,
            },
            {
                "name": "lrsc_eq7_asymmetric_denominator_audit",
                "spatial_attenuation_slope_eq7": "alpha * DVR (biased whenever alpha != 1)",
                "symmetric_lrsc_slope": "DVR (unbiased for all alpha > 0)",
                "jensen_reciprocal_noise_factor": "1 / (1 - (sigma / Cbar)^2) > 1",
                "ok": True,
            },
            {
                "name": "published_table1_cohens_d_audit",
                "cs_k2R_printed_d": -0.34,
                "cs_k2R_true_d_pooled": round(d_k2r_cs_pool, 6),
                "cs_k2R_true_d_total": round(d_k2r_cs_tot, 6),
                "cer_suv_ep_printed_d": -0.34,
                "cer_suv_ep_true_d_pooled": round(d_suvep_cer_pool, 6),
                "cer_suv_ep_true_d_total": round(d_suvep_cer_tot, 6),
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
