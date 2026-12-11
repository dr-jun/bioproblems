#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Dendritic Spine Neck Compartmentalization Biophysics
Problem ID: spine-neck-plasticity-regulates-oi101038nn3682
Source: Tønnesen J, Katona G, Rózsa B, Nägerl UV (2014),
        Spine neck plasticity regulates compartmentalization of synapses,
        Nature Neuroscience (DOI 10.1038/nn.3682, PMID 24657968).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    # Positive biophysical symbols
    V, L, D, A, rho = sp.symbols("V L D A rho", positive=True)
    D1, D2 = sp.symbols("D1 D2", positive=True)
    w_n, w_h, h_L = sp.symbols("w_n w_h h_L", positive=True)
    a_V, a_L, a_w = sp.symbols("a_V a_L a_w", positive=True)
    E_syn, G_syn, R_neck, R_dend = sp.symbols("E_syn G_syn R_neck R_dend", positive=True)

    # 1. Eq. 1: Diffusion time constant tau = V * L / (D * A), exact pi cancellation,
    #    inverse-square neck-width & cubic head-width scaling, log-elasticities (-2, +3)
    neck_area = sp.pi * (w_n / 2) ** 2
    vol_spheroid = sp.Rational(4, 3) * sp.pi * (w_h / 2) ** 2 * (h_L / 2)
    vol_sphere = vol_spheroid.subs(h_L, w_h)

    tau_general = V * L / (D * neck_area)
    tau_spheroid = sp.simplify(vol_spheroid * L / (D * neck_area))
    tau_sphere = sp.simplify(vol_sphere * L / (D * neck_area))

    assert sp.simplify(tau_spheroid - 2 * w_h**2 * h_L * L / (3 * D * w_n**2)) == 0
    assert sp.simplify(tau_sphere - 2 * w_h**3 * L / (3 * D * w_n**2)) == 0

    elast_wn = sp.simplify((w_n / tau_general) * sp.diff(tau_general, w_n))
    elast_wh = sp.simplify((w_h / tau_sphere) * sp.diff(tau_sphere, w_h))
    assert elast_wn == -2
    assert elast_wh == 3

    # Tracer diffusivity ratio universality (YFP D=16 um^2/s vs Alexa 488 D=120 um^2/s)
    tau_ratio = sp.simplify((V * L / (D1 * A)) / (V * L / (D2 * A)))
    assert sp.simplify(tau_ratio - D2 / D1) == 0
    yfp_alexa_diff_ratio = sp.Rational(120, 16)
    assert yfp_alexa_diff_ratio == sp.Rational(15, 2)

    # Depolarization neck narrowing (-6% width -> -11.64% ~ -12% area, p. 9)
    area_rel_change = sp.Rational(94, 100) ** 2 - 1
    assert area_rel_change == sp.Rational(-291, 2500)

    # Median organotypic spine (Table 1: w_h=519 nm, L=667 nm, w_n=147 nm, D_yfp=16 um^2/s)
    tau_med_yfp = tau_sphere.subs({
        w_h: sp.Rational(519, 1000),
        L: sp.Rational(667, 1000),
        D: sp.Rational(16),
        w_n: sp.Rational(147, 1000),
    })
    assert tau_med_yfp == sp.Rational(3453537239, 19208000000)

    # 2. Eqs. 2-3: Exact Ohm/Fick neck resistance equivalence R_morph = rho*L/A = rho*D*tau/V = R_tau
    R_morph = rho * L / A
    tau_eq1 = V * L / (D * A)
    R_tau = rho * D * tau_eq1 / V
    assert sp.simplify(R_tau - R_morph) == 0
    assert sp.diff(sp.simplify(R_tau), D) == 0
    assert sp.diff(sp.simplify(R_tau), V) == 0

    # Median organotypic neck R_morph with rho = 150 Ohm*cm = 3/2 MOhm*um (Table 1 & p. 8)
    R_morph_geom = rho * L / neck_area
    R_morph_med = sp.N(
        R_morph_geom.subs({
            rho: sp.Rational(3, 2),
            L: sp.Rational(667, 1000),
            w_n: sp.Rational(147, 1000),
        }),
        8,
    )
    assert abs(float(R_morph_med) - 58.95) < 0.05

    # 3. LTP biochemical-electrical dissociation (Fig. 6i-l, p. 11-12 & p. 17)
    R_scale = sp.simplify(
        R_morph_geom.subs({L: a_L * L, w_n: a_w * w_n}) / R_morph_geom
    )
    tau_scale = sp.simplify(
        tau_general.subs({V: a_V * V, L: a_L * L, w_n: a_w * w_n}) / tau_general
    )
    assert sp.simplify(R_scale - a_L / a_w**2) == 0
    assert sp.simplify(tau_scale - a_V * a_L / a_w**2) == 0
    # Published uLTP mean neck changes: L -25% (3/4), w_n +30% (13/10)
    r_ultp_ratio = R_scale.subs({a_L: sp.Rational(3, 4), a_w: sp.Rational(13, 10)})
    assert r_ultp_ratio == sp.Rational(75, 169)
    a_V_invariant = sp.solve(sp.Eq(tau_scale.subs({a_L: sp.Rational(3, 4), a_w: sp.Rational(13, 10)}), 1), a_V)[0]
    assert a_V_invariant == sp.Rational(169, 75)

    # 4. Eqs. 4-5: Passive 2-compartment EPSP model, Kirchhoff balance & conductance-independent ratio
    R_spine = R_neck + R_dend
    epsp_spine = E_syn * G_syn * R_spine / (1 + G_syn * R_spine)
    epsp_dend = E_syn * G_syn * R_dend / (1 + G_syn * R_spine)

    i_syn = G_syn * (E_syn - epsp_spine)
    i_neck = (epsp_spine - epsp_dend) / R_neck
    i_dend = epsp_dend / R_dend
    assert sp.simplify(i_syn - i_neck) == 0
    assert sp.simplify(i_neck - i_dend) == 0

    voltage_ratio = sp.simplify(epsp_spine / epsp_dend)
    assert sp.simplify(voltage_ratio - (1 + R_neck / R_dend)) == 0
    assert sp.diff(voltage_ratio, G_syn) == 0
    assert sp.diff(voltage_ratio, E_syn) == 0

    d_spine_dRn = sp.simplify(sp.diff(epsp_spine, R_neck))
    d_dend_dRn = sp.simplify(sp.diff(epsp_dend, R_neck))
    assert sp.simplify(d_spine_dRn - E_syn * G_syn / (1 + G_syn * R_spine) ** 2) == 0
    assert sp.simplify(d_dend_dRn + E_syn * G_syn**2 * R_dend / (1 + G_syn * R_spine) ** 2) == 0

    # Median physiological parameters (p. 29 & Fig. 7): E_syn=70 mV, R_dend=50 MOhm, R_neck=56 MOhm, G_syn=0.5 nS
    med_subs = {E_syn: sp.Rational(70), G_syn: sp.Rational(1, 2000), R_neck: sp.Rational(56), R_dend: sp.Rational(50)}
    vs_med = epsp_spine.subs(med_subs)
    vd_med = epsp_dend.subs(med_subs)
    assert vs_med == sp.Rational(3710, 1053)
    assert vd_med == sp.Rational(1750, 1053)
    assert vs_med / vd_med == sp.Rational(53, 25)

    # 5. LTP 50% R_neck drop: exact fractional change & sharp AM-GM optimal peak attenuation (Fig. 7d-e)
    drop_spine = sp.simplify((epsp_spine - epsp_spine.subs(R_neck, R_neck / 2)) / epsp_spine)
    gain_dend = sp.simplify((epsp_dend.subs(R_neck, R_neck / 2) - epsp_dend) / epsp_dend)
    assert sp.simplify(drop_spine - (R_neck / 2) / ((R_neck + R_dend) * (1 + G_syn * (R_neck / 2 + R_dend)))) == 0
    assert sp.simplify(gain_dend - (G_syn * R_neck / 2) / (1 + G_syn * (R_neck / 2 + R_dend))) == 0

    # Unique positive maximizer R_neck* of spine EPSP fractional drop
    crit_pts = sp.solve(sp.Eq(sp.diff(drop_spine, R_neck), 0), R_neck)
    r_star = sp.sqrt(2 * R_dend * (1 + G_syn * R_dend) / G_syn)
    assert any(sp.simplify(pt - r_star) == 0 for pt in crit_pts)
    max_drop_expr = sp.simplify(drop_spine.subs(R_neck, r_star))
    expected_max_drop = 1 / (2 * (1 + sp.Rational(3, 2) * G_syn * R_dend + sp.sqrt(2 * G_syn * R_dend * (1 + G_syn * R_dend))))
    assert sp.simplify(max_drop_expr - expected_max_drop) == 0

    # Exact median spine (56 -> 28 MOhm) fractional changes at G_syn = 0.5 nS
    med_drop_s = drop_spine.subs(med_subs)
    med_gain_d = gain_dend.subs(med_subs)
    assert med_drop_s == sp.Rational(14000, 55067)
    assert med_gain_d == sp.Rational(14, 1039)

    peak_drops = {}
    for g_label, g_val in [("0.1nS", sp.Rational(1, 10000)), ("0.5nS", sp.Rational(1, 2000)), ("2.5nS", sp.Rational(1, 400))]:
        r_opt_val = float(sp.N(r_star.subs({G_syn: g_val, R_dend: sp.Rational(50)}), 8))
        drop_opt_pct = float(sp.N(100 * expected_max_drop.subs({G_syn: g_val, R_dend: sp.Rational(50)}), 6))
        peak_drops[g_label] = {"R_neck_star_MOhm": round(r_opt_val, 2), "max_drop_pct": round(drop_opt_pct, 2)}

    payload = {
        "problem_id": "spine-neck-plasticity-regulates-oi101038nn3682",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "eq1_diffusion_scaling_and_elasticities",
                "tau_sphere_formula": "2*w_h^3*L/(3*D*w_n^2)",
                "elasticity_w_neck": -2,
                "elasticity_w_head": 3,
                "median_organotypic_tau_yfp_s": "3453537239/19208000000",
                "depol_6pct_area_change": "-291/2500",
                "ok": True,
            },
            {
                "name": "eq2_eq3_ohm_fick_equivalence",
                "R_tau_minus_R_morph": "0",
                "median_organotypic_R_morph_MOhm": round(float(R_morph_med), 2),
                "tracer_independent": True,
                "ok": True,
            },
            {
                "name": "ltp_biochemical_electrical_dissociation",
                "uLTP_R_neck_ratio": "75/169",
                "tau_preserving_alpha_V": "169/75",
                "ok": True,
            },
            {
                "name": "eq4_eq5_voltage_divider_and_kirchhoff",
                "voltage_divider_ratio": "1 + R_neck/R_dend",
                "G_syn_derivative_of_ratio": "0",
                "E_syn_derivative_of_ratio": "0",
                "median_EPSP_spine_mV": "3710/1053",
                "median_EPSP_dend_mV": "1750/1053",
                "median_ratio": "53/25",
                "ok": True,
            },
            {
                "name": "ltp_halving_rneck_exact_peak_attenuation",
                "median_spine_drop": "14000/55067",
                "median_dend_gain": "14/1039",
                "peak_drops_by_Gsyn": peak_drops,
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
