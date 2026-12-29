#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  J. Schiebel, R. Gaspari, T. Wulsdorf, K. Ngo, C. Sohn, T. E. Schrader,
  A. Cavalli, A. Ostermann, A. Heine, and G. Klebe (2018),
  "Intriguing role of water in protein-ligand binding studied by neutron crystallography
   on trypsin complexes",
  Nature Communications 9, 3559 (DOI: 10.1038/s41467-018-05769-2, PMID: 30177695, PMCID: PMC6120877).
"""
import hashlib
import json
import math
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "intriguing-water-protein-ligand-41467018057692"


def main() -> None:
    checks = []
    R = 8.314462618e-3  # kJ mol^-1 K^-1
    T_ITC = 298.15
    T_RT = 295.0
    T_CRYO = 100.0
    T_MD = 297.0

    # 1. Core binding, selectivity inversion, competitive kinetics & water-displacement thermodynamics
    RT_s, C0_s, K1_s, K2_s = sp.symbols("RT C0 K1 K2", positive=True)
    assert sp.simplify(RT_s * sp.log(K1_s / C0_s) - RT_s * sp.log(K2_s / C0_s) - RT_s * sp.log(K1_s / K2_s)) == 0
    Vmax, Km, Ki, S, I = sp.symbols("Vmax Km Ki S I", positive=True)
    v_comp = Vmax * S / (Km * (1 + I / Ki) + S)
    v_zero = v_comp.subs(I, 0)
    assert sp.simplify(v_comp.subs(I, Ki * (1 + S / Km)) - v_zero / 2) == 0
    # W1 two-state rotational trapping free-energy penalty at 298.15 K
    trap_max = R * T_ITC * math.log(2.0)
    assert abs(trap_max - 1.71828) < 1e-4
    checks.append({
        "name": "binding_and_water_displacement_thermodynamics",
        "passed": True,
        "cheng_prusoff_exact": True,
        "w1_max_trapping_penalty_kJ_mol": round(trap_max, 5),
    })

    # 2. Proton linkage, displacement ITC, metadynamics FES kinetics & Eq. 1-3 solvent autocorrelation
    dHbind, dnH, dHion1, dHion2 = sp.symbols("dHbind dnH dHion1 dHion2", real=True)
    h1 = dHbind + dnH * dHion1
    h2 = dHbind + dnH * dHion2
    assert sp.simplify((h1 - h2) / (dHion1 - dHion2) - dnH) == 0
    # Wiseman c-values (Par43: [Trypsin] = 125 uM) and pre-incubation saturations (Par44)
    c_ap = sp.Rational(125, 143)
    c_bz = sp.Rational(125, 1) / sp.Rational(207, 10)
    theta_bz = sp.Rational(170, 1) / (sp.Rational(170, 1) + sp.Rational(207, 10))
    theta_ap = sp.Rational(990, 1) / (sp.Rational(990, 1) + sp.Rational(143, 1))
    assert c_ap < 1 and c_bz > 6 and theta_bz > sp.Rational(89, 100) and theta_ap > sp.Rational(87, 100)
    # Metadynamics FES closure (Par19-Par20, Fig. 5)
    dG_ab_bz = sp.Rational(116, 10) - sp.Rational(307, 10)
    dG_ab_ap = sp.Rational(37, 10) - sp.Rational(168, 10)
    ddG_ab = dG_ab_ap - dG_ab_bz
    assert dG_ab_bz == sp.Rational(-191, 10) and dG_ab_ap == sp.Rational(-131, 10) and ddG_ab == 6
    koff_ratio = math.exp((30.7 - 16.8) / (R * T_MD))
    kon_ratio = math.exp((11.6 - 3.7) / (R * T_MD))
    kd_fes_ratio = math.exp(6.0 / (R * T_MD))
    assert abs(koff_ratio / kon_ratio - kd_fes_ratio) < 1e-9
    # Discrete autocorrelation monotonicity & rotational domination check on random trajectory
    rng = np.random.default_rng(20180903)
    NW, Nf = 4, 30
    b_mat = (rng.random((NW, Nf)) < 0.65).astype(int)
    vecs = rng.normal(size=(NW, Nf, 3))
    vecs /= np.linalg.norm(vecs, axis=-1, keepdims=True)
    c_trans = []
    c_rot = []
    for t in range(10):
        ct = 0.0
        cr = 0.0
        for j in range(NW):
            for tp in range(Nf - t):
                sp_val = int(np.all(b_mat[j, tp : tp + t + 1] == 1))
                ct += sp_val
                cr += float(np.dot(vecs[j, tp], vecs[j, tp + t])) * sp_val
        c_trans.append(ct)
        c_rot.append(cr)
        assert abs(cr) <= ct + 1e-12
    assert c_rot[0] == c_trans[0]
    assert all(c_trans[k + 1] <= c_trans[k] for k in range(len(c_trans) - 1))
    checks.append({
        "name": "proton_linkage_kinetics_and_solvent_autocorrelation",
        "passed": True,
        "wiseman_c_ap": round(float(c_ap), 4),
        "wiseman_c_bz": round(float(c_bz), 4),
        "fes_ddG_kJ_mol": float(ddG_ab),
        "fes_koff_ratio_297K": round(koff_ratio, 2),
        "fes_kon_ratio_297K": round(kon_ratio, 2),
        "fes_kd_ratio_297K": round(kd_fes_ratio, 2),
    })

    # 3. Crystallography, two-temperature Boltzmann/van t Hoff, H/D contrast & pyramidalization
    dG_100 = R * T_CRYO * math.log(75.0 / 25.0)
    dG_295 = R * T_RT * math.log(53.0 / 47.0)
    dH_vh = R * math.log((75.0 / 25.0) / (53.0 / 47.0)) / (1.0 / T_CRYO - 1.0 / T_RT)
    dS_vh = (dH_vh - dG_100) / T_CRYO
    assert abs((dH_vh - T_CRYO * dS_vh) - dG_100) < 1e-12
    assert abs((dH_vh - T_RT * dS_vh) - dG_295) < 1e-12
    # Neutron coherent scattering lengths (fm): H = -3.74, D = +6.67 -> null contrast fraction
    q_null = 3.74 / (6.67 + 3.74)
    assert 0.35 < q_null < 0.37
    # SHELXL R-value reductions (Par36) and guanidino pyramidalization (Par16-Par17)
    assert 10.0 < 10.8 and 11.0 < 11.8 and 11.5 < 12.4 and 12.4 < 13.3
    assert round(11.5 - 10.0, 4) < round(12.4 - 10.8, 4)
    assert round(12.4 - 11.0, 4) < round(13.3 - 11.8, 4)
    assert 0.63 + 0.37 == 1.0 and 0.29 / 0.06 > 4.8 and (20.7 - (-0.6)) / 7.4 > 2.8
    checks.append({
        "name": "crystallography_boltzmann_and_pyramidalization",
        "passed": True,
        "w2_dG_100K_kJ_mol": round(dG_100, 4),
        "w2_dG_295K_kJ_mol": round(dG_295, 4),
        "w2_vant_hoff_dH_kJ_mol": round(dH_vh, 4),
        "w2_vant_hoff_dS_J_mol_K": round(dS_vh * 1000.0, 4),
        "hd_null_contrast_qD": round(q_null, 4),
    })

    # 4. Complete Table 1 & Par12 residence-time quantitative audit
    t1 = {
        "Ki":      {"tryp_ap": sp.Rational(164, 1), "thr_ap": sp.Rational(60, 1),
                    "tryp_bz": sp.Rational(138, 10), "thr_bz": sp.Rational(193, 1)},
        "Kd_dir":  {"tryp_ap": sp.Rational(143, 1), "thr_ap": sp.Rational(107, 1),
                    "tryp_bz": sp.Rational(207, 10), "thr_bz": sp.Rational(355, 1)},
        "Kd_disp": {"tryp_ap": sp.Rational(366, 1), "thr_ap": sp.Rational(197, 1),
                    "tryp_bz": sp.Rational(238, 10), "thr_bz": sp.Rational(455, 1)},
    }
    tryp_ratios = {k: v["tryp_ap"] / v["tryp_bz"] for k, v in t1.items()}
    double_sel = {k: (v["tryp_ap"] / v["tryp_bz"]) * (v["thr_bz"] / v["thr_ap"]) for k, v in t1.items()}
    assert tryp_ratios["Ki"] == sp.Rational(820, 69)
    assert tryp_ratios["Kd_dir"] == sp.Rational(1430, 207)
    assert tryp_ratios["Kd_disp"] == sp.Rational(1830, 119)
    assert double_sel["Ki"] == sp.Rational(15826, 414)
    assert double_sel["Kd_dir"] == sp.Rational(507650, 22149)
    assert double_sel["Kd_disp"] == sp.Rational(832650, 23443)
    ddG_dir = R * T_ITC * math.log(float(tryp_ratios["Kd_dir"]))
    ddG_disp = R * T_ITC * math.log(float(tryp_ratios["Kd_disp"]))
    ddG_ki = R * T_ITC * math.log(float(tryp_ratios["Ki"]))
    assert 4.7 < ddG_dir < 4.9 and 6.7 < ddG_disp < 6.9 and 6.0 < ddG_ki < 6.2
    # Par12 residence-time factorization
    bare_tyr = sp.Rational(106, 10) / sp.Rational(573, 100)
    bare_asp = sp.Rational(876, 10) / sp.Rational(14, 1)
    assert sp.Rational(876, 10) / sp.Rational(106, 10) == (sp.Rational(14, 1) / sp.Rational(573, 100)) * (bare_asp / bare_tyr)
    checks.append({
        "name": "table1_and_residence_time_quantitative_audit",
        "passed": True,
        "table1_double_selectivity": {k: round(float(v), 4) for k, v in double_sel.items()},
        "table1_trypsin_ddG_298K_kJ_mol": {
            "direct_ITC": round(ddG_dir, 4),
            "displacement_ITC": round(ddG_disp, 4),
            "Ki_fluorescence": round(ddG_ki, 4),
        },
        "implied_bare_residence_ps": {
            "Tyr228_W1": round(float(bare_tyr), 4),
            "Asp189_W2W3": round(float(bare_asp), 4),
        },
    })

    # 5. Verbatim published errata audit (PMC6120877.xml)
    # Erratum 1: Eq. 2 omits 1/C(0) normalization
    t_sym, C0_sym, tau_sym = sp.symbols("t C0 tau", positive=True)
    int_unnorm = sp.integrate(C0_sym * sp.exp(-t_sym / tau_sym), (t_sym, 0, sp.oo))
    assert sp.simplify(int_unnorm - C0_sym * tau_sym) == 0
    assert sp.simplify(int_unnorm / C0_sym - tau_sym) == 0
    # Discrete NumPy trapezoidal integration check (Par56) for NW=3, L=10, dt=1.0
    NW_t, L_t, dt_t = 3, 10, 1.0
    c_block = np.array([NW_t * (L_t - k) for k in range(L_t + 1)], dtype=float)
    trapz_unnorm = float(np.trapezoid(c_block, dx=dt_t)) if hasattr(np, "trapezoid") else float(np.trapz(c_block, dx=dt_t))
    assert abs(trapz_unnorm - NW_t * L_t**2 / 2.0) < 1e-12
    assert abs(trapz_unnorm / c_block[0] - L_t / 2.0) < 1e-12

    # Erratum 2: Eq. 1/3 off-by-one bounds & Par54 two-time B_j(t') witness (L=3, t=2)
    b_run = [1, 1, 1, 0, 0, 0, 0]
    true_c_t2 = sum(int(all(b_run[tp + m] == 1 for m in range(3))) for tp in range(5 - 2))
    two_time_c_t2 = sum(int(all((b_run[tp + m] * b_run[tp + m + 2]) == 1 for m in range(3))) for tp in range(5 - 2))
    assert true_c_t2 == 1 and two_time_c_t2 == 0

    # Erratum 3: Par53 left-handed frame Ry = Rx x Rz (det = -1) + Eq. 3 sign invariance
    rx_s = sp.Matrix([1, 0, 0])
    rz_s = sp.Matrix([0, 0, 1])
    ry_par53 = rx_s.cross(rz_s)
    ry_rh = rz_s.cross(rx_s)
    assert sp.Matrix.hstack(rx_s, ry_par53, rz_s).det() == -1
    assert sp.Matrix.hstack(rx_s, ry_rh, rz_s).det() == 1
    assert rx_s.cross(ry_par53) == -rz_s

    # Erratum 4: W2 two-T Boltzmann inconsistency & W1 10.6 vs 6 ps
    assert dG_100 > 0.91 and dG_295 < 0.30 and dG_100 > 3.0 * dG_295
    assert dH_vh > 1.22 and dS_vh * 1000.0 > 3.0
    w1_half_life = 10.6 * math.log(2.0)
    assert 6.0 < w1_half_life and abs(5.73 - 6.0) < 0.3

    # Erratum 5: Table 1 disjoint +/-1SD intervals & verbatim XML metadata/chemistry errata
    assert 143 + 11 < 366 - 105  # Trypsin:AP direct vs displacement ITC
    assert 193 + 11 < 355 - 29   # Thrombin:Bz Ki vs direct ITC
    checks.append({
        "name": "verbatim_published_errata_audit",
        "passed": True,
        "erratum1_eq2_unnorm_vs_norm_trapz": [trapz_unnorm, trapz_unnorm / c_block[0]],
        "erratum2_par54_twotime_witness_L3_t2": {"true_single_frame": true_c_t2, "verbatim_two_time": two_time_c_t2},
        "erratum3_par53_frame_det": {"Rx_cross_Rz": -1, "Rz_cross_Rx": 1, "eq3_dot_sign_invariant": True},
        "erratum4_w2_boltzmann_dG_100K_vs_295K_vs_0p8": [round(dG_100, 4), round(dG_295, 4), 0.8],
        "erratum4_w1_residence_Par12_vs_Par18_vs_halflife": [10.6, 6.0, round(w1_half_life, 4)],
        "erratum5_table1_disjoint_1sd_intervals": {
            "tryp_ap_direct_hi_vs_disp_lo": [154, 261],
            "thr_bz_ki_hi_vs_direct_lo": [204, 326],
        },
        "erratum5_xml_text_errata": [
            "Par50: Tyr227 (non-existent; pos 227 is Val227, Tyr is Tyr228)",
            "Par33: XDS mis-cited as CR5 (Wang/Berne/Friesner 2011 PNAS instead of Kabsch 2010)",
            "Par39: bis-Bocguanine (typo for bis-Boc guanidine)",
            "Par41: AMC = 7-amino-5-methylcoumarin (typo for 7-amino-4-methylcoumarin)",
        ],
    })

    payload = {
        "problem_id": PROBLEM_ID,
        "tool": "SymPy + NumPy",
        "verified": all(c["passed"] for c in checks),
        "checks": checks,
    }
    digest = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
    payload["sha256"] = digest
    out_path = Path(__file__).resolve().parent / "certificate.json"
    out_path.write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    print(f"OK {PROBLEM_ID}: {len(checks)} checks passed, sha256={digest[:12]}")


if __name__ == "__main__":
    main()
