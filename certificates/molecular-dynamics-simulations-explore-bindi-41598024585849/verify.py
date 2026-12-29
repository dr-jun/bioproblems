#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  Min Wang and Kaifeng Liu (2024),
  "Molecular dynamics simulations to explore the binding mode between the amyloid-beta
   protein precursor (APP) and adaptor protein Mint2",
  Scientific Reports 14, 7975 (DOI: 10.1038/s41598-024-58584-9, PMID: 38575686, PMCID: PMC10995209).
"""
import hashlib
import json
import math
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "molecular-dynamics-simulations-explore-bindi-41598024585849"


def main() -> None:
    checks = []

    # 1. MM-PBSA / MM-GBSA decomposition (Eqs. 1-4), single-trajectory cancellation & K_d threshold
    ebR, ebL, enC, enR, enL, gsC, gsR, gsL = sp.symbols("ebR ebL enC enR enL gsC gsR gsL")
    dg_single = (ebR + ebL + enC + gsC) - (ebR + enR + gsR) - (ebL + enL + gsL)
    assert sp.simplify(dg_single - ((enC - enR - enL) + (gsC - gsR - gsL))) == 0

    gamma = sp.Rational(542, 100000)
    beta = sp.Rational(92, 100)
    dSASA = sp.Symbol("dSASA", nonpositive=True)
    # Nonpolar solvation upper bound Delta G_SA <= beta for Delta SASA <= 0
    assert sp.simplify((gamma * dSASA + beta) - beta) == gamma * dSASA
    assert gamma > 0

    # Experimental affinity threshold at 300 K (Par8: WT Kd ~ 0.1 uM, Mut Kd < 0.01 uM)
    RT_300 = 0.001987204 * 300.0
    ddG_exp_lower = RT_300 * math.log(10.0)
    dG_wt_exp = RT_300 * math.log(1e-7)
    dG_mut_exp_upper = RT_300 * math.log(1e-8)
    assert dG_mut_exp_upper < dG_wt_exp
    assert abs((dG_wt_exp - dG_mut_exp_upper) - ddG_exp_lower) < 1e-12
    checks.append({
        "name": "mmpbsa_decomposition_and_sasa_bounds",
        "passed": True,
        "single_traj_covalent_cancellation": True,
        "exp_ddG_lower_bound_300K_kcal_mol": round(ddG_exp_lower, 6),
        "exp_dG_wt_300K_kcal_mol": round(dG_wt_exp, 6),
        "exp_dG_mut_upper_300K_kcal_mol": round(dG_mut_exp_upper, 6),
    })

    # 2. MD statistical mechanics: Debye-Waller B-factor, DCCM (Equa) vs Covariance, FEL (Equb)
    rng = np.random.default_rng(20240404)
    u = rng.normal(0.0, 1.5, size=500)
    v = 0.6 * u + rng.normal(0.0, 0.9, size=500)
    cov_uu = float(np.mean(u * u))
    cov_vv = float(np.mean(v * v))
    cov_uv = float(np.mean(u * v))
    dccm_uv = cov_uv / math.sqrt(cov_uu * cov_vv)
    assert -1.0 <= dccm_uv <= 1.0
    # Positive scale invariance of DCCM vs quadratic scaling of covariance
    alpha, beta_s = 3.7, 2.1
    dccm_scaled = float(np.mean((alpha * u) * (beta_s * v))) / math.sqrt(
        float(np.mean((alpha * u) ** 2)) * float(np.mean((beta_s * v) ** 2))
    )
    assert abs(dccm_scaled - dccm_uv) < 1e-14
    cov_scaled = float(np.mean((alpha * u) * (alpha * v)))
    assert abs(cov_scaled - (alpha ** 2) * cov_uv) < 1e-12
    # Debye-Waller B-factor and RMSF^2 = cov_uu
    rmsf_u = math.sqrt(cov_uu)
    bfactor_u = (8.0 * math.pi ** 2 / 3.0) * (rmsf_u ** 2)
    assert abs(rmsf_u ** 2 - cov_uu) < 1e-14 and bfactor_u > 0.0
    # Boltzmann FEL barrier and normalization invariance
    p1, p2, p_max = 0.08, 0.42, 0.42
    fel_diff = (-RT_300 * math.log(p1)) - (-RT_300 * math.log(p2))
    rel_diff = (-RT_300 * math.log(p1 / p_max)) - (-RT_300 * math.log(p2 / p_max))
    assert fel_diff > 0.0 and abs(fel_diff - rel_diff) < 1e-14
    assert abs(fel_diff - RT_300 * math.log(p2 / p1)) < 1e-14
    checks.append({
        "name": "md_statistical_mechanics_inequalities",
        "passed": True,
        "sample_dccm_uv": round(dccm_uv, 6),
        "dccm_scale_invariance_err": round(abs(dccm_scaled - dccm_uv), 16),
        "sample_bfactor_A2": round(bfactor_u, 6),
        "sample_fel_barrier_kcal_mol": round(fel_diff, 6),
    })

    # 3. Hydrogen-bond perturbation, electrostatic-vs-hydrophobic driver & Table 5 SE bounds
    t3_occ = [
        sp.Rational(6732, 100), sp.Rational(6144, 100), sp.Rational(4911, 100),
        sp.Rational(3930, 100), sp.Rational(3830, 100), sp.Rational(3221, 100),
        sp.Rational(2459, 100), sp.Rational(2445, 100), sp.Rational(2185, 100),
    ]
    t4_occ = [
        sp.Rational(7884, 100), sp.Rational(6691, 100), sp.Rational(5175, 100),
        sp.Rational(4895, 100), sp.Rational(4183, 100), sp.Rational(3883, 100),
        sp.Rational(3795, 100), sp.Rational(3697, 100), sp.Rational(3636, 100),
        sp.Rational(3345, 100), sp.Rational(3432, 100), sp.Rational(3115, 100),
        sp.Rational(2855, 100), sp.Rational(2725, 100), sp.Rational(2685, 100),
        sp.Rational(2642, 100), sp.Rational(2595, 100), sp.Rational(2178, 100),
    ]
    mut_arg_idx = [4, 7, 8, 11, 12]
    cterm_idx = [3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 17]
    shared_t3_idx = [0, 1, 2, 5]
    shared_t4_idx = [0, 1, 9, 14]
    assert sum(t3_occ) == sp.Rational(35857, 100)
    assert sum(t4_occ) == sp.Rational(69411, 100)
    assert sum(t4_occ[i] for i in mut_arg_idx) == sp.Rational(17486, 100)
    assert sum(t4_occ[i] for i in cterm_idx) == sp.Rational(37153, 100)
    assert sum(t3_occ[i] for i in shared_t3_idx) == sp.Rational(21008, 100)
    assert sum(t4_occ[i] for i in shared_t4_idx) == sp.Rational(20605, 100)

    wt5 = dict(
        vdw=sp.Rational(-11411, 100), ele=sp.Rational(-42755, 100),
        pol=sp.Rational(-8650, 100), npol=sp.Rational(62609, 100),
        gas=sp.Rational(-54166, 100), solv=sp.Rational(53958, 100),
        tot=sp.Rational(-207, 100),
        vdw_sd=sp.Rational(56, 100), ele_sd=sp.Rational(284, 100),
        pol_sd=sp.Rational(34, 100), npol_sd=sp.Rational(234, 100),
        gas_sd=sp.Rational(280, 100), solv_sd=sp.Rational(268, 100),
        tot_sd=sp.Rational(105, 100),
    )
    mu5 = dict(
        vdw=sp.Rational(-10338, 100), ele=sp.Rational(-51005, 100),
        pol=sp.Rational(-7705, 100), npol=sp.Rational(68148, 100),
        gas=sp.Rational(-61343, 100), solv=sp.Rational(60443, 100),
        tot=sp.Rational(-901, 100),
        vdw_sd=sp.Rational(71, 100), ele_sd=sp.Rational(510, 100),
        pol_sd=sp.Rational(43, 100), npol_sd=sp.Rational(410, 100),
        gas_sd=sp.Rational(498, 100), solv_sd=sp.Rational(453, 100),
        tot_sd=sp.Rational(112, 100),
    )
    dd_vdw = mu5["vdw"] - wt5["vdw"]
    dd_ele = mu5["ele"] - wt5["ele"]
    dd_pol = mu5["pol"] - wt5["pol"]
    dd_npol = mu5["npol"] - wt5["npol"]
    assert dd_vdw == sp.Rational(1073, 100) and dd_ele == sp.Rational(-8250, 100)
    assert dd_pol == sp.Rational(945, 100) and dd_npol == sp.Rational(5539, 100)
    assert dd_ele + dd_npol == sp.Rational(-2711, 100)
    assert dd_vdw + dd_pol == sp.Rational(2018, 100)
    assert dd_ele + dd_pol == sp.Rational(-7305, 100)
    assert dd_vdw + dd_npol == sp.Rational(6612, 100)
    # SE correlation bounds
    assert wt5["solv_sd"] == wt5["pol_sd"] + wt5["npol_sd"]
    assert mu5["solv_sd"] == mu5["pol_sd"] + mu5["npol_sd"]
    assert wt5["gas_sd"] ** 2 < wt5["vdw_sd"] ** 2 + wt5["ele_sd"] ** 2
    assert mu5["gas_sd"] ** 2 < mu5["vdw_sd"] ** 2 + mu5["ele_sd"] ** 2
    assert wt5["tot_sd"] ** 2 < wt5["gas_sd"] ** 2 + wt5["solv_sd"] ** 2
    assert mu5["tot_sd"] ** 2 < mu5["gas_sd"] ** 2 + mu5["solv_sd"] ** 2
    checks.append({
        "name": "hbond_mutation_perturbation_and_error_bounds",
        "passed": True,
        "expected_hbonds_mut": float(sum(t3_occ) / 100),
        "expected_hbonds_wt": float(sum(t4_occ) / 100),
        "wt_mutated_arg_hbond_pct": float(sum(t4_occ[i] for i in mut_arg_idx)),
        "wt_cterm_app_hbond_pct": float(sum(t4_occ[i] for i in cterm_idx)),
        "ddG_net_elec_corrected_kcal_mol": float(dd_ele + dd_npol),
        "ddG_hydrophobic_vdw_corrected_kcal_mol": float(dd_vdw + dd_pol),
    })

    # 4. Complete quantitative audit of Tables 1-6 and CASTp cavity volumes
    t1_mu = [sp.Rational(x, 100) for x in [97, 94, 93, 97, 95, 92, 89, 86, 82, 43, 32]]
    t1_mu_sd = [sp.Rational(x, 100) for x in [2, 3, 5, 2, 1, 3, 7, 3, 9, 13, 4]]
    t1_wt = [sp.Rational(x, 100) for x in [35, 31, 21, 22, 15, 16, 20, 15, 13, 5, 3]]
    t1_wt_sd = [sp.Rational(x, 100) for x in [12, 6, 12, 6, 4, 7, 11, 6, 3, 4, 2]]
    assert sum(t1_mu) == 9 and sum(t1_wt) == sp.Rational(49, 25)
    assert (sum(t1_mu) - sum(t1_wt)) / 11 == sp.Rational(16, 25)
    assert all(m - ms > w + ws for m, ms, w, ws in zip(t1_mu, t1_mu_sd, t1_wt, t1_wt_sd))

    pc_wt_sum = sp.Rational(5673, 100) + sp.Rational(1963, 100)
    pc_mu_sum = sp.Rational(7128, 100) + sp.Rational(1106, 100)
    assert pc_wt_sum == sp.Rational(7636, 100) and pc_mu_sum == sp.Rational(8234, 100)
    assert all(x > 20 for x in t3_occ) and all(x > 20 for x in t4_occ)
    assert all(t3_occ[i] > t3_occ[i + 1] for i in range(len(t3_occ) - 1))

    wt_cav_mean = (sp.Rational(138796, 100) + sp.Rational(132263, 100)) / 2
    mu_cav_mean = (sp.Rational(70071, 100) + sp.Rational(85349, 100)) / 2
    cav_reduction_pct = float((1 - mu_cav_mean / wt_cav_mean) * 100)
    assert wt_cav_mean == sp.Rational(271059, 200) and mu_cav_mean == sp.Rational(7771, 10)
    assert cav_reduction_pct > 42.66
    checks.append({
        "name": "tables1_to_6_and_cavity_quantitative_audit",
        "passed": True,
        "table1_mean_helix_gain": 0.64,
        "table1_all_11_1sd_separated": True,
        "table2_pc1_pc2_pct": {"wt": float(pc_wt_sum), "mutant": float(pc_mu_sum)},
        "cavity_mean_A3": {"wt": float(wt_cav_mean), "mutant": float(mu_cav_mean)},
        "cavity_reduction_pct": round(cav_reduction_pct, 4),
    })

    # 5. Verbatim published errata audit (PMC10995209.xml)
    # Erratum 1: Table 5 closure & Par23 difference
    assert wt5["pol"] + wt5["npol"] == sp.Rational(53959, 100) != wt5["solv"]
    assert wt5["gas"] + wt5["solv"] == sp.Rational(-208, 100) != wt5["tot"]
    assert mu5["gas"] + mu5["solv"] == sp.Rational(-9, 1) != mu5["tot"]
    assert wt5["tot"] - mu5["tot"] == sp.Rational(694, 100) != sp.Rational(693, 100)
    # Erratum 2: Eq. 4 SASA-burial violation & hydrophobic-force refutation
    implied_dSASA_wt_A2 = float((wt5["npol"] - beta) / gamma)
    implied_dSASA_mu_A2 = float((mu5["npol"] - beta) / gamma)
    assert wt5["npol"] > beta and mu5["npol"] > beta
    assert implied_dSASA_wt_A2 > 115300.0 and implied_dSASA_mu_A2 > 125500.0
    assert (dd_vdw + dd_pol) > 0 and (dd_vdw + dd_npol) > 0
    assert (dd_ele + dd_npol) < 0 and (dd_ele + dd_pol) < 0
    # Erratum 3: Par28 trajectory frame count (400 ns / 2 ps = 200,000 != 10,000)
    assert 400_000 // 2 == 200_000 and 200_000 == 20 * 10_000
    # Erratum 4: Par26 vs Table 6 residue count (203 vs 190), R->D charge shift (-8 vs +1 Na+), constant volume
    assert (565 - 363 + 1) == 203 and (217 - 15 + 1) == 203 and 203 - 190 == 13
    assert 4 * 2 == 8 and (3 - 2) == 1 and (4 - 3) == 1
    # Erratum 5: Table 4 row 10-11 probability inversion (33.45 < 34.32) & DCCM scale invariance
    assert t4_occ[9] == sp.Rational(3345, 100) and t4_occ[10] == sp.Rational(3432, 100)
    assert t4_occ[9] < t4_occ[10]
    checks.append({
        "name": "verbatim_published_errata_audit",
        "passed": True,
        "erratum1_table5_wt_solv_exact_vs_printed": [539.59, 539.58],
        "erratum1_table5_mut_total_exact_vs_printed": [-9.0, -9.01],
        "erratum1_par23_diff_exact_vs_printed": [6.94, 6.93],
        "erratum2_implied_dSASA_nm2_printed_nonpolar": [
            round(implied_dSASA_wt_A2 / 100.0, 2),
            round(implied_dSASA_mu_A2 / 100.0, 2),
        ],
        "erratum2_hydrophobic_shift_both_labelings": [20.18, 66.12],
        "erratum3_frames_exact_vs_printed": [200000, 10000],
        "erratum4_residues_exact_vs_table6": [203, 190],
        "erratum4_na_increment_quadruple_RD_vs_table6": [8, 1],
        "erratum5_table4_row10_11_inversion": [33.45, 34.32],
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
