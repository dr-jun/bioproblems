#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  S. T. Sowa, M. Kücükdisli, Y. Mostinski, D. A. Schaller, C. S. Vinagreiro,
  D. Cirillo, C. Bosetti, S. A. Brinch, K. van Laar, A. Wegert, R. G. G. Leenders,
  S. Krauss, J. Waaler, A. Volkamer, L. Lehtiö, and M. Nazaré (2025),
  "Deconstruction of Dual-Site Tankyrase Inhibitors Provides Insights into Binding Energetics
   and Suggests Critical Hotspots for Ligand Optimization",
  J. Med. Chem. 68(7), 7263-7279 (DOI: 10.1021/acs.jmedchem.4c02845, PMID: 40134122, PMCID: PMC11997991).
"""
import hashlib
import json
import math
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "deconstruction-dual-site-tankyrase-medchem4c02845"
KJ_PER_KCAL = sp.Rational(4184, 1000)
R_KJ = 8.314462618e-3  # kJ / (mol K)
T_CALC = 298.0
T_ASSAY = 295.15  # 22 deg C (P32)
RT_298 = R_KJ * T_CALC


def le_exact(dg_kj: sp.Rational, n_ha: int) -> sp.Rational:
    return (-dg_kj / KJ_PER_KCAL) / n_ha


def main() -> None:
    checks = []

    # 1. Gibbs-affinity conversion, unit invariance, Cheng-Prusoff invariance, temperature sensitivity
    RT, Ki1, Ki2, c, IC50_1, IC50_2, S, Km = sp.symbols(
        "RT Ki1 Ki2 c IC50_1 IC50_2 S Km", positive=True
    )
    ddG_ki = RT * sp.log(Ki2) - RT * sp.log(Ki1)
    assert sp.simplify(ddG_ki - (-RT * sp.log(Ki1 / Ki2))) == 0
    assert sp.simplify((RT * sp.log(c * Ki2) - RT * sp.log(c * Ki1)) - ddG_ki) == 0
    cp1 = IC50_1 / (1 + S / Km)
    cp2 = IC50_2 / (1 + S / Km)
    assert sp.simplify((cp1 / cp2) - (IC50_1 / IC50_2)) == 0
    assert sp.simplify(
        (RT * sp.log(cp2) - RT * sp.log(cp1)) - (RT * sp.log(IC50_2) - RT * sp.log(IC50_1))
    ) == 0
    temp_rel_shift = (T_CALC - T_ASSAY) / T_CALC
    assert abs(temp_rel_shift - 0.009563758) < 1e-6
    checks.append({
        "name": "gibbs_affinity_and_cheng_prusoff",
        "passed": True,
        "rt_298K_kj_mol": round(RT_298, 6),
        "cheng_prusoff_fold_potency_invariant": True,
        "assay_22C_vs_298K_relative_shift": round(temp_rel_shift, 6),
    })

    # 2. Ligand Efficiency weighted-average, dilution/enrichment criterion, and linked-fragment LE law
    dG1, dG2, dGf = sp.symbols("dG1 dG2 dGf", real=True)
    n1, dN, n2 = sp.symbols("n1 dN n2", positive=True)
    LE = lambda dg, n: (-dg / KJ_PER_KCAL) / n
    lhs_grow = LE(dG2, n1 + dN)
    rhs_grow = (n1 / (n1 + dN)) * LE(dG1, n1) + (dN / (n1 + dN)) * LE(dG2 - dG1, dN)
    assert sp.simplify(lhs_grow - rhs_grow) == 0
    dGlink_sym = dGf - dG1 - dG2
    lhs_link = LE(dGf, n1 + n2)
    rhs_link = (
        (n1 / (n1 + n2)) * LE(dG1, n1)
        + (n2 / (n1 + n2)) * LE(dG2, n2)
        - dGlink_sym / (KJ_PER_KCAL * (n1 + n2))
    )
    assert sp.simplify(lhs_link - rhs_link) == 0
    checks.append({
        "name": "ligand_efficiency_weighted_average_and_dilution",
        "passed": True,
        "growth_weighted_average_exact": True,
        "linked_le_superadditivity_identity_exact": True,
    })

    # Table 1 data: (nHA, Ki_uM, dG_pub_kJ, LE_pub)
    t1 = {
        "1":  (33, sp.Rational(53, 1000),  sp.Rational(-415, 10), sp.Rational(30, 100)),
        "3a": (26, sp.Rational(91, 100),   sp.Rational(-345, 10), sp.Rational(32, 100)),
        "3b": (22, sp.Rational(62, 10),    sp.Rational(-297, 10), sp.Rational(32, 100)),
        "3c": (17, sp.Rational(23, 1),     sp.Rational(-265, 10), sp.Rational(38, 100)),
        "3d": (16, sp.Rational(27, 1),     sp.Rational(-260, 10), sp.Rational(39, 100)),
        "3e": (14, sp.Rational(46, 1),     sp.Rational(-247, 10), sp.Rational(43, 100)),
        "3f": (13, sp.Rational(41, 1),     sp.Rational(-250, 10), sp.Rational(47, 100)),
        "3g": (12, sp.Rational(37, 1),     sp.Rational(-253, 10), sp.Rational(51, 100)),
        "3h": (11, sp.Rational(89, 1),     sp.Rational(-231, 10), sp.Rational(51, 100)),
        "3i": (23, sp.Rational(27, 1),     sp.Rational(-261, 10), sp.Rational(27, 100)),
        "3j": (22, sp.Rational(74, 1),     sp.Rational(-236, 10), sp.Rational(26, 100)),
        "3k": (21, sp.Rational(146, 1),    sp.Rational(-219, 10), sp.Rational(25, 100)),
        "3l": (18, sp.Rational(1197, 1),   sp.Rational(-167, 10), sp.Rational(22, 100)),
        "3m": (17, sp.Rational(2107, 1),   sp.Rational(-153, 10), sp.Rational(22, 100)),
        "2":  (35, sp.Rational(38, 10000), sp.Rational(-480, 10), sp.Rational(33, 100)),
        "4a": (25, sp.Rational(12, 10),    sp.Rational(-337, 10), sp.Rational(33, 100)),
        "4b": (24, sp.Rational(42, 10),    sp.Rational(-307, 10), sp.Rational(31, 100)),
        "4c": (23, sp.Rational(42, 10),    sp.Rational(-307, 10), sp.Rational(32, 100)),
        "4f": (11, sp.Rational(1086, 1),   sp.Rational(-169, 10), sp.Rational(37, 100)),
    }

    # Table 2 data: (frag1, frag2, final, dG1, dG2, dGf, dGlink_pub)
    t2 = [
        ("3h", "3j", "1", sp.Rational(-231, 10), sp.Rational(-236, 10), sp.Rational(-415, 10), sp.Rational(52, 10)),
        ("3g", "3k", "1", sp.Rational(-253, 10), sp.Rational(-219, 10), sp.Rational(-415, 10), sp.Rational(57, 10)),
        ("3d", "3m", "1", sp.Rational(-260, 10), sp.Rational(-153, 10), sp.Rational(-415, 10), sp.Rational(-3, 10)),
        ("3h", "4b", "2", sp.Rational(-231, 10), sp.Rational(-307, 10), sp.Rational(-480, 10), sp.Rational(58, 10)),
        ("3g", "4c", "2", sp.Rational(-253, 10), sp.Rational(-307, 10), sp.Rational(-480, 10), sp.Rational(80, 10)),
    ]

    # Table 3 data: (nHA, Ki_uM, dG_pub_kJ, LE_pub)
    t3 = {
        "1":  (33, sp.Rational(53, 1000),  sp.Rational(-415, 10),   sp.Rational(30, 100)),
        "5":  (35, sp.Rational(88, 1000),  sp.Rational(-403, 10),   sp.Rational(28, 100)),
        "6":  (40, sp.Rational(85, 10000), sp.Rational(-4604, 100), sp.Rational(27, 100)),
        "7":  (36, sp.Rational(868, 1000), sp.Rational(-346, 10),   sp.Rational(22, 100)),
        "8":  (36, sp.Rational(10, 1000),  sp.Rational(-456, 10),   sp.Rational(30, 100)),
        "9":  (34, sp.Rational(190, 1000), sp.Rational(-383, 10),   sp.Rational(27, 100)),
        "10": (34, sp.Rational(34, 1000),  sp.Rational(-426, 10),   sp.Rational(30, 100)),
    }

    # 3. Page-Jencks / Murray-Verdonk linker energetics, effective molarity & strain lower bounds
    KiF = sp.Symbol("KiF", positive=True)
    dGl_expr = RT * sp.log(KiF) - RT * sp.log(Ki1) - RT * sp.log(Ki2)
    assert sp.simplify(dGl_expr - RT * sp.log(KiF / (Ki1 * Ki2))) == 0
    assert sp.simplify(dGl_expr - (-RT * sp.log((Ki1 * Ki2) / KiF))) == 0
    ceff_M = {}
    strain_lb_kJ = {}
    for f1, f2, fin, dg1, dg2, dgf, dgl_pub in t2:
        k1 = float(t1[f1][1]) * 1e-6
        k2 = float(t1[f2][1]) * 1e-6
        kf = float(t1[fin][1]) * 1e-6
        ceff_M[f"{f1}+{f2}->{fin}"] = round((k1 * k2) / kf, 6)
        exact_dgl = float(dgf - dg1 - dg2)
        strain_lb_kJ[f"{f1}+{f2}->{fin}"] = round(exact_dgl + 15.0, 2)
    assert t3["6"][2] - t3["1"][2] == sp.Rational(-454, 100)
    assert t3["6"][2] - t1["3h"][2] - t1["3j"][2] == sp.Rational(66, 100)
    assert t3["8"][2] - t3["1"][2] == sp.Rational(-41, 10)
    assert t3["8"][2] - t3["7"][2] == sp.Rational(-110, 10)
    checks.append({
        "name": "page_jencks_linker_energetics_and_strain_bounds",
        "passed": True,
        "effective_molarity_M": ceff_M,
        "strain_plus_torsion_lower_bound_kJ_mol": strain_lb_kJ,
        "linker_6_relief_vs_1_kJ_mol": -4.54,
        "linker_6_residual_3h_3j_penalty_kJ_mol": 0.66,
        "cis_8_vs_trans_7_gap_kJ_mol": -11.0,
    })

    # 4. Complete Tables 1-3 quantitative audit (heavy atoms, dG(298K), LE trajectories, SAR ratios)
    for f1, f2, fin, dg1, dg2, dgf, dgl_pub in t2:
        assert t1[f1][0] + t1[f2][0] == t1[fin][0]
        if (f1, f2) != ("3d", "3m"):
            assert dgf - dg1 - dg2 == dgl_pub and dgl_pub > 0
    max_dg_dev = max(
        abs(float(dg) - RT_298 * math.log(float(ki) * 1e-6))
        for _, ki, dg, _ in list(t1.values()) + list(t3.values())
    )
    assert max_dg_dev < 0.08
    ni_seq = ["1", "3a", "3b", "3c", "3d", "3e", "3f", "3g"]
    ade_seq = ["3m", "3l", "3k", "3j", "3i", "1"]
    assert all(
        le_exact(t1[a][2], t1[a][0]) < le_exact(t1[b][2], t1[b][0])
        for a, b in zip(ni_seq, ni_seq[1:])
    )
    assert all(
        le_exact(t1[a][2], t1[a][0]) < le_exact(t1[b][2], t1[b][0])
        for a, b in zip(ade_seq, ade_seq[1:])
    )
    assert t1["1"][1] / t1["2"][1] == sp.Rational(265, 19)
    assert t3["5"][1] / t3["6"][1] == sp.Rational(176, 17)
    assert t3["7"][1] / t3["8"][1] == sp.Rational(868, 10)
    assert t3["9"][1] / t3["10"][1] == sp.Rational(95, 17)
    # Check RT = 0.6 kcal/mol shortcut reproduces all 19 Figure 2 LE values to 2 decimals
    fig2_le = {k: float(v[3]) for k, v in t1.items()}
    fig2_le["3b"] = 0.33
    assert all(
        round(-0.6 * math.log(float(t1[k][1]) * 1e-6) / t1[k][0], 2) == fig2_le[k]
        for k in t1
    )
    checks.append({
        "name": "tables1_to_3_tnks2_quantitative_audit",
        "passed": True,
        "table2_heavy_atom_conservation_5_of_5": True,
        "max_dG_298K_deviation_kJ_mol": round(max_dg_dev, 4),
        "ni_exact_LE_strictly_increasing_8_step": True,
        "ade_exact_LE_strictly_increasing_on_growth_6_step": True,
        "table3_fold_ratios": {
            "5_over_6": round(float(t3["5"][1] / t3["6"][1]), 4),
            "7_over_8_cis_trans": float(t3["7"][1] / t3["8"][1]),
            "9_over_10_S_R": round(float(t3["9"][1] / t3["10"][1]), 4),
            "1_over_8": float(t3["1"][1] / t3["8"][1]),
        },
        "fig2_19_of_19_matched_by_RT_0p6_kcal": True,
    })

    # 5. Verbatim published errata audit (PMC11997991.xml & official PMC plates)
    enz_fold = t3["1"][1] / t3["6"][1]  # 106/17 = 6.2353
    cell_fold = sp.Rational(530, 71)     # 530/71 = 7.4648
    assert enz_fold == sp.Rational(106, 17) and 6.23 < float(enz_fold) < 6.24
    assert 7.46 < float(cell_fold) < 7.47
    dgl_3d_3m_printed_table = t1["1"][2] - t1["3d"][2] - t1["3m"][2]
    assert dgl_3d_3m_printed_table == sp.Rational(-2, 10)  # Table 2 & P14 print -0.3
    dgl_3d_3m_unrounded = RT_298 * math.log(0.053e-6 / (27e-6 * 2107e-6))
    assert abs(dgl_3d_3m_unrounded - (-0.1753)) < 1e-3  # also rounds to -0.2, not -0.3
    dgl_p14_c2 = sp.Rational(-474, 10) - t1["3h"][2] - t1["4b"][2]
    assert dgl_p14_c2 == sp.Rational(64, 10)  # P14 prints dG_final=-47.4 yet dG_link=+5.8
    le_c7_exact = float(le_exact(t3["7"][2], t3["7"][0]))
    le_c6_exact = float(le_exact(t3["6"][2], t3["6"][0]))
    le_c5_exact = float(le_exact(t3["5"][2], t3["5"][0]))
    assert le_c7_exact > 0.229 and float(t3["7"][3]) == 0.22
    assert le_c6_exact > 0.275 and float(t3["6"][3]) == 0.27 and le_c5_exact > 0.275 and float(t3["5"][3]) == 0.28
    shifted_t1 = [
        k for k, (ha, _, dg, le_p) in t1.items()
        if le_exact(dg, ha) < le_p - sp.Rational(5, 1000)
    ]
    assert shifted_t1 == ["3c", "3e", "3f", "3g", "3h", "4a"]
    assert t1["3d"][1] == t1["3i"][1] == 27 and t1["3d"][2] != t1["3i"][2]
    assert float(t1["3m"][1] / t1["1"][1]) > 39754.0  # Ki decreases 39755-fold, not increases
    checks.append({
        "name": "verbatim_published_errata_audit",
        "passed": True,
        "erratum1_abstract_transposed_fold_gains": {
            "enzymatic_exact_1_over_6": round(float(enz_fold), 4),
            "cellular_exact_1_over_6": round(float(cell_fold), 4),
            "abstract_printed_order": [7.5, 6.2],
        },
        "erratum2_table2_row3_3d_3m_dGlink": {
            "exact_from_table_kJ_mol": float(dgl_3d_3m_printed_table),
            "exact_from_Ki_298K_kJ_mol": round(dgl_3d_3m_unrounded, 4),
            "printed_kJ_mol": -0.3,
        },
        "erratum3_p14_compound2_dGfinal_vs_dGlink": {
            "p14_dGfinal": -47.4,
            "table1_table2_dGfinal": -48.0,
            "implied_dGlink_from_p14": float(dgl_p14_c2),
            "printed_dGlink": 5.8,
        },
        "erratum4_le_and_dG_inconsistencies": {
            "table3_c7_exact_vs_printed": [round(le_c7_exact, 4), 0.22],
            "table3_c6_exact_vs_printed": [round(le_c6_exact, 4), 0.27],
            "table1_vs_fig2_3b_LE": [0.32, 0.33],
            "table1_6_rows_shifted_by_RT_0p6": shifted_t1,
            "3d_vs_3i_same_Ki_27uM_diff_dG": [-26.0, -26.1],
        },
        "erratum5_p12_inverted_Ki_direction_and_3h_mislabeling": {
            "ade_Ki_decrease_fold_3m_to_1": round(float(t1["3m"][1] / t1["1"][1]), 2),
            "quinoline_Ki_series_uM": [4.2, 4.2, 1.2, 0.0038],
            "mislabeled_NI_fragment_in_ADE_range": "3h",
        },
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
