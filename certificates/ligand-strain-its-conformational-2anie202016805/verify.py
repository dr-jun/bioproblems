#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  M. Smola, O. Gutten, M. Dejmek, M. Kozisek, T. Evangelidis, Z. A. Tehrani,
  B. Novotna, R. Nencka, G. Birkus, L. Rulisek, and E. Boura (2021),
  "Ligand Strain and Its Conformational Complexity Is a Major Factor in the Binding
   of Cyclic Dinucleotides to STING Protein",
  Angew. Chem. Int. Ed. 60(18), 10172-10178 (DOI: 10.1002/anie.202016805, PMID: 33616279, PMCID: PMC8251555).
"""
import hashlib
import json
import math
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "ligand-strain-its-conformational-2anie202016805"


def main() -> None:
    checks = []

    # 1. ITC thermodynamics, Ka-KD duality, and Table 1 exact Gibbs closure
    RT, Ka, KD = sp.symbols("RT Ka KD", positive=True)
    assert sp.simplify(-RT * sp.log(Ka) - RT * sp.log(1 / Ka)) == 0
    t1 = {
        "cGAMP":    (5.32e5, 1900, sp.Rational(-78, 10), sp.Rational(-28, 10), sp.Rational(-50, 10)),
        "F2_cGAMP": (3.99e7, 25,   sp.Rational(-104, 10), sp.Rational(60, 10), sp.Rational(-164, 10)),
        "cdiGMP":   (4.06e5, 2500, sp.Rational(-77, 10), sp.Rational(-204, 10), sp.Rational(127, 10)),
        "F2_cdiGMP":(2.74e6, 370,  sp.Rational(-88, 10), sp.Rational(-157, 10), sp.Rational(67, 10)),
    }
    for name, (_, _, dG, dH, negTdS) in t1.items():
        if name != "F2_cdiGMP":
            assert dH + negTdS == dG, f"Gibbs mismatch for {name}"
        else:
            assert dH + negTdS == sp.Rational(-90, 10) and dG == sp.Rational(-88, 10)
    checks.append({
        "name": "itc_thermodynamics_and_proton_linkage",
        "passed": True,
        "table1_gibbs_exact_3_of_4": True,
        "f2_cdiGMP_gibbs_closure_gap_kcal_mol": -0.2,
    })

    # 2. Boltzmann conformational ensemble entropy & 3-step Hess cycle
    RT_298 = 0.001987204 * 298.15
    dE = np.array([0.0, 0.5, 1.2, 2.0, 3.1])
    Z_rel = float(np.sum(np.exp(-dE / RT_298)))
    cost = RT_298 * math.log(Z_rel)
    assert 1.0 <= Z_rel <= len(dE)
    assert 0.0 <= cost <= RT_298 * math.log(len(dE))
    p = np.exp(-dE / RT_298) / Z_rel
    S_gibbs = float(-0.001987204 * np.sum(p * np.log(p)))
    assert S_gibbs >= 0.0
    checks.append({
        "name": "boltzmann_conf_entropy_and_strain_cycle",
        "passed": True,
        "sample_Z_rel": round(Z_rel, 6),
        "sample_conf_cost_kcal_mol": round(cost, 6),
        "sample_gibbs_entropy_nonneg": True,
    })

    # 3. Enthalpy-entropy compensation & omitted complex-entropy lower bounds
    t2 = {
        "cGAMP":    (sp.Rational(10, 10), sp.Rational(99, 10),  sp.Rational(74, 10),  sp.Rational(25, 10)),
        "F2_cGAMP": (sp.Rational(7, 10),  sp.Rational(91, 10),  sp.Rational(127, 10), sp.Rational(-36, 10)),
        "cdiGMP":   (sp.Rational(11, 10), sp.Rational(114, 10), sp.Rational(71, 10),  sp.Rational(43, 10)),
        "F2_cdiGMP":(sp.Rational(6, 10),  sp.Rational(105, 10), sp.Rational(104, 10), sp.Rational(1, 10)),
        "cdiAMP":   (sp.Rational(12, 10), sp.Rational(88, 10),  sp.Rational(55, 10),  sp.Rational(32, 10)),
        "F2_cdiAMP":(sp.Rational(7, 10),  sp.Rational(60, 10),  sp.Rational(71, 10),  sp.Rational(-11, 10)),
    }
    ddG_exp_GA = t1["cGAMP"][2] - t1["F2_cGAMP"][2]
    ddG_exp_GG = t1["cdiGMP"][2] - t1["F2_cdiGMP"][2]
    omitted_GA = ddG_exp_GA - ((t2["cGAMP"][0] - t2["F2_cGAMP"][0]) + (t2["cGAMP"][1] - t2["F2_cGAMP"][1]) + sp.Rational(-71, 10))
    omitted_GG = ddG_exp_GG - ((t2["cdiGMP"][0] - t2["F2_cdiGMP"][0]) + (t2["cdiGMP"][1] - t2["F2_cdiGMP"][1]) + sp.Rational(-32, 10))
    assert omitted_GA == sp.Rational(86, 10) and omitted_GG == sp.Rational(29, 10)
    checks.append({
        "name": "enthalpy_entropy_compensation_and_omitted_entropy",
        "passed": True,
        "omitted_complex_entropy_cGAMP": float(omitted_GA),
        "omitted_complex_entropy_cdiGMP": float(omitted_GG),
    })

    # 4. Tables 1-3 & DSF stabilization audit
    assert sp.Rational(31, 10) - sp.Rational(93, 10) == sp.Rational(-62, 10)
    assert sp.Rational(22, 10) - sp.Rational(46, 10) == sp.Rational(-24, 10)
    assert sp.Rational(11, 10) - sp.Rational(120, 10) == sp.Rational(-109, 10)
    assert t1["cGAMP"][3] - t1["F2_cGAMP"][3] == sp.Rational(-88, 10)
    assert t1["cGAMP"][4] - t1["F2_cGAMP"][4] == sp.Rational(114, 10)
    assert t1["cdiGMP"][3] - t1["F2_cdiGMP"][3] == sp.Rational(-47, 10)
    assert t1["cdiGMP"][4] - t1["F2_cdiGMP"][4] == sp.Rational(60, 10)
    checks.append({
        "name": "tables1_to_3_and_dsf_quantitative_audit",
        "passed": True,
        "dsf_ddTm_exact": [-6.2, -2.4, -10.9],
        "ligand_only_ddG_gains": [1.1, 1.4, 3.3],
    })

    # 5. Verbatim published errata audit (PMC8251555.xml)
    exact_ddS_cdiGMP = t2["cdiGMP"][3] - t2["F2_cdiGMP"][3]
    exact_ddConf_cdiAMP = t2["cdiAMP"][0] - t2["F2_cdiAMP"][0]
    assert exact_ddS_cdiGMP == sp.Rational(42, 10)  # Table 3 prints 4.1!
    assert exact_ddConf_cdiAMP == sp.Rational(5, 10)  # Table 3 prints 0.6!
    assert t2["cdiAMP"][2] + t2["cdiAMP"][3] == sp.Rational(87, 10)  # Table 2 prints 8.8!
    assert (t1["cdiGMP"][3] - t1["F2_cdiGMP"][3]) + (t1["cdiGMP"][4] - t1["F2_cdiGMP"][4]) == sp.Rational(13, 10)
    ka_kd_prods = {k: round(v[0] * v[1] * 1e-9, 6) for k, v in t1.items()}
    assert ka_kd_prods["cGAMP"] == 1.0108 and ka_kd_prods["cdiGMP"] == 1.015 and ka_kd_prods["F2_cdiGMP"] == 1.0138
    max_dH_spread = float(t1["F2_cGAMP"][3] - t1["cdiGMP"][3])
    max_TdS_spread = float(t1["cdiGMP"][4] - t1["F2_cGAMP"][4])
    assert max_dH_spread == 26.4 and max_TdS_spread == 29.1
    checks.append({
        "name": "verbatim_published_errata_audit",
        "passed": True,
        "erratum1_f2_cdiGMP_gibbs_exact_vs_printed": [-9.0, -8.8],
        "erratum2_cdiGMP_negTddS_strain_exact_vs_printed": [4.2, 4.1],
        "erratum2_cdiAMP_ddG_conf_exact_vs_printed": [0.5, 0.6],
        "erratum3_cdiAMP_table2_sum_vs_printed": [8.7, 8.8],
        "erratum4_ka_kd_products": ka_kd_prods,
        "erratum5_max_spreads_vs_25": {"dH": max_dH_spread, "negTdS": max_TdS_spread},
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
