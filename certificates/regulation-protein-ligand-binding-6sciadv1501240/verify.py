#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Hydrogen-Bond Pairing Principle & Thermodynamic Partition Inversion
Problem ID: regulation-protein-ligand-binding-6sciadv1501240
Source: Chen D, Oezguen N, Urvil P, Ferguson C, Dann SM, Savidge TC (2016),
        Science Advances 2, e1501240 (DOI: 10.1126/sciadv.1501240, PMID: 27051863).
"""
import hashlib
import json
from itertools import permutations
from pathlib import Path
import sympy as sp


def main() -> None:
    k, Hw, Hp, Hl, Ha, Hb, Hc = sp.symbols("k Hw Hp Hl Ha Hb Hc", real=True)
    D1, D2, A1, A2 = sp.symbols("D1 D2 A1 A2", real=True)

    # 1. Eqs. (4), (6), (7): Bilinear pairing thermodynamics & cycle consistency
    U = lambda d, a: -k * d * a
    dG_ex = sp.expand((U(D1, A1) + U(D2, A2)) - (U(D2, A1) + U(D1, A2)))
    assert sp.simplify(dG_ex - (-k * (D2 - D1) * (A2 - A1))) == 0

    dG_comp = k * (Hw - Hp) * (Hb - Ha)  # Eq. (6)
    dG_hb = k * (Hw - Hp) * (Hl - Hw)    # Eq. (7)
    # Specializing Eq. (4) to (Hw, Hp, Hw, Hl) recovers Eq. (7) identically
    assert sp.simplify(dG_ex.subs({D1: Hw, D2: Hp, A1: Hw, A2: Hl}) - dG_hb) == 0
    # Eq. (6) is the exact thermodynamic difference of Eq. (7)
    assert sp.simplify(dG_hb.subs(Hl, Hb) - dG_hb.subs(Hl, Ha) - dG_comp) == 0
    # Cocycle / Hess path-independence and antisymmetry
    assert sp.simplify(dG_comp + k * (Hw - Hp) * (Hc - Hb) - k * (Hw - Hp) * (Hc - Ha)) == 0
    assert sp.simplify(dG_comp + k * (Hw - Hp) * (Ha - Hb)) == 0

    # Unique calibration k = 1/Hw from nonpolar site Hp = 0 (Fig. 2)
    sol_k = sp.solve(sp.Eq(dG_comp.subs(Hp, 0), Hb - Ha), k)
    assert sol_k == [1 / Hw]
    dG_hb_cal = dG_hb.subs(k, 1 / Hw)
    assert sp.simplify(dG_hb_cal.subs(Hp, 0) - (Hl - Hw)) == 0
    assert sp.simplify(dG_hb_cal.subs(Hl, 0) - (Hp - Hw)) == 0
    assert sp.simplify(dG_hb_cal.subs({Hp: 0, Hl: 0}) - (-Hw)) == 0

    # Sensitivity & hyperbolic saddle-point Hessian at (Hw, Hw)
    d_dG_dHl = sp.diff(dG_hb, Hl)
    assert sp.simplify(d_dG_dHl - k * (Hw - Hp)) == 0
    H_mat = sp.hessian(dG_hb, (Hp, Hl))
    assert H_mat == sp.Matrix([[0, -k], [-k, 0]])
    assert sp.simplify(H_mat.det() - (-k**2)) == 0

    # 2. Multi-site assortative s-s/w-w optimality (n = 4 check over all 4! = 24 permutations)
    D_vals = [sp.Rational(1, 1), sp.Rational(3, 1), sp.Rational(7, 1), sp.Rational(15, 1)]
    A_vals = [sp.Rational(2, 1), sp.Rational(5, 1), sp.Rational(9, 1), sp.Rational(20, 1)]
    k_pos = sp.Rational(100, 702)
    assort_E = sum(-k_pos * D_vals[i] * A_vals[i] for i in range(4))
    for perm in permutations(range(4)):
        perm_E = sum(-k_pos * D_vals[i] * A_vals[perm[i]] for i in range(4))
        if perm == (0, 1, 2, 3):
            assert perm_E == assort_E
        else:
            assert assort_E < perm_E

    # 3. Materials & Methods Eqs. (M4), (M6)-(M9): Two-solvent 2x2 inversion & Hammett response
    EO, EH, fO, fH, EOH, EOH_oct = sp.symbols("EO EH fO fH EOH EOH_oct", real=True)
    # Eq. (M9) identity
    lhs_M9 = (EO + EH) - (fO * EO + fH * EH) / fO
    rhs_M9 = EH * (1 - fH / fO)
    assert sp.simplify(lhs_M9 - rhs_M9) == 0
    # Exact 2x2 linear system solution (unique iff fO != fH)
    A_sys = sp.Matrix([[1, 1], [fO, fH]])
    assert sp.simplify(A_sys.det() - (fH - fO)) == 0
    sol_2x2 = sp.linsolve((A_sys, sp.Matrix([EOH, EOH_oct])), (EO, EH))
    EO_sol, EH_sol = list(sol_2x2)[0]
    assert sp.simplify(EH_sol - (fO * EOH - EOH_oct) / (fO - fH)) == 0
    assert sp.simplify(EO_sol - (EOH_oct - fH * EOH) / (fO - fH)) == 0
    # Hammett substituent affinity shift (Eq. M4 + Eq. 7)
    E0, rho, sigma = sp.symbols("E0 rho sigma", real=True)
    hammett_shift = sp.expand(dG_hb.subs(Hl, E0 + rho * sigma) - dG_hb.subs(Hl, E0))
    assert sp.simplify(hammett_shift - k * rho * (Hw - Hp) * sigma) == 0

    # 4. Quantitative experimental benchmarks (Fig. 3 scytalone dehydratase, Fig. 9E KSI, Table 2 all 36 rows)
    Hw_val = sp.Rational(702, 100)
    k_val = 1 / Hw_val
    # Scytalone dehydratase inhibitors 1 & 2 (Fig. 3A-B)
    dG_sd_comp = sp.simplify(dG_comp.subs({k: k_val, Hw: Hw_val, Hp: sp.Rational(216, 10), Ha: 0, Hb: 16}))
    assert dG_sd_comp == -sp.Rational(432, 13)
    dG_sd_inh2 = sp.simplify(dG_hb.subs({k: k_val, Hw: Hw_val, Hp: sp.Rational(216, 10), Hl: 16}))
    dG_sd_inh1 = sp.simplify(dG_hb.subs({k: k_val, Hw: Hw_val, Hp: sp.Rational(216, 10), Hl: 0}))
    assert dG_sd_inh2 == -sp.Rational(24246, 1300) and dG_sd_inh2 < 0
    assert dG_sd_inh1 == sp.Rational(1458, 100) and dG_sd_inh1 > 0
    assert sp.simplify(dG_sd_inh2 - dG_sd_inh1 - dG_sd_comp) == 0
    dG_sd_total = dG_sd_comp + sp.Rational(74, 10)  # +7.4 kJ/mol rotor restriction
    assert dG_sd_total == -sp.Rational(3358, 130)
    assert abs(float(dG_sd_total) - (-25.6)) < 0.25

    # Ketosteroid isomerase (KSI) aqueous reference barrier reduction bound (Fig. 9E)
    H_enz, H_W2, H_GS, H_TS = sp.symbols("H_enz H_W2 H_GS H_TS", positive=True)
    dG_enz = k * (0 - H_enz) * (H_TS - H_GS)
    dG_ref = k * (0 - H_W2) * (H_TS - H_GS)
    assert sp.simplify(dG_ref / dG_enz - H_W2 / H_enz) == 0
    ksi_bound = -sp.Rational(613, 100) * sp.Rational(1404, 100) / 22
    assert ksi_bound == -sp.Rational(215163, 55000)
    assert ksi_bound < -sp.Rational(391, 100)

    # All 36 ionic H-bond competing processes in Table 2 (A + B <-> C + D, dH = (EA + EB) - (EC + ED) < 0)
    table2_rows = [
        (231, 386, 218, 598, -199), (290, 386, 218, 650, -192), (320, 386, 218, 720, -232),
        (210, 386, 218, 395, -17),  (190, 386, 170, 598, -192), (200, 386, 170, 650, -234),
        (160, 386, 170, 395, -19),  (130, 386, 150, 598, -232), (370, 386, 211, 598, -53),
        (386, 420, 211, 650, -55),  (200, 386, 211, 395, -20),  (320, 598, 231, 720, -33),
        (231, 395, 210, 598, -182), (200, 598, 190, 650, -42),  (190, 395, 160, 598, -173),
        (370, 395, 200, 598, -33),  (320, 650, 290, 720, -40),  (290, 395, 210, 650, -175),
        (200, 395, 160, 650, -215), (395, 420, 200, 650, -35),  (320, 395, 210, 720, -215),
        (200, 218, 170, 290, -42),  (130, 218, 150, 231, -33),  (211, 231, 218, 370, -146),
        (211, 290, 218, 420, -137), (200, 231, 190, 290, -49),  (200, 231, 210, 370, -149),
        (200, 210, 160, 290, -40),  (200, 290, 210, 420, -140), (130, 170, 150, 190, -40),
        (190, 211, 170, 370, -139), (200, 211, 170, 420, -179), (200, 370, 190, 420, -40),
        (190, 200, 160, 370, -140), (200, 200, 160, 420, -180), (130, 211, 150, 370, -179),
    ]
    assert len(table2_rows) == 36
    for ea, eb, ec, ed, dh in table2_rows:
        assert (ea + eb) - (ec + ed) == dh and dh < 0

    payload = {
        "problem_id": "regulation-protein-ligand-binding-6sciadv1501240",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "hbond_pairing_thermodynamics_cycle_and_saddle_hessian",
                "eq4_exchange": "-k * (D2 - D1) * (A2 - A1)",
                "unique_k_calibration_from_fig2": "k = 1 / H_W",
                "hessian_det_at_Hw_Hw": "-k^2 < 0 (strict hyperbolic saddle point)",
                "boundary_laws": "dG_HB(0, Hl) = Hl - Hw, dG_HB(Hp, 0) = Hp - Hw, dG_HB(0, 0) = -Hw",
                "ok": True,
            },
            {
                "name": "multi_site_assortative_rearrangement_optimality",
                "n_sites_exhaustive_perm_check": 4,
                "permutations_verified": 24,
                "unique_global_minimizer": "assortative s-s/w-w pairing",
                "ok": True,
            },
            {
                "name": "two_solvent_partition_inversion_and_hammett_shift",
                "eq_M9_verified": "E_OH - E_OH^oct / f_O = E_H * (1 - f_H / f_O)",
                "identifiability_criterion": "det = f_H - f_O != 0",
                "hammett_affinity_slope_wrt_sigma": "k * rho * (H_W - H_P) (reverses sign across H_P = H_W)",
                "ok": True,
            },
            {
                "name": "experimental_benchmarks_and_table2_36_row_audit",
                "scytalone_dehydratase_eq6_kJ_mol": "-432/13 ~= -33.2308 (total with rotor cost -3358/130 ~= -25.83 vs exp -25.6)",
                "ksi_fig9e_aqueous_bound_kcal_mol": "-215163/55000 ~= -3.91205 < -3.91",
                "table2_halide_exchanges_verified": "36/36 exact matches, all dH < 0",
                "ok": True,
            },
        ],
    }
    raw = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
    (Path(__file__).parent / "certificate.json").write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"OK {payload['problem_id']} sha256={payload['sha256'][:16]}")


if __name__ == "__main__":
    main()
