#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Structure-Based Deep Fusion Protein-Ligand Binding Affinity
Problem ID: improved-protein-ligand-binding-acsjcim0c01306
Source: Jones D, Kim H, Zhang X, Zemla A, Stevenson G, Bennett WD, Kirshner D, Wong S,
        Lightstone F, Allen JE (2021), J. Chem. Inf. Model., DOI 10.1021/acs.jcim.0c01306
        (arXiv:2005.07704, PMID:33754707).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    # 1. Softsign activation regularity (SI Eq. 4) & formal audit of the paper's SI Eq. 4 erratum
    x = sp.Symbol("x", real=True)
    xp = sp.Symbol("xp", positive=True)
    xn = sp.Symbol("xn", negative=True)

    softsign_pos = xp / (1 + xp)
    softsign_neg = xn / (1 - xn)
    d_pos = sp.simplify(sp.diff(softsign_pos, xp))
    d_neg = sp.simplify(sp.diff(softsign_neg, xn))
    assert sp.simplify(d_pos - 1 / (1 + xp) ** 2) == 0
    assert sp.simplify(d_neg - 1 / (1 - xn) ** 2) == 0
    assert sp.limit(d_pos, xp, 0, dir="+") == 1
    assert sp.limit(d_neg, xn, 0, dir="-") == 1
    assert sp.limit(softsign_pos, xp, sp.oo) == 1
    assert sp.limit(softsign_neg, xn, -sp.oo) == -1
    assert sp.simplify(softsign_neg.subs(xn, -xp) + softsign_pos) == 0

    # Erratum in SI Eq. 4 text: literally prints Softsign as "1/1 + |x|"
    # Literally 1/1 + |x| = 1 + |x| fails boundedness in (-1, 1); even 1/(1+|x|) fails oddness & f(0)=0
    printed_at_0 = sp.Rational(1, 1) + abs(0)
    printed_at_2 = sp.Rational(1, 1) + abs(2)
    paren_at_0 = sp.Rational(1, 1 + abs(0))
    paren_at_m1 = sp.Rational(1, 1 + abs(-1))
    paren_at_p1 = sp.Rational(1, 1 + abs(1))
    assert printed_at_0 == 1 and printed_at_2 == 3
    assert paren_at_0 == 1 and paren_at_m1 == sp.Rational(1, 2) and paren_at_m1 != -paren_at_p1

    # 2. Outer & inner edge network (SI Eqs. 3-4) linearity, threshold nesting (Sec. 2.3), & contraction
    Theta, a, b = sp.symbols("Theta a b", real=True)
    h1_i, h2_i, h1_1, h2_1, h1_2, h2_2, w1, w2 = sp.symbols(
        "h1_i h2_i h1_1 h2_1 h1_2 h2_2 w1 w2", real=True
    )
    fe_comb = Theta * (a * h1_i + b * h2_i) + (a * h1_1 + b * h2_1) * w1 + (a * h1_2 + b * h2_2) * w2
    fe_1 = Theta * h1_i + h1_1 * w1 + h1_2 * w2
    fe_2 = Theta * h2_i + h2_1 * w1 + h2_2 * w2
    assert sp.simplify(fe_comb - (a * fe_1 + b * fe_2)) == 0

    alpha_c = sp.Rational(3, 2)   # 1.5 A covalent threshold (Sec. 2.3)
    alpha_nc = sp.Rational(9, 2)  # 4.5 A non-covalent threshold (Sec. 2.3)
    d_cov = sp.Rational(14, 10)   # 1.4 A covalent C-C bond
    d_nc = sp.Rational(3, 1)      # 3.0 A non-covalent contact
    assert 0 < d_cov < alpha_c < d_nc < alpha_nc

    def softsign_rat(v: sp.Rational) -> sp.Rational:
        return v / (1 + abs(v))

    # Concrete inner edge network f_theta(e) = phi(2 * phi(e)) on d_cov=1.4 A and d_nc=3.0 A
    w_cov = softsign_rat(2 * softsign_rat(d_cov))
    w_nc = softsign_rat(2 * softsign_rat(d_nc))
    assert abs(w_cov) < 1 and abs(w_nc) < 1
    assert w_cov == sp.Rational(7, 13) and w_nc == sp.Rational(3, 5)

    # 3. Sigmoid-gated attention readout h^{K'} = sigma(p) * q (SI Eq. 5): sharp 1/4-Lipschitz gate
    z, p, q = sp.symbols("z p q", real=True)
    sig = 1 / (1 + sp.exp(-z))
    dsig = sp.diff(sig, z)
    assert sp.simplify(sp.together(dsig - sig * (1 - sig))) == 0
    assert sp.simplify(sp.together(sig + sig.subs(z, -z) - 1)) == 0
    assert sig.subs(z, 0) == sp.Rational(1, 2)
    assert dsig.subs(z, 0) == sp.Rational(1, 4)
    assert sp.simplify(sp.together(sp.Rational(1, 4) - sig * (1 - sig) - (sig - sp.Rational(1, 2)) ** 2)) == 0

    sig_p = 1 / (1 + sp.exp(-p))
    att = sig_p * q
    assert sp.simplify(sp.together(sp.diff(att, p) - sig_p * (1 - sig_p) * q)) == 0
    assert sp.simplify(sp.together(sp.diff(att, q) - sig_p)) == 0

    # 4. Convex fusion ambiguity decomposition (2-model & 3-model) and optimal weight identity
    w, e1, e2 = sp.symbols("w e1 e2", real=True)
    err_fused = (w * e1 + (1 - w) * e2) ** 2
    err_decomp = w * e1 ** 2 + (1 - w) * e2 ** 2 - w * (1 - w) * (e1 - e2) ** 2
    assert sp.simplify(err_fused - err_decomp) == 0

    w_a, w_b, y_true, y1, y2, y3 = sp.symbols("w_a w_b y_true y1 y2 y3", real=True)
    w_c = 1 - w_a - w_b
    y_bar = w_a * y1 + w_b * y2 + w_c * y3
    lhs_3 = (y_bar - y_true) ** 2
    rhs_3 = (
        w_a * (y1 - y_true) ** 2 + w_b * (y2 - y_true) ** 2 + w_c * (y3 - y_true) ** 2
        - (w_a * (y1 - y_bar) ** 2 + w_b * (y2 - y_bar) ** 2 + w_c * (y3 - y_bar) ** 2)
    )
    assert sp.simplify(lhs_3 - rhs_3) == 0

    A, B, D = sp.symbols("A B D", real=True)
    D_pos = sp.Symbol("D_pos", positive=True)
    w_opt = (D_pos + B - A) / (2 * D_pos)
    mse_w = w * A + (1 - w) * B - w * (1 - w) * D_pos
    mse_opt = w_opt * A + (1 - w_opt) * B - w_opt * (1 - w_opt) * D_pos
    assert sp.simplify(mse_w - mse_opt - D_pos * (w - w_opt) ** 2) == 0

    # 5. PDBBind 2016 core set Table 1 (crystal) & Table 3 (docking) exact rational MSE/MAE audit
    # Table 1 Crystal: SG-CNN (R+G) RMSE=1.375, MAE=1.084; 3D-CNN (R) RMSE=1.501, MAE=1.164;
    #                  Late Fusion RMSE=1.326, MAE=1.044; Mid-level Fusion RMSE=1.308, MAE=1.019
    mse_sg_crys = sp.Rational(1375, 1000) ** 2
    mse_3d_crys = sp.Rational(1501, 1000) ** 2
    mse_late_crys = sp.Rational(1326, 1000) ** 2
    mse_mid_crys = sp.Rational(1308, 1000) ** 2
    avg_mse_crys = (mse_sg_crys + mse_3d_crys) / 2
    assert mse_mid_crys < mse_late_crys < mse_sg_crys < avg_mse_crys < mse_3d_crys
    msd_crys = 4 * (avg_mse_crys - mse_late_crys)
    assert msd_crys == sp.Rational(1254148, 1000000)
    w_opt_crys = (msd_crys + mse_3d_crys - mse_sg_crys) / (2 * msd_crys)
    assert 0 < w_opt_crys < 1
    mae_sg_crys, mae_3d_crys, mae_late_crys, mae_mid_crys = (
        sp.Rational(1084, 1000),
        sp.Rational(1164, 1000),
        sp.Rational(1044, 1000),
        sp.Rational(1019, 1000),
    )
    assert mae_mid_crys < mae_late_crys < (mae_sg_crys + mae_3d_crys) / 2

    # Table 3 Docking: SG-CNN RMSE=1.649, MAE=1.343; 3D-CNN RMSE=2.358, MAE=1.843;
    #                  Late Fusion RMSE=1.701, MAE=1.340
    mse_sg_dock = sp.Rational(1649, 1000) ** 2
    mse_3d_dock = sp.Rational(2358, 1000) ** 2
    mse_late_dock = sp.Rational(1701, 1000) ** 2
    avg_mse_dock = (mse_sg_dock + mse_3d_dock) / 2
    assert mse_late_dock < avg_mse_dock
    msd_dock = 4 * (avg_mse_dock - mse_late_dock)
    assert msd_dock == sp.Rational(4985126, 1000000)
    w_opt_dock = (msd_dock + mse_3d_dock - mse_sg_dock) / (2 * msd_dock)
    assert 0 < w_opt_dock < 1
    mse_opt_dock = w_opt_dock * mse_sg_dock + (1 - w_opt_dock) * mse_3d_dock - w_opt_dock * (1 - w_opt_dock) * msd_dock
    assert mse_opt_dock < mse_sg_dock < mse_late_dock < avg_mse_dock
    assert sp.Rational(1340, 1000) < (sp.Rational(1343, 1000) + sp.Rational(1843, 1000)) / 2

    payload = {
        "problem_id": "improved-protein-ligand-binding-acsjcim0c01306",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "softsign_regularity_and_si_eq4_erratum",
                "corrected_formula": "x / (1 + |x|)",
                "paper_printed_erratum": "1/1 + |x|",
                "derivative_at_0": 1,
                "printed_at_2": int(printed_at_2),
                "parenthesized_at_0": int(paren_at_0),
                "ok": True,
            },
            {
                "name": "outer_inner_edge_network_stability",
                "alpha_covalent_A": "3/2",
                "alpha_noncovalent_A": "9/2",
                "sample_w_cov": str(w_cov),
                "sample_w_nc": str(w_nc),
                "linearity_residual": 0,
                "ok": True,
            },
            {
                "name": "sigmoid_attention_gate_lipschitz",
                "sigma_0": "1/2",
                "max_derivative": "1/4",
                "symmetry_residual": 0,
                "lipschitz_identity_residual": 0,
                "ok": True,
            },
            {
                "name": "convex_fusion_ambiguity_decomposition",
                "two_model_residual": 0,
                "three_model_residual": 0,
                "optimal_weight_square_residual": 0,
                "ok": True,
            },
            {
                "name": "pdbbind2016_table1_table3_fusion_audit",
                "crystal_implied_msd": str(msd_crys),
                "crystal_w_opt": f"{float(w_opt_crys):.6f}",
                "docking_implied_msd": str(msd_dock),
                "docking_w_opt": f"{float(w_opt_dock):.6f}",
                "docking_opt_rmse": f"{float(sp.sqrt(mse_opt_dock)):.6f}",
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
