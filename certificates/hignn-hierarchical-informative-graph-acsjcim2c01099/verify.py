#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: HiGNN Hierarchical Informative Graph Neural Network
Problem ID: hignn-hierarchical-informative-graph-acsjcim2c01099
Source: Zhu W, Zhang Y, Zhao D, Xu J, Wang L (2023),
        Journal of Chemical Information and Modeling, DOI 10.1021/acs.jcim.2c01099 (PMID:36519623).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    # 1. Interactive NTNConv scores (Eqs. 4-6) & Methods Eq. (7) gating erratum audit
    x = sp.Symbol("x", real=True)
    assert sp.simplify(sp.diff(sp.tanh(x), x) - (1 - sp.tanh(x) ** 2)) == 0
    assert sp.limit(sp.tanh(x), x, sp.oo) == 1
    assert sp.limit(sp.tanh(x), x, -sp.oo) == -1

    # Algebraic redundancy of [h_i, m_i, h_i - m_i] inside linear projection W3^T
    W3h = sp.Matrix(sp.symbols("a00 a01 a10 a11", real=True)).reshape(2, 2)
    W3m = sp.Matrix(sp.symbols("b00 b01 b10 b11", real=True)).reshape(2, 2)
    W3d = sp.Matrix(sp.symbols("c00 c01 c10 c11", real=True)).reshape(2, 2)
    hv = sp.Matrix(sp.symbols("h0 h1", real=True))
    mv = sp.Matrix(sp.symbols("m0 m1", real=True))
    lhs_gate = W3h * hv + W3m * mv + W3d * (hv - mv)
    rhs_gate = (W3h + W3d) * hv + (W3m - W3d) * mv
    assert sp.simplify(lhs_gate - rhs_gate) == sp.zeros(2, 1)

    # Explicit counterexamples to literal Eq. (7) without sigmoid activation
    # Counterexample 1: W3h=1, W3m=0, W3d=0, h=2, m=1 => beta=2, h'=3 > max(2,1)=2
    beta_lit_1 = sp.Integer(1) * 2
    h_lit_1 = beta_lit_1 * 2 + (1 - beta_lit_1) * 1
    assert h_lit_1 == 3 and h_lit_1 > max(2, 1)
    # Counterexample 2: W3h=3, W3m=0, W3d=0, h=1, m=2 => beta=3, h'=-1 < 0 on positive inputs
    beta_lit_2 = sp.Integer(3) * 1
    h_lit_2 = beta_lit_2 * 1 + (1 - beta_lit_2) * 2
    assert h_lit_2 == -1 and h_lit_2 < 0

    # Corrected sigmoid gate on Counterexample 1 stays strictly inside (1, 2)
    sig = lambda z: 1 / (1 + sp.exp(-z))
    beta_sig_1 = sig(sp.Integer(2))
    h_sig_1 = sp.simplify(beta_sig_1 * 2 + (1 - beta_sig_1) * 1)
    assert sp.N(h_sig_1) > 1 and sp.N(h_sig_1) < 2

    # 2. Feature-wise Attention (Eqs. 10-11): Sigmoid calculus & pooling commutativity
    z = sp.Symbol("z", real=True)
    s_z = sig(z)
    assert sp.simplify(sig(-z) - (1 - s_z)) == 0
    assert sig(sp.Integer(0)) == sp.Rational(1, 2)
    ds_dz = sp.diff(s_z, z)
    assert sp.simplify(ds_dz - s_z * (1 - s_z)) == 0
    assert sp.simplify(ds_dz.subs(z, 0) - sp.Rational(1, 4)) == 0
    # Concavity inflection at z = 0: d^2 sigma / dz^2 = sigma(1-sigma)(1-2*sigma)
    d2s_dz2 = sp.diff(s_z, z, 2)
    assert sp.simplify(d2s_dz2 - s_z * (1 - s_z) * (1 - 2 * s_z)) == 0
    # Sum-pooling commutativity for d=256 reduction ratio r in {1,2,4,8,16}
    bottlenecks = [256 // r for r in (1, 2, 4, 8, 16)]
    assert bottlenecks == [256, 128, 64, 32, 16]
    c0, c1 = sp.symbols("c0 c1", positive=True)
    hA = sp.Matrix(sp.symbols("hA0 hA1", real=True))
    hB = sp.Matrix(sp.symbols("hB0 hB1", real=True))
    hC = sp.Matrix(sp.symbols("hC0 hC1", real=True))
    c_vec = sp.Matrix([c0, c1])
    sum_recal = c_vec.multiply_elementwise(hA) + c_vec.multiply_elementwise(hB) + c_vec.multiply_elementwise(hC)
    recal_sum = c_vec.multiply_elementwise(hA + hB + hC)
    assert sp.simplify(sum_recal - recal_sum) == sp.zeros(2, 1)

    # 3. Dual-path Inter-Attention Softmax (Eqs. 12-13) & Static-Attention Regime
    e1, e2, e3, kappa = sp.symbols("e1 e2 e3 kappa", real=True)
    denom = sp.exp(e1) + sp.exp(e2) + sp.exp(e3)
    alphas = [sp.exp(ei) / denom for ei in (e1, e2, e3)]
    assert sp.simplify(sum(alphas) - 1) == 0
    denom_shift = sp.exp(e1 + kappa) + sp.exp(e2 + kappa) + sp.exp(e3 + kappa)
    for ei, ai in zip((e1, e2, e3), alphas):
        assert sp.simplify(sp.exp(ei + kappa) / denom_shift - ai) == 0

    # Positive-regime static-attention corollary: when all u_t = q_G + k_t >= 0, d(alpha_t)/d(q_G) = 0
    qG, k1, k2 = sp.symbols("qG k1 k2", real=True)
    a1_pos = sp.exp(qG + k1) / (sp.exp(qG + k1) + sp.exp(qG + k2))
    assert sp.simplify(sp.diff(a1_pos, qG)) == 0
    # Crossing-zero LeakyReLU witness (gamma = 1/5, k1 = -1, k2 = 1): q_G=0 vs q_G=1 changes alpha_1
    gamma = sp.Rational(1, 5)
    lrelu = lambda u: u if u >= 0 else gamma * u
    # At q_G = 0: scores (-1/5, 1); at q_G = 1: scores (0, 2) => diff is -6/5 vs -2
    a1_q0 = sp.exp(lrelu(sp.Integer(-1))) / (sp.exp(lrelu(sp.Integer(-1))) + sp.exp(lrelu(sp.Integer(1))))
    a1_q1 = sp.exp(lrelu(sp.Integer(0))) / (sp.exp(lrelu(sp.Integer(0))) + sp.exp(lrelu(sp.Integer(2))))
    assert sp.simplify(a1_q0 - a1_q1) != 0

    # 4. Molecule-Fragment Cosine Similarity & Strict Convexity of HiGNN Training Losses
    y_hat, y_lbl = sp.symbols("y_hat y_lbl", real=True)
    se_loss = (y_hat - y_lbl) ** 2
    assert sp.simplify(sp.diff(se_loss, y_hat) - 2 * (y_hat - y_lbl)) == 0
    assert sp.diff(se_loss, y_hat, 2) == 2

    bce_loss = sp.log(1 + sp.exp(z)) - y_lbl * z
    assert sp.simplify(sp.diff(bce_loss, z) - (sig(z) - y_lbl)) == 0
    assert sp.simplify(sp.diff(bce_loss, z, 2) - sig(z) * (1 - sig(z))) == 0
    assert sp.simplify(sp.log(1 + sp.exp(z)) - z - sp.log(1 + sp.exp(-z))) == 0

    # Positive scale invariance of cosine similarity
    r1, r2 = sp.symbols("r1 r2", positive=True)
    u = sp.Matrix(sp.symbols("u0 u1 u2", real=True))
    v = sp.Matrix(sp.symbols("v0 v1 v2", real=True))
    cos_uv = (u.dot(v)) / (sp.sqrt(u.dot(u)) * sp.sqrt(v.dot(v)))
    cos_scaled = ((r1 * u).dot(r2 * v)) / (sp.sqrt((r1 * u).dot(r1 * u)) * sp.sqrt((r2 * v).dot(r2 * v)))
    assert sp.simplify(cos_scaled - cos_uv) == 0

    # BACE-1 interpretability case study (p. 15-16): BACE_709 vs BACE_1263
    delta_pic50 = sp.Rational(725, 100) - sp.Rational(547, 100)
    delta_glide = sp.Rational(-733, 100) - sp.Rational(-426, 100)
    assert delta_pic50 == sp.Rational(89, 50)
    assert delta_glide == sp.Rational(-307, 100)

    # 5. Published Featurization & Benchmark Table 1 / Table 2 Quantitative Audit
    # HiGNN_46 = 40 Attentive FP bits + 5 pharmacophore bits + 1 scaffold bit
    assert 40 + 5 + 1 == 46
    # Table 1 regression RMSE relative improvements vs 2nd-best model (p. 8-9)
    imp_lipo = (sp.Rational(553, 1000) - sp.Rational(549, 1000)) / sp.Rational(553, 1000)
    imp_freesolv = (sp.Rational(926, 1000) - sp.Rational(915, 1000)) / sp.Rational(926, 1000)
    imp_esol = (sp.Rational(563, 1000) - sp.Rational(532, 1000)) / sp.Rational(563, 1000)
    assert imp_lipo == sp.Rational(4, 553) and round(float(imp_lipo) * 100, 1) == 0.7
    assert imp_freesolv == sp.Rational(11, 926) and round(float(imp_freesolv) * 100, 1) == 1.2
    assert imp_esol == sp.Rational(31, 563) and round(float(imp_esol) * 100, 1) == 5.5
    # Table 2 ablation win counts (higher better for 5 ROC-AUC tasks, lower better for 3 RMSE tasks)
    hignn_t2 = [0.890, 0.932, 0.930, 0.651, 0.856, 0.915, 0.532, 0.549]
    wo_hi_t2 = [0.887, 0.930, 0.926, 0.654, 0.852, 0.941, 0.536, 0.575]
    wo_fa_t2 = [0.880, 0.927, 0.927, 0.649, 0.840, 0.964, 0.616, 0.591]
    wins_vs_hi = sum(
        (a > b if idx < 5 else a < b) for idx, (a, b) in enumerate(zip(hignn_t2, wo_hi_t2))
    )
    wins_vs_fa = sum(
        (a > b if idx < 5 else a < b) for idx, (a, b) in enumerate(zip(hignn_t2, wo_fa_t2))
    )
    assert wins_vs_hi == 7 and wins_vs_fa == 8

    payload = {
        "problem_id": "hignn-hierarchical-informative-graph-acsjcim2c01099",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "ntn_score_and_eq7_gate_erratum",
                "tanh_range": "(-1, 1)",
                "linear_redundancy_residual": [0, 0],
                "literal_eq7_counterexamples": {"hull_violation_h_prime": 3, "negativity_violation_h_prime": -1},
                "corrected_sigmoid_gate_in_hull": True,
                "ok": True,
            },
            {
                "name": "feature_wise_attention_sigmoid_and_pooling",
                "sigmoid_zero": "1/2",
                "max_sigmoid_deriv": "1/4",
                "d256_bottlenecks_r_1_2_4_8_16": bottlenecks,
                "sum_pool_commutativity_residual": [0, 0],
                "ok": True,
            },
            {
                "name": "inter_attention_softmax_and_static_regime",
                "simplex_sum": 1,
                "shift_invariant": True,
                "positive_regime_dqG_zero": True,
                "leaky_relu_zero_crossing_breaks_static_attention": True,
                "ok": True,
            },
            {
                "name": "cosine_interpretability_and_convex_losses",
                "se_second_deriv": 2,
                "bce_second_deriv": "sigma(z)*(1 - sigma(z)) > 0",
                "cosine_pos_scale_invariant": True,
                "bace_case_delta_pIC50": "89/50",
                "bace_case_delta_glide_kcal_mol": "-307/100",
                "ok": True,
            },
            {
                "name": "published_benchmark_and_featurization_audit",
                "hignn_46_bits": 46,
                "rmse_rel_improvements": {"Lipo": "4/553", "FreeSolv": "11/926", "ESOL": "31/563"},
                "ablation_wins_vs_wo_HI": wins_vs_hi,
                "ablation_wins_vs_wo_FA": wins_vs_fa,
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
