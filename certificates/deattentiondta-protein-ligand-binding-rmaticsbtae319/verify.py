#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: DEAttentionDTA Architectural Collapse, AdamW & Eq. (22) SD Errata Audit
Problem ID: deattentiondta-protein-ligand-binding-rmaticsbtae319
Source: Chen X, Huang J, Shen T, Zhang H, Xu L (2024),
        Bioinformatics 40(6), btae319 (DOI: 10.1093/bioinformatics/btae319, PMID: 38897656).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    # 1. Highway sigmoid gate (Eqs. 1-2) and PReLU (Eq. 10)
    z, a, x = sp.symbols("z a x", real=True)
    sig = 1 / (1 + sp.exp(-z))
    dsig = sp.simplify(sp.diff(sig, z) - sig * (1 - sig))
    assert dsig == 0
    assert sp.simplify(sp.diff(sig, z).subs(z, 0) - sp.Rational(1, 4)) == 0
    # PReLU identity: max(0,x) + a*min(0,x) = ((1+a)/2)*x + ((1-a)/2)*|x|
    for val in [sp.Rational(-5, 2), sp.Integer(0), sp.Rational(7, 3)]:
        lhs = sp.Max(0, val) + a * sp.Min(0, val)
        rhs = ((1 + a) / 2) * val + ((1 - a) / 2) * abs(val)
        assert sp.simplify(lhs - rhs) == 0
    # PReLU exact inverse for a > 0
    ap = sp.Symbol("ap", positive=True)
    for val in [sp.Rational(-3, 2), sp.Integer(0), sp.Rational(5, 4)]:
        y = sp.Max(0, val) + ap * sp.Min(0, val)
        inv = sp.Max(0, y) + (1 / ap) * sp.Min(0, y)
        assert sp.simplify(inv - val) == 0

    # 2. Cross-attention bilinear matrix + AdaptiveAvgPool1d rank-1 collapse (Eqs. 8-9)
    p00, p01, p10, p11 = sp.symbols("p00 p01 p10 p11", real=True)
    s00, s01, s10, s11 = sp.symbols("s00 s01 s10 s11", real=True)
    P = sp.Matrix([[p00, p01], [p10, p11]])
    S = sp.Matrix([[s00, s01], [s10, s11]])
    alpha_mat = P * S.T  # Eq. (8)
    beta_eq9 = sp.Matrix([sum(alpha_mat[i, j] for j in range(2)) / 2 for i in range(2)])  # Eq. (9)
    s_bar = sp.Matrix([(S[0, e] + S[1, e]) / 2 for e in range(2)])
    assert sp.simplify(beta_eq9 - P * s_bar) == sp.zeros(2, 1)
    # Non-identifiability witness: distinct S1 != S2 with identical column mean yield identical beta for ALL P
    S1 = sp.Matrix([[1, 0], [-1, 2]])
    S2 = sp.Matrix([[0, 1], [0, 1]])
    assert S1 != S2
    assert sp.simplify(P * S1.T - P * S2.T) != sp.zeros(2, 2)
    b1 = sp.Matrix([sum((P * S1.T)[i, j] for j in range(2)) / 2 for i in range(2)])
    b2 = sp.Matrix([sum((P * S2.T)[i, j] for j in range(2)) / 2 for i in range(2)])
    assert sp.simplify(b1 - b2) == sp.zeros(2, 1)
    # Exact DEAttentionDTA FLOPs ratio at LP = 1024, LS = 256, E = 128
    flops_ratio = sp.Rational(1024 * 256 * 128, (1024 + 256) * 128)
    assert flops_ratio == sp.Rational(1024, 5)  # 204.8x exact speedup

    # 3. Published Erratum #1: AdamW double weight decay (Eqs. 11 & 16) and sqrt(s + eps) crossover
    beta1, g_const = sp.symbols("beta1 g_const", real=True)
    # Verify exact EMA bias correction for t = 1..5
    vt = sp.Integer(0)
    for t in range(1, 6):
        vt = sp.expand(beta1 * vt + (1 - beta1) * g_const)
        assert sp.simplify(vt - (1 - beta1**t) * g_const) == 0

    # Double weight decay counterexample at g0 = 0 (t = 1, v0 = s0 = 0)
    x0, w, lam, eta, lr, eps = sp.symbols("x0 w lam eta lr eps", positive=True)
    x1_true = (1 - eta * lam) * x0
    g1_printed = w * x0
    x1_printed = x0 - eta * (lr * g1_printed / sp.sqrt(g1_printed**2 + eps) + lam * x0)
    spurious_gap = sp.simplify(x1_true - x1_printed)
    assert sp.simplify(spurious_gap - eta * lr * w * x0 / sp.sqrt(w**2 * x0**2 + eps)) == 0
    # Relative spurious decay strictly decreases in x0 > 0 (d/dx0 < 0)
    rel_dist = eta * lr * w / sp.sqrt(w**2 * x0**2 + eps)
    d_rel_dx0 = sp.simplify(sp.diff(rel_dist, x0))
    assert sp.simplify(d_rel_dx0 + eta * lr * w**3 * x0 / (w**2 * x0**2 + eps) ** sp.Rational(3, 2)) == 0
    # Concrete rational witness
    subs_w = {x0: 1, w: 1, lam: sp.Rational(1, 10), eta: 1, lr: sp.Rational(1, 100), eps: 3}
    assert sp.simplify(x1_true.subs(subs_w) - sp.Rational(9, 10)) == 0
    assert sp.simplify(x1_printed.subs(subs_w) - sp.Rational(179, 200)) == 0

    # Exact crossover for sqrt(s + eps) vs sqrt(s) + eps when 0 < eps < 1
    s = sp.Symbol("s", nonnegative=True)
    diff_sq = sp.expand((s + eps) - (sp.sqrt(s) + eps) ** 2)
    assert sp.simplify(diff_sq - eps * (1 - eps - 2 * sp.sqrt(s))) == 0
    eps_std = sp.Rational(1, 10**8)
    ratio_s0 = sp.sqrt(eps_std) / eps_std
    assert ratio_s0 == 10000

    # 4. Published Erratum #2: Eq. (22) SD missing square -> identically 0 under OLS & negative witness
    y1, y2, y3, yh1, yh2, yh3, slope = sp.symbols("y1 y2 y3 yh1 yh2 yh3 slope", real=True)
    ys = [y1, y2, y3]
    yhs = [yh1, yh2, yh3]
    y_bar = sum(ys) / 3
    yh_bar = sum(yhs) / 3
    b_ols = y_bar - slope * yh_bar
    # Printed Eq. (22) radicand without square collapses to 0 identically for ANY slope and OLS intercept!
    rad_printed_ols = sp.simplify(sum(ys[i] - (slope * yhs[i] + b_ols) for i in range(3)) / 2)
    assert rad_printed_ols == 0
    # Negative radicand witness for non-OLS fit (N=2, y=(0,0), yhat=(1,1), a=1, b=0)
    rad_neg = ((0 - (1 * 1 + 0)) + (0 - (1 * 1 + 0))) / (2 - 1)
    assert rad_neg == -2 and rad_neg < 0
    # Corrected Eq. (22) OLS variance-reduction identity SD_corr^2 = s_y^2 * (1 - R^2)
    Syy = sum((ys[i] - y_bar) ** 2 for i in range(3))
    Sxx = sum((yhs[i] - yh_bar) ** 2 for i in range(3))
    Sxy = sum((ys[i] - y_bar) * (yhs[i] - yh_bar) for i in range(3))
    a_star = Sxy / Sxx
    b_star = y_bar - a_star * yh_bar
    rss_star = sp.simplify(sum((ys[i] - (a_star * yhs[i] + b_star)) ** 2 for i in range(3)))
    R_sq = Sxy**2 / (Sxx * Syy)
    assert sp.simplify(rss_star / 2 - (Syy / 2) * (1 - R_sq)) == 0

    payload = {
        "problem_id": "deattentiondta-protein-ligand-binding-rmaticsbtae319",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "highway_sigmoid_and_prelu_structure",
                "sigmoid_max_deriv": "1/4 at z = 0",
                "prelu_exact_inverse_pos_alpha": "prelu(1/a, prelu(a, x)) = x",
                "prelu_linear_abs_form": "((1+a)/2)*x + ((1-a)/2)*|x|",
                "ok": True,
            },
            {
                "name": "eq8_eq9_cross_attention_rank1_collapse",
                "exact_factorization": "AdaptiveAvgPool1d(P * S^T) = P * mean_rows(S)",
                "non_identifiability_witness": "S1=[[1,0],[-1,2]] != S2=[[0,1],[0,1]] give identical beta for all P",
                "deattentiondta_flops_speedup": "1024/5 = 204.8x at (LP=1024, LS=256, E=128)",
                "ok": True,
            },
            {
                "name": "published_eq11_eq16_adamw_double_decay_and_eps_audit",
                "ema_bias_correction_t1_to_5": "exact unbiasedness (1 - beta^t) factor",
                "double_decay_witness": "x1_true = 9/10 vs x1_printed = 179/200 < 9/10 at g0 = 0",
                "eps_inside_sqrt_crossover": "sqrt(s + eps) > sqrt(s) + eps iff sqrt(s) < (1 - eps)/2 (10000x inflation at s=0, eps=1e-8)",
                "ok": True,
            },
            {
                "name": "published_eq22_sd_missing_square_audit_and_ols_identity",
                "printed_eq22_under_ols": "radicand identically 0 for ALL datasets and OLS intercepts",
                "printed_eq22_negative_witness": "radicand = -2 < 0 at N=2, y=(0,0), yhat=(1,1), a=1, b=0",
                "corrected_eq22_ols_law": "SD_corr^2 = s_y^2 * (1 - R^2) (exact algebraic identity)",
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
