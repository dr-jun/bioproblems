#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Atopic Dermatitis & Psoriasis Skin Microbiome-Host Interplay
Problem ID: microbe-host-interplay-atopic-4146701912253y
Source: Fyhrquist N, Muirhead G, Prast-Nielsen S, Jeanmougin M, Olah P, ..., Alenius H (2019),
        Microbe-host interplay in atopic dermatitis and psoriasis,
        Nature Communications 10:4703 (PMC6795799, DOI 10.1038/s41467-019-12253-y).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def bray_curtis(x, y):
    denom = sum(xi + yi for xi, yi in zip(x, y))
    if denom == 0:
        return sp.Integer(0)
    num = sum(abs(xi - yi) for xi, yi in zip(x, y))
    return sp.simplify(num / denom)


def main() -> None:
    # 1. Exact Fano-type Shannon alpha-diversity collapse envelope U_S(alpha)
    alpha = sp.Symbol("alpha", positive=True)
    S = sp.Symbol("S", integer=True, positive=True)
    h2 = -(alpha * sp.log(alpha) + (1 - alpha) * sp.log(1 - alpha))
    U = h2 + (1 - alpha) * sp.log(S - 1)

    dU = sp.simplify(sp.diff(U, alpha))
    dU_expected = sp.log((1 - alpha) / ((S - 1) * alpha))
    # Verify derivative equivalence via exp(dU - dU_expected) == 1
    assert sp.simplify(sp.exp(dU) - (1 - alpha) / ((S - 1) * alpha)) == 0

    d2U = sp.simplify(sp.diff(U, alpha, 2))
    assert sp.simplify(d2U + 1 / (alpha * (1 - alpha))) == 0

    # Stationary point alpha* = 1/S gives U_S(1/S) = log(S)
    U_unif = sp.simplify(U.subs(alpha, 1 / S))
    assert sp.simplify(sp.exp(U_unif) - S) == 0
    # Monoculture limit alpha -> 1^- gives U_S(1) = 0
    assert sp.limit(U, alpha, 1, dir="-") == 0

    # Evaluate on the paper's 95 most abundant OTUs (Fig. 1a) across AD S. aureus-high tertile (87%-99%)
    S_abundant = 95
    H_max_95 = float(sp.log(S_abundant).evalf())
    U_87 = float(U.subs({S: S_abundant, alpha: sp.Rational(87, 100)}).evalf())
    U_99 = float(U.subs({S: S_abundant, alpha: sp.Rational(99, 100)}).evalf())
    assert 0 < U_99 < U_87 < 1.0 < H_max_95
    collapse_pct_87 = round((1.0 - U_87 / H_max_95) * 100.0, 2)
    collapse_pct_99 = round((1.0 - U_99 / H_max_95) * 100.0, 2)
    assert collapse_pct_87 > 78.0 and collapse_pct_99 > 97.0

    # Normalized read-depth closure check (8,495 reads/sample in Fig. 1c-d)
    c_ad = [sp.Integer(7645), sp.Integer(850)]
    assert sum(c_ad) == 8495
    lam = sp.Symbol("lam", positive=True)
    p_orig = [ci / sum(c_ad) for ci in c_ad]
    p_scaled = [sp.simplify((lam * ci) / sum(lam * cj for cj in c_ad)) for ci in c_ad]
    assert p_orig == p_scaled and sum(p_orig) == 1

    # 2. Bray-Curtis beta-diversity overlap identity, dominance separation & unequal-depth counterexample
    a, b = sp.symbols("a b", nonnegative=True)
    # Regime a <= b: |a - b| + 2*min(a,b) = (b - a) + 2a = a + b
    assert sp.simplify((b - a) + 2 * a - (a + b)) == 0
    # Regime a >= b: |a - b| + 2*min(a,b) = (a - b) + 2b = a + b
    assert sp.simplify((a - b) + 2 * b - (a + b)) == 0

    # Exact separation between AD S. aureus-high tertile boundaries (87%, 99%) and S. aureus-free low tertile
    bc_87 = bray_curtis([sp.Rational(87, 100), sp.Rational(13, 100)], [sp.Integer(0), sp.Integer(1)])
    bc_99 = bray_curtis([sp.Rational(99, 100), sp.Rational(1, 100)], [sp.Integer(0), sp.Integer(1)])
    assert bc_87 == sp.Rational(87, 100)
    assert bc_99 == sp.Rational(99, 100)

    # Explicit unequal-depth triangle inequality counterexample
    x_ce = [sp.Integer(1), sp.Integer(0)]
    y_ce = [sp.Integer(1), sp.Integer(1)]
    z_ce = [sp.Integer(0), sp.Integer(1)]
    d_xy = bray_curtis(x_ce, y_ce)
    d_yz = bray_curtis(y_ce, z_ce)
    d_xz = bray_curtis(x_ce, z_ce)
    assert d_xy == sp.Rational(1, 3) and d_yz == sp.Rational(1, 3) and d_xz == sp.Integer(1)
    assert d_xy + d_yz < d_xz

    # 3. Symbolic OLS SCORAD linear regression orthogonality, ANOVA decomposition & R^2 = cor^2
    y1, y2, y3, y4 = sp.symbols("y1 y2 y3 y4", real=True)
    X_sym = sp.Matrix([[1, 0], [1, 0], [1, 1], [1, 1]])
    y_sym = sp.Matrix([y1, y2, y3, y4])
    beta_sym = (X_sym.T * X_sym).inv() * (X_sym.T * y_sym)
    yhat_sym = X_sym * beta_sym
    r_sym = sp.simplify(y_sym - yhat_sym)

    # Normal equations X^T r = 0 and zero-mean residual
    assert sp.simplify(X_sym.T * r_sym) == sp.zeros(2, 1)
    assert sp.simplify(sum(r_sym)) == 0

    ybar_sym = sum(y_sym) / 4
    yc_sym = sp.Matrix([yi - ybar_sym for yi in y_sym])
    yhatc_sym = sp.Matrix([yhi - ybar_sym for yhi in yhat_sym])
    tss_sym = sp.simplify(yc_sym.dot(yc_sym))
    ess_sym = sp.simplify(yhatc_sym.dot(yhatc_sym))
    rss_sym = sp.simplify(r_sym.dot(r_sym))
    assert sp.simplify(tss_sym - (ess_sym + rss_sym)) == 0
    assert sp.simplify(yc_sym.dot(yhatc_sym) - ess_sym) == 0
    # Symbolic R^2 = cor(y, yhat)^2
    cor_sq_sym = sp.simplify((yc_sym.dot(yhatc_sym) ** 2) / (tss_sym * ess_sym))
    r2_sym = sp.simplify(ess_sym / tss_sym)
    assert sp.simplify(cor_sq_sym - r2_sym) == 0

    # Concrete moderate-to-severe AD SCORAD (> 25) witness y = [31, 49, 47, 73]
    subs_w = {y1: 31, y2: 49, y3: 47, y4: 73}
    beta_w = beta_sym.subs(subs_w)
    r_w = r_sym.subs(subs_w)
    tss_w = tss_sym.subs(subs_w)
    ess_w = ess_sym.subs(subs_w)
    rss_w = rss_sym.subs(subs_w)
    assert list(beta_w) == [sp.Integer(40), sp.Integer(20)]
    assert tss_w == 900 and ess_w == 400 and rss_w == 500
    r2_w = sp.Rational(ess_w, tss_w)
    assert r2_w == sp.Rational(4, 9)
    mae_w = sum(abs(ri) for ri in r_w) / 4
    rmse_w = sp.sqrt(rss_w / 4)
    assert mae_w == sp.Integer(11)
    assert rmse_w == 5 * sp.sqrt(5)
    assert mae_w < rmse_w

    # 4. Published cohort & SCORAD regression comparison audit (Fyhrquist et al. 2019)
    n_ad, n_pso, n_hv = 82, 119, 115
    assert n_ad + n_pso + n_hv == 316
    assert 91 + 134 + 126 == 351  # recruited cohort
    mae_tx, r_tx = sp.Rational(984, 100), sp.Rational(66, 100)
    mae_mb, r_mb = sp.Rational(1235, 100), sp.Rational(55, 100)
    assert mae_tx < mae_mb
    assert r_tx ** 2 == sp.Rational(1089, 2500)
    assert r_mb ** 2 == sp.Rational(121, 400)
    assert r_tx ** 2 > r_mb ** 2

    payload = {
        "problem_id": "microbe-host-interplay-atopic-4146701912253y",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "shannon_dominance_collapse_envelope",
                "S_abundant_otus": S_abundant,
                "H_max_ln95": round(H_max_95, 6),
                "U95_at_87pct_saureus": round(U_87, 6),
                "U95_at_99pct_saureus": round(U_99, 6),
                "min_collapse_pct_at_87pct": collapse_pct_87,
                "min_collapse_pct_at_99pct": collapse_pct_99,
                "normalized_depth_reads": 8495,
                "ok": True,
            },
            {
                "name": "bray_curtis_geometry_and_counterexample",
                "bc_high87_vs_low0": str(bc_87),
                "bc_high99_vs_low0": str(bc_99),
                "unequal_depth_counterexample": {
                    "d_xy": str(d_xy),
                    "d_yz": str(d_yz),
                    "d_xz": str(d_xz),
                    "triangle_violated": True,
                },
                "ok": True,
            },
            {
                "name": "scorad_ols_orthogonality_anova_r2",
                "symbolic_normal_eq_zero": True,
                "symbolic_anova_exact": True,
                "symbolic_r2_equals_cor_sq": True,
                "witness_tss": int(tss_w),
                "witness_ess": int(ess_w),
                "witness_rss": int(rss_w),
                "witness_r2": str(r2_w),
                "witness_mae": str(mae_w),
                "witness_rmse": str(rmse_w),
                "ok": True,
            },
            {
                "name": "published_cohort_and_metric_audit",
                "integrated_cohort_n": n_ad + n_pso + n_hv,
                "transcriptome_15gene_r2": str(r_tx ** 2),
                "microbiome_35spp_r2": str(r_mb ** 2),
                "transcriptome_outperforms_microbiome": True,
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
