#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Cellular Communities in Brain Ageing and Alzheimer's Disease (BEYOND)
Problem ID: cellular-communities-reveal-trajectori-41586024078716
Source: Green GS et al. (2024), Nature 633:803-813 (PMC11877878, DOI 10.1038/s41586-024-07871-6).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    # 1. Subpopulation proportion simplex, square-root variance stabilization & FD1 erratum
    p, N = sp.symbols("p N", positive=True)
    d_sqrt = sp.diff(sp.sqrt(p), p)
    assert sp.simplify(d_sqrt - 1 / (2 * sp.sqrt(p))) == 0
    binom_var = p * (1 - p) / N
    delta_var = sp.simplify(d_sqrt**2 * binom_var)
    assert sp.simplify(delta_var - (1 - p) / (4 * N)) == 0

    # Microglia 16-subpopulation empirical witness (200 total nuclei: 50 Mic.13 + 15 * 10 others)
    mic_counts = [sp.Integer(50)] + [sp.Integer(10)] * 15
    assert len(mic_counts) == 16
    assert sum(mic_counts) == 200
    mic_props = [c / sum(mic_counts) for c in mic_counts]
    assert sum(mic_props) == 1
    assert mic_props[0] == sp.Rational(1, 4)
    assert sp.sqrt(mic_props[0]) == sp.Rational(1, 2)
    assert sum(sp.sqrt(q) ** 2 for q in mic_props) == 1
    # Printed FD1 erratum: denominator sums n_{ds} instead of n_{dk}, collapsing to 1/|C(s)| = 1/16
    printed_fd1_0 = mic_counts[0] / sum(mic_counts[0] for _ in mic_counts)
    assert printed_fd1_0 == sp.Rational(1, 16)
    assert printed_fd1_0 != mic_props[0]
    delta_var_witness = delta_var.subs({N: 200, p: sp.Rational(1, 4)})
    assert delta_var_witness == sp.Rational(3, 3200)

    # 2. snRNA + bulk RNA-seq meta-analysis z-statistic: linear vs Stouffer vs FD2 split radical
    n_sn, n_bulk, c = sp.symbols("n_sn n_bulk c", positive=True)
    w, t_sn, t_bulk = sp.symbols("w t_sn t_bulk", real=True)

    var_lin = (n_sn / (n_sn + n_bulk)) ** 2 + (n_bulk / (n_sn + n_bulk)) ** 2
    assert sp.simplify(1 - var_lin - 2 * n_sn * n_bulk / (n_sn + n_bulk) ** 2) == 0
    assert sp.simplify(var_lin - sp.Rational(1, 2) - (n_sn - n_bulk) ** 2 / (2 * (n_sn + n_bulk) ** 2)) == 0

    # Inverse-variance optimality of linear sample-size weights for Var(beta_hat_i) = c / n_i
    ivw_var = w**2 * (c / n_sn) + (1 - w) ** 2 * (c / n_bulk)
    ivw_opt = c / (n_sn + n_bulk)
    ivw_excess = sp.simplify(
        ivw_var - ivw_opt - (c * (n_sn + n_bulk) / (n_sn * n_bulk)) * (w - n_sn / (n_sn + n_bulk)) ** 2
    )
    assert ivw_excess == 0

    # Stouffer / METAL weighted z-statistic (Ref. 56 & 2.trait.associations.R line 137)
    var_stouffer = (sp.sqrt(n_sn) / sp.sqrt(n_sn + n_bulk)) ** 2 + (
        sp.sqrt(n_bulk) / sp.sqrt(n_sn + n_bulk)
    ) ** 2
    assert sp.simplify(var_stouffer - 1) == 0

    # Misread FD2 split-radical denominator sqrt(n_sn) + sqrt(n_bulk)
    z_stouffer = (sp.sqrt(n_sn) * t_sn + sp.sqrt(n_bulk) * t_bulk) / sp.sqrt(n_sn + n_bulk)
    z_split = (sp.sqrt(n_sn) * t_sn + sp.sqrt(n_bulk) * t_bulk) / (sp.sqrt(n_sn) + sp.sqrt(n_bulk))
    shrink_ratio = sp.sqrt(n_sn + n_bulk) / (sp.sqrt(n_sn) + sp.sqrt(n_bulk))
    assert sp.simplify(z_split - shrink_ratio * z_stouffer) == 0
    var_split = sp.simplify(shrink_ratio**2)
    assert sp.simplify(
        var_split
        - (
            (sp.sqrt(n_sn) / (sp.sqrt(n_sn) + sp.sqrt(n_bulk))) ** 2
            + (sp.sqrt(n_bulk) / (sp.sqrt(n_sn) + sp.sqrt(n_bulk))) ** 2
        )
    ) == 0

    # Exact ROSMAP cohorts: n_sn = 437, n_bulk = 673 (total = 1110), concordant t_sn = t_bulk = 3
    rosmap_subs = {n_sn: sp.Integer(437), n_bulk: sp.Integer(673)}
    var_lin_rosmap = sp.simplify(var_lin.subs(rosmap_subs))
    assert var_lin_rosmap == sp.Rational(321949, 616050)
    var_stouffer_rosmap = sp.simplify(var_stouffer.subs(rosmap_subs))
    assert var_stouffer_rosmap == 1
    var_split_rosmap = float(var_split.subs(rosmap_subs).evalf())
    assert 0.5 < var_split_rosmap < 0.51
    z_stouffer_33 = float(z_stouffer.subs({**rosmap_subs, t_sn: 3, t_bulk: 3}).evalf())
    z_lin_33 = float(((437 * 3 + 673 * 3) / (437 + 673)))
    assert z_lin_33 == 3.0
    assert z_stouffer_33 > 4.21

    # 3. BEYOND diagonal trajectory weights & exact adaptive RBF scale invariance
    t1, t2 = sp.symbols("t1 t2", positive=True)
    assert sp.simplify(t1 * (1 / t1) + t2 * (1 / t2) - 2) == 0
    M_sk, sig_s, sig_k, scale = sp.symbols("M_sk sig_s sig_k scale", positive=True)
    rbf_orig = sp.exp(-M_sk / (sig_s * sig_k))
    rbf_scaled = sp.exp(-(scale * M_sk) / ((sp.sqrt(scale) * sig_s) * (sp.sqrt(scale) * sig_k)))
    assert sp.simplify(rbf_scaled - rbf_orig) == 0

    # 4. Markov affinity transition stochasticity, detailed balance & MAGIC t = 3 diffusion
    # Symmetric positive-diagonal affinity matrix on 4 key glial states (Mic.12, Mic.13, Ast.10, Ast.5)
    A = sp.Matrix(
        [
            [sp.Integer(1), sp.Rational(3, 4), sp.Rational(1, 4), sp.Integer(0)],
            [sp.Rational(3, 4), sp.Integer(1), sp.Rational(1, 2), sp.Integer(0)],
            [sp.Rational(1, 4), sp.Rational(1, 2), sp.Integer(1), sp.Rational(1, 10)],
            [sp.Integer(0), sp.Integer(0), sp.Rational(1, 10), sp.Integer(1)],
        ]
    )
    assert A == A.T
    deg = [sum(A.row(i)) for i in range(4)]
    T = sp.Matrix(4, 4, lambda i, j: A[i, j] / deg[i])
    total_deg = sum(deg)
    pi = sp.Matrix([[d / total_deg for d in deg]])
    assert sum(pi) == 1

    # Detailed balance pi_s T_{sk} = pi_k T_{ks}
    for i in range(4):
        for j in range(4):
            assert sp.simplify(pi[0, i] * T[i, j] - pi[0, j] * T[j, i]) == 0

    # Row-stochasticity and stationarity across T, T^2, T^3 (MAGIC t = 3)
    T3 = T**3
    for power_mat in (T, T**2, T3):
        for i in range(4):
            assert sum(power_mat.row(i)) == 1
            for j in range(4):
                assert power_mat[i, j] >= 0
        assert sp.simplify(pi * power_mat - pi) == sp.zeros(1, 4)

    # MAGIC t = 3 imputation range preservation on sqrt-normalized Visium spot vector y in [0, 1]^4
    y = sp.Matrix([sp.Rational(1, 5), sp.Rational(4, 5), sp.Rational(3, 5), sp.Rational(1, 10)])
    y_imp = T3 * y
    lo, hi = min(y), max(y)
    for val in y_imp:
        assert lo <= val <= hi

    # 5. Published ROSMAP cohort & subpopulation accounting
    assert 465 - 28 == 437
    assert 437 + 673 == 1110
    assert 315 + 104 == 419
    assert 95 - 4 == 91
    assert 4 + 2 + 4 == 10
    assert 8 + 1 + 6 == 15

    payload = {
        "problem_id": "cellular-communities-reveal-trajectori-41586024078716",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "subpop_simplex_sqrt_and_fd1_erratum",
                "microglia_subpops": 16,
                "corrected_prop_mic13": "1/4",
                "printed_fd1_prop_mic13": "1/16",
                "sqrt_delta_var_formula": "(1 - p)/(4*N)",
                "delta_var_at_200_quarter": "3/3200",
                "ok": True,
            },
            {
                "name": "meta_z_convex_vs_stouffer_and_fd2_erratum",
                "n_sn": 437,
                "n_bulk": 673,
                "linear_null_var": "321949/616050",
                "stouffer_null_var": 1,
                "split_radical_null_var_approx": round(var_split_rosmap, 6),
                "concordant_t3_linear": 3.0,
                "concordant_t3_stouffer_approx": round(z_stouffer_33, 6),
                "ivw_completion_of_square_residual": 0,
                "ok": True,
            },
            {
                "name": "beyond_trajectory_weights_and_rbf_scale_invariance",
                "trajectory_weight_sum": 2,
                "rbf_scale_invariance_residual": 0,
                "ok": True,
            },
            {
                "name": "markov_affinity_diffusion_and_magic_t3",
                "magic_t": 3,
                "row_sums_T3": [1, 1, 1, 1],
                "detailed_balance_max_err": 0,
                "stationarity_T3_max_err": 0,
                "imputed_range_preserved": True,
                "ok": True,
            },
            {
                "name": "rosmap_cohort_accounting",
                "discovery_n": 437,
                "replication_n": 673,
                "combined_n": 1110,
                "celmod_overlap_n": 419,
                "subpopulations_analyzed": 91,
                "visium_donors": 10,
                "smfish_donors": 15,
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
