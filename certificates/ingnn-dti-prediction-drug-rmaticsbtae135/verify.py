#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: iNGNN-DTI Drug-Target Interaction Model
Problem ID: ingnn-dti-prediction-drug-rmaticsbtae135
Source: Sun Y, Li YY, Leung CK, Hu P (2024),
        Bioinformatics 40(3):btae135 (PMC10957515, DOI 10.1093/bioinformatics/btae135).
"""
import hashlib
import itertools
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    # 1. Davis affinity transform Eq. (1): pK_d = -log10(K_d / 10^9)
    Kd, c = sp.symbols("Kd c", positive=True)
    m = sp.Symbol("m", integer=True)
    y = sp.Symbol("y", real=True)
    pKd = -sp.log(Kd / sp.Integer(10) ** 9, 10)

    assert sp.simplify(pKd - (9 - sp.log(Kd, 10))) == 0
    assert sp.simplify(pKd.subs(Kd, 10 * Kd) - (pKd - 1)) == 0
    assert sp.simplify(pKd.subs(Kd, (sp.Integer(10) ** m) * Kd) - (pKd - m)) == 0
    assert sp.simplify(pKd.subs(Kd, c * Kd) - (pKd - sp.log(c, 10))) == 0
    assert sp.simplify(sp.diff(pKd, Kd) + 1 / (Kd * sp.log(10))) == 0
    assert sp.simplify(sp.Integer(10) ** (9 - pKd) - Kd) == 0
    assert sp.simplify(pKd.subs(Kd, sp.Integer(10) ** (9 - y)) - y) == 0
    assert sp.simplify(pKd.subs(Kd, 100) - 7) == 0
    assert sp.simplify(pKd.subs(Kd, 10000) - 5) == 0
    assert sp.simplify(pKd.subs(Kd, 1) - 9) == 0

    # 2. Laplace-smoothed PPM Eq. (2) erratum & corrected formula (Section 2.2.2, Table 3 R=21)
    p, N, F_rk = sp.symbols("p N F_rk", positive=True)
    R = sp.Symbol("R", positive=True, integer=True)

    # Printed Eq. (2): M_{r,k} = (F_{r,k} + p/4) / (N + p) summed over R residues with sum(F) = N
    printed_col_sum = (N + R * (p / 4)) / (N + p)
    expected_defect = 1 + (R - 4) * p / (4 * (N + p))
    assert sp.simplify(printed_col_sum - expected_defect) == 0
    assert sp.solve(sp.Eq(printed_col_sum, 1), R) == [4]

    # Explicit protein counterexample matching iNGNN-DTI Table 3 (R = 21 residue channels, N = 100, p = 4)
    counterexample_sum = printed_col_sum.subs({R: 21, N: 100, p: 4})
    assert counterexample_sum == sp.Rational(121, 104)
    assert counterexample_sum != 1
    counterexample_excess = counterexample_sum - 1
    assert counterexample_excess == sp.Rational(17, 104)

    # Corrected formula M^{corr}_{r,k} = (F_{r,k} + p/R) / (N + p)
    corrected_col_sum = (N + R * (p / R)) / (N + p)
    assert sp.simplify(corrected_col_sum - 1) == 0
    corrected_entry = (F_rk + p / R) / (N + p)
    shrinkage_entry = (N / (N + p)) * (F_rk / N) + (p / (N + p)) * (1 / R)
    assert sp.simplify(corrected_entry - shrinkage_entry) == 0
    assert sp.simplify(corrected_entry.subs(R, 4) - (F_rk + p / 4) / (N + p)) == 0

    # 3. Nested GNN k-subgraph pooling permutation invariance & Lipschitz bound (Eqs. (3)-(6))
    # 4-node molecular motif graph: path 0-1-2-3 with chord 1-3 (4 nodes, max degree Delta = 3)
    adj = {
        0: (1,),
        1: (0, 2, 3),
        2: (1, 3),
        3: (1, 2),
    }
    # 1-hop closed subgraph S(u) = {u} union N(u)
    sub = {u: tuple(sorted({u} | set(adj[u]))) for u in range(4)}
    W = sp.Matrix([[sp.Rational(5, 2), 0], [0, sp.Rational(3, 2)]])
    W0 = sp.Matrix([[sp.Rational(1, 2), 0], [0, sp.Rational(1, 2)]])
    W1 = sp.Matrix([[sp.Rational(3, 4), 0], [0, sp.Rational(1, 4)]])
    # Exact operator 2-norm of diagonal W is max(5/2, 3/2) = 5/2
    op_norm_W = max(abs(x) for x in W.eigenvals().keys())
    assert op_norm_W == sp.Rational(5, 2)

    # 1-Lipschitz ReLU activation componentwise
    def relu_vec(v: sp.Matrix) -> sp.Matrix:
        return sp.Matrix([sp.Max(0, v[i]) for i in range(v.rows)])

    h1 = {
        0: sp.Matrix([sp.Rational(1), sp.Rational(-2)]),
        1: sp.Matrix([sp.Rational(3), sp.Rational(1)]),
        2: sp.Matrix([sp.Rational(-1), sp.Rational(4)]),
        3: sp.Matrix([sp.Rational(2), sp.Rational(0)]),
    }
    h2 = {
        0: sp.Matrix([sp.Rational(3, 2), sp.Rational(-2)]),
        1: sp.Matrix([sp.Rational(3), sp.Rational(3, 2)]),
        2: sp.Matrix([sp.Rational(-1, 2), sp.Rational(4)]),
        3: sp.Matrix([sp.Rational(2), sp.Rational(1, 2)]),
    }
    v_prev = sp.Matrix([sp.Rational(1), sp.Rational(1)])

    def run_ngnn(adj_g, sub_g, h_g):
        gcn = {
            u: relu_vec(sum((W * h_g[j] for j in adj_g[u]), sp.zeros(2, 1)))
            for u in range(4)
        }
        pooled = {
            u: sum((gcn[v] for v in sub_g[u]), sp.zeros(2, 1))
            for u in range(4)
        }
        readout = sum((pooled[u] for u in range(4)), sp.zeros(2, 1))
        v_node = relu_vec(W0 * v_prev + sum((W1 * h_g[i] for i in range(4)), sp.zeros(2, 1)))
        return gcn, pooled, readout, v_node

    _, pooled_orig, readout_orig, vnode_orig = run_ngnn(adj, sub, h1)

    # Exhaustively verify all 4! = 24 graph-isomorphism permutations
    perm_count = 0
    for perm in itertools.permutations(range(4)):
        inv_perm = [0] * 4
        for idx, img in enumerate(perm):
            inv_perm[img] = idx
        adj_p = {perm[u]: tuple(perm[j] for j in adj[u]) for u in range(4)}
        sub_p = {perm[u]: tuple(perm[v] for v in sub[u]) for u in range(4)}
        h_p = {v: h1[inv_perm[v]] for v in range(4)}
        _, pooled_p, readout_p, vnode_p = run_ngnn(adj_p, sub_p, h_p)
        for u in range(4):
            assert pooled_p[perm[u]] == pooled_orig[u]
        assert readout_p == readout_orig
        assert vnode_p == vnode_orig
        perm_count += 1
    assert perm_count == 24

    # Verify exact Lipschitz stability bound on h1 vs h2 (each node perturbed by eps = 1/2, L_sigma = 1, Delta = 3)
    eps = sp.Rational(1, 2)
    Delta = 3
    L_sigma = sp.Integer(1)
    for v in range(4):
        assert (h1[v] - h2[v]).norm() == eps
    _, pooled_h2, _, _ = run_ngnn(adj, sub, h2)
    max_ratio = sp.Integer(0)
    for u in range(4):
        lhs = (pooled_orig[u] - pooled_h2[u]).norm()
        rhs = sp.Integer(len(sub[u])) * Delta * L_sigma * op_norm_W * eps
        assert lhs <= rhs
        ratio = sp.N(lhs / rhs)
        if ratio > max_ratio:
            max_ratio = ratio

    # 4. Cross-AFT implicit attention Eqs. (9), (14)-(15)
    q_s, c_s = sp.symbols("q_s c_s", real=True)
    ks = sp.symbols("k0 k1 k2", real=True)
    ws = sp.symbols("w0 w1 w2", real=True)
    vs = sp.symbols("v0 v1 v2", real=True)
    sig_q = 1 / (1 + sp.exp(-q_s))
    exps = [sp.exp(ks[j] + ws[j]) for j in range(3)]
    denom = sum(exps)
    weights = [sig_q * exps[j] / denom for j in range(3)]
    Y_eq9 = sig_q * sum(exps[j] * vs[j] for j in range(3)) / denom
    Y_eq14 = sum(weights[j] * vs[j] for j in range(3))

    assert sp.simplify(Y_eq9 - Y_eq14) == 0
    assert sp.simplify(sum(weights) - sig_q) == 0

    # Key/bias shift invariance k_j -> k_j + c
    exps_shift = [sp.exp(ks[j] + c_s + ws[j]) for j in range(3)]
    Y_shift = sig_q * sum(exps_shift[j] * vs[j] for j in range(3)) / sum(exps_shift)
    assert sp.simplify(Y_shift - Y_eq9) == 0

    # Exhaustive permutation invariance over all 3! = 6 residue permutations
    for perm in itertools.permutations(range(3)):
        exps_p = [sp.exp(ks[j] + ws[j]) for j in perm]
        Y_p = sig_q * sum(exps_p[idx] * vs[j] for idx, j in enumerate(perm)) / sum(exps_p)
        assert sp.simplify(Y_p - Y_eq9) == 0

    # 5. Benchmark dataset & feature dimension audit (Tables 1-3, Section 2.3.3)
    assert 68 * 442 == 30056 == 1506 + 28550
    assert 22729 + 95525 == 118254
    assert 13817 + 13611 == 27428
    assert 44 + 11 + 11 + 11 + 1 == 78
    assert 21 + 21 + 12 == 54

    payload = {
        "problem_id": "ingnn-dti-prediction-drug-rmaticsbtae135",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "affinity_transform_eq1_audit",
                "pKd_100nM": 7,
                "pKd_10000nM": 5,
                "pKd_1nM": 9,
                "decade_shift_residual": 0,
                "derivative_residual": 0,
                "ok": True,
            },
            {
                "name": "ppm_eq2_erratum_and_correction_audit",
                "printed_normalizes_iff_R": 4,
                "paper_table3_R": 21,
                "counterexample_N100_p4_sum": "121/104",
                "counterexample_excess": "17/104",
                "corrected_sum": 1,
                "ok": True,
            },
            {
                "name": "ngnn_subgraph_pooling_and_lipschitz_audit",
                "graph_nodes": 4,
                "permutations_checked": perm_count,
                "op_norm_W": "5/2",
                "max_lipschitz_utilization": round(float(max_ratio), 6),
                "ok": True,
            },
            {
                "name": "cross_aft_implicit_attention_eq9_14_15_audit",
                "eq9_eq14_residual": 0,
                "weight_sum_minus_sigmoid_q": 0,
                "shift_invariance_residual": 0,
                "residue_permutations_checked": 6,
                "ok": True,
            },
            {
                "name": "dataset_and_feature_dimension_audit",
                "davis_pairs": 30056,
                "kiba_pairs": 118254,
                "biosnap_pairs": 27428,
                "drug_atom_dim": 78,
                "protein_residue_dim": 54,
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
