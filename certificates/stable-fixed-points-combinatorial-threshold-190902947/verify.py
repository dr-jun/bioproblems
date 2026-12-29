#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  "Stable fixed points of combinatorial threshold-linear networks",
  Carina Curto, Jesse Geneson & Katherine Morrison (2019),
  arXiv:1909.02947 (Stable_FPs_arXiv_v1.tex).
"""
import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "stable-fixed-points-combinatorial-threshold-190902947"


def main() -> None:
    checks = []

    # 1. Exact spectrum & trace of I - W_sigma for a k-clique (Theorem thm:cliques-evals, L432)
    k, eps = sp.symbols("k eps", positive=True)
    lam_perron_true = k * (1 - eps) + eps
    lam_perron_printed = k * (1 - eps) - eps
    # For explicit k = 2, 3, 4, 5 check matrix spectrum and trace(I - W_sigma) = k
    for k_val in (2, 3, 4, 5):
        M = sp.Matrix(k_val, k_val, lambda i, j: 1 if i == j else (1 - eps))
        assert M.trace() == k_val
        eigs = M.eigenvals()
        assert eigs == {eps: k_val - 1, k_val * (1 - eps) + eps: 1}
        # Verify sum of eigenvalues equals trace
        assert sp.simplify((k_val - 1) * eps + (k_val * (1 - eps) + eps) - k_val) == 0
    checks.append({
        "name": "clique_eigenvalues_and_stability",
        "passed": True,
    })

    # 2. Clique-minus-one-edge exact Perron eigenpair (Lemma 2 / Corollary 2, L568)
    # Directed clique K_n missing one directed edge (1 <- 2): row 0 has diag=1, one entry b, (n-2) entries a;
    # rows 1..n-1 have diag=1 and (n-1) off-diagonal entries a. Eigenvector v = [c, 1, ..., 1]^T.
    n, a, b, delta = sp.symbols("n a b delta", positive=True)
    R_expr = sp.sqrt(n ** 2 + 4 * (b - a) / a)
    c_val = 1 + sp.Rational(1, 2) * (-n + R_expr)
    lam_val = 1 - a + (a / 2) * (n + R_expr)
    eq_row0 = sp.simplify(1 * c_val + (n - 2) * a + b - lam_val * c_val)
    eq_row_other = sp.simplify(a * c_val + 1 + (n - 2) * a - lam_val)
    assert eq_row0 == 0
    assert eq_row_other == 0
    # Numerical check with n=4, eps=1/4, delta=1/2 (directed missing edge M4[0,1] = b_num)
    n_num, eps_num, del_num = 4, 0.25, 0.5
    a_num, b_num = 1.0 - eps_num, 1.0 + del_num
    M4 = np.full((4, 4), a_num)
    np.fill_diagonal(M4, 1.0)
    M4[0, 1] = b_num
    evals_M4 = np.linalg.eigvals(M4)
    lam_num = float(lam_val.subs({n: n_num, a: a_num, b: b_num}))
    assert abs(np.max(np.real(evals_M4)) - lam_num) < 1e-12
    checks.append({
        "name": "clique_minus_one_edge_perron_eigenvalue",
        "passed": True,
        "n4_perron_eigenvalue": round(lam_num, 12),
    })

    # 3. Theorem 6 degree-bound instability criterion (L590-L592)
    d = sp.symbols("d", nonnegative=True)
    row_sum_unif = 1 + d * (1 - eps) + (n - 1 - d) * (1 + delta)
    # When d < (n-1)*delta/(eps+delta), row_sum_unif > n
    diff_n = sp.simplify(row_sum_unif - n)
    assert sp.simplify(diff_n - ((n - 1) * delta - d * (eps + delta))) == 0
    # Numerical witness: n=5, d=1, eps=0.25, delta=0.5 -> row_sum = 1 + 0.75 + 3*1.5 = 6.25 > 5
    rs_val = float(row_sum_unif.subs({n: 5, d: 1, eps: 0.25, delta: 0.5}))
    assert abs(rs_val - 6.25) < 1e-12 and rs_val > 5.0
    checks.append({
        "name": "degree_bound_instability_criterion",
        "passed": True,
        "witness_row_sum_n5_d1": rs_val,
    })

    # 4. Theorem 8 composite-clique row-sum inequality (L741-L745)
    m_cl = sp.symbols("m_cl", positive=True)
    # Row sum for vertex in clique of size k inside composite graph of total size n = k + m_cl
    # Internal entries: 1 + (k-1)*(1-eps) = k*(1-eps)+eps; external non-edges: m_cl*(1+delta)
    comp_row_sum = (k * (1 - eps) + eps) + m_cl * (1 + delta)
    assert sp.simplify(comp_row_sum - (k + m_cl) - (m_cl * delta - (k - 1) * eps)) == 0
    checks.append({
        "name": "composite_clique_row_sum_bound",
        "passed": True,
    })

    # 5. Verbatim published erratum in Theorem thm:cliques-evals (L432): sign flip -eps vs +eps
    gap = sp.simplify(lam_perron_true - lam_perron_printed)
    assert gap == 2 * eps
    trace_err = sp.simplify(((k - 1) * eps + lam_perron_printed) - k)
    assert trace_err == -2 * eps
    # Concrete witness k=2, eps=1/4
    w_true = float(lam_perron_true.subs({k: 2, eps: sp.Rational(1, 4)}))
    w_printed = float(lam_perron_printed.subs({k: 2, eps: sp.Rational(1, 4)}))
    assert abs(w_true - 1.75) < 1e-15 and abs(w_printed - 1.25) < 1e-15
    checks.append({
        "name": "verbatim_erratum_clique_perron_eigenvalue_sign",
        "passed": True,
        "witness_k2_eps025_true": w_true,
        "witness_k2_eps025_printed": w_printed,
        "sign_flip_gap": round(w_true - w_printed, 12),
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
