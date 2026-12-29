#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  "From Gene Expression to Drug Response: A Collaborative Filtering Approach",
  Cheng Qian, Nicholas D. Sidiropoulos, Magda Amiridi & Amin Emad (2018),
  arXiv:1810.12758.
"""
import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "gene-expression-drug-response-collaborative-181012758"


def main() -> None:
    checks = []
    rng = np.random.default_rng(20261229)

    M, L, F = 6, 8, 3
    rho = 2.5
    G = rng.normal(size=(M, L))
    A = rng.normal(size=(M, F))
    B = rng.normal(size=(L, F))
    beta = rng.normal(size=(L,))
    w = rng.normal(size=(F,))
    r = rng.normal(size=(M,))
    e = 0.7

    # 1. Exact block-matrix Frobenius stacking equivalence (Eqs. 5-6)
    gene_loss = float(np.sum((G - A @ B.T - beta[None, :]) ** 2))
    drug_loss = float(np.sum((A @ w - r + e) ** 2))
    cf_obj = gene_loss + rho * drug_loss
    Y_stack = np.hstack([G - beta[None, :], np.sqrt(rho) * (r - e)[:, None]])
    C_stack = np.vstack([B, np.sqrt(rho) * w[None, :]])
    stack_obj = float(np.sum((Y_stack - A @ C_stack.T) ** 2))
    assert abs(cf_obj - stack_obj) < 1e-11
    checks.append({
        "name": "block_frobenius_stacking_equivalence",
        "passed": True,
        "max_abs_err": round(abs(cf_obj - stack_obj), 14),
    })

    # 2. Exact global optimality of ALS intercept e* via Pythagorean decomposition (Eq. 12)
    e_star = float(np.mean(r - A @ w))
    loss_star = float(np.sum((A @ w - r + e_star) ** 2))
    for e_try in [-2.0, 0.0, e_star, 3.5]:
        loss_try = float(np.sum((A @ w - r + e_try) ** 2))
        assert abs(loss_try - (loss_star + M * (e_try - e_star) ** 2)) < 1e-11
        assert loss_star <= loss_try + 1e-12
    checks.append({
        "name": "als_intercept_global_optimality",
        "passed": True,
    })

    # 3. Zero-mean residual centering & constant drug-response shift invariance (Eq. 12)
    c_shift = 4.25
    e_star_shifted = float(np.mean((r + c_shift) - A @ w))
    assert abs(e_star_shifted - (e_star + c_shift)) < 1e-12
    loss_shifted = float(np.sum((A @ w - (r + c_shift) + (e + c_shift)) ** 2))
    assert abs(loss_shifted - drug_loss) < 1e-12
    checks.append({
        "name": "zero_mean_centering_and_shift_invariance",
        "passed": True,
    })

    # 4. Exact normal-equation global optimality of w* (Eq. 11) & monotonic ALS descent
    w_star, *_ = np.linalg.lstsq(A, r - e_star, rcond=None)
    normal_res = np.linalg.norm(A.T @ (A @ w_star - r + e_star))
    assert normal_res < 1e-12
    loss_wstar = float(np.sum((A @ w_star - r + e_star) ** 2))
    loss_w = float(np.sum((A @ w - r + e_star) ** 2))
    pyth_gap = float(np.sum((A @ (w - w_star)) ** 2))
    assert abs(loss_w - (loss_wstar + pyth_gap)) < 1e-11
    assert loss_wstar <= loss_w + 1e-12
    checks.append({
        "name": "normal_equation_w_global_optimality",
        "passed": True,
    })

    # 5. Latent-space scaling gauge invariance (c A, c^{-1} B, c^{-1} w) & clean-algebra audit
    c_sym, a_sym, b_sym, w_sym = sp.symbols("c a b w", nonzero=True)
    assert sp.simplify((c_sym * a_sym) * (b_sym / c_sym) - a_sym * b_sym) == 0
    assert sp.simplify((c_sym * a_sym) * (w_sym / c_sym) - a_sym * w_sym) == 0
    c_val = 3.2
    A_s, B_s, w_s = c_val * A, B / c_val, w / c_val
    cf_scaled = float(
        np.sum((G - A_s @ B_s.T - beta[None, :]) ** 2)
        + rho * np.sum((A_s @ w_s - r + e) ** 2)
    )
    assert abs(cf_scaled - cf_obj) < 1e-11
    checks.append({
        "name": "latent_gauge_invariance_and_clean_audit",
        "passed": True,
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
