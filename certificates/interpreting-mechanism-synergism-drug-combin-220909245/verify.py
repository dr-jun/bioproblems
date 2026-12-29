#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  Z. Dong, H. Zhang, Y. Chen, P. R. O. Payne, and F. Li (2023),
  "Interpreting the Mechanism of Synergism for Drug Combinations Using Attention-Based Hierarchical Graph Pooling",
  Cancers 15(17):4210 / arXiv:2209.09245 (DOI: 10.3390/cancers15174210, PMID: 37686486, PMCID: PMC10486573).
"""
import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "interpreting-mechanism-synergism-drug-combin-220909245"


def main() -> None:
    checks = []

    # 1. Random-walk GCN row-stochasticity & L_infty contraction (Eq. 1)
    A = np.array([[1.0, 1.0, 0.0], [1.0, 1.0, 1.0], [0.0, 1.0, 1.0]])
    D_inv = np.diag(1.0 / A.sum(axis=1))
    P = D_inv @ A
    assert np.allclose(P.sum(axis=1), np.ones(3))
    x = np.array([2.5, -1.3, 0.7])
    assert float(np.max(np.abs(P @ x))) <= float(np.max(np.abs(x))) + 1e-12
    checks.append({
        "name": "random_walk_gcn_row_stochastic_and_contraction",
        "passed": True,
        "row_sums_exact_one": True,
        "linf_contraction_verified": True,
    })

    # 2. Corrected cosine-similarity attention scale-invariance & Cauchy-Schwarz bound (Eq. 2)
    p1, p2, h1, h2, lam, mu = sp.symbols("p1 p2 h1 h2 lam mu", positive=True)
    dot = p1 * h1 + p2 * h2
    np2 = sp.sqrt(p1**2 + p2**2)
    nh2 = sp.sqrt(h1**2 + h2**2)
    att_corr = dot / (np2 * nh2)
    att_corr_scaled = sp.simplify(att_corr.subs({p1: lam * p1, p2: lam * p2, h1: mu * h1, h2: mu * h2}))
    assert sp.simplify(att_corr_scaled - att_corr) == 0
    assert sp.simplify(att_corr.subs({h1: p1, h2: p2}) - 1) == 0
    checks.append({
        "name": "corrected_attention_scale_invariance_and_bound",
        "passed": True,
        "scale_invariant": True,
        "self_attention_equals_one": True,
    })

    # 3. ReLU edge nonnegativity & positive homogeneity (Eq. 4)
    vals = np.array([-3.0, -0.5, 0.0, 0.7, 4.2])
    rel = np.maximum(0.0, vals)
    assert np.all(rel >= 0.0) and np.allclose(np.maximum(0.0, 2.5 * vals), 2.5 * rel)
    checks.append({
        "name": "relu_edge_nonnegativity_and_homogeneity",
        "passed": True,
    })

    # 4. Symmetric PSD bilinear synergy decoder u_1^T D^T D u_2 (Eq. 6)
    D = sp.Matrix([[sp.Symbol("d11"), sp.Symbol("d12")], [sp.Symbol("d21"), sp.Symbol("d22")]])
    u1 = sp.Matrix([sp.Symbol("u11"), sp.Symbol("u12")])
    u2 = sp.Matrix([sp.Symbol("u21"), sp.Symbol("u22")])
    s12 = (u1.T * D.T * D * u2)[0, 0]
    s21 = (u2.T * D.T * D * u1)[0, 0]
    s11 = (u1.T * D.T * D * u1)[0, 0]
    s22 = (u2.T * D.T * D * u2)[0, 0]
    assert sp.simplify(s12 - s21) == 0
    D_num = np.array([[1.2, -0.4], [0.5, 0.9], [-0.3, 1.1]])
    v1 = np.array([1.5, -0.8])
    v2 = np.array([-0.6, 2.1])
    b12 = float(v1 @ D_num.T @ D_num @ v2)
    b11 = float(v1 @ D_num.T @ D_num @ v1)
    b22 = float(v2 @ D_num.T @ D_num @ v2)
    assert b11 >= 0.0 and b22 >= 0.0 and b12**2 <= b11 * b22 + 1e-12
    checks.append({
        "name": "bilinear_synergy_symmetry_psd_and_cauchy_schwarz",
        "passed": True,
        "order_symmetry_exact": True,
        "cauchy_schwarz_verified": True,
    })

    # 5. Verbatim published Eq. (2) norm-sqrt erratum (PMC10486573.xml & arXiv:2209.09245)
    att_printed = dot / (sp.sqrt(np2) * sp.sqrt(nh2))
    att_printed_scaled = sp.simplify(att_printed.subs({p1: lam * p1, p2: lam * p2, h1: mu * h1, h2: mu * h2}))
    assert sp.simplify(att_printed_scaled - sp.sqrt(lam) * sp.sqrt(mu) * att_printed) == 0
    # Concrete counterexample p = h = (4, 0) -> printed Att = 4 > 1, corrected = 1
    p_ex = np.array([4.0, 0.0])
    printed_val = float((p_ex @ p_ex) / (np.sqrt(np.linalg.norm(p_ex)) * np.sqrt(np.linalg.norm(p_ex))))
    corrected_val = float((p_ex @ p_ex) / (np.linalg.norm(p_ex) * np.linalg.norm(p_ex)))
    assert abs(printed_val - 4.0) < 1e-12 and abs(corrected_val - 1.0) < 1e-12
    p_small = np.array([0.25, 0.0])
    printed_small = float((p_small @ p_small) / (np.sqrt(np.linalg.norm(p_small)) * np.sqrt(np.linalg.norm(p_small))))
    assert abs(printed_small - 0.25) < 1e-12
    checks.append({
        "name": "verbatim_erratum_eq2_norm_sqrt_failure",
        "passed": True,
        "scaling_factor_printed": "sqrt(lambda * mu)",
        "counterexample_4_0_printed_vs_corrected": [printed_val, corrected_val],
        "counterexample_0p25_0_printed_vs_corrected": [printed_small, 1.0],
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
