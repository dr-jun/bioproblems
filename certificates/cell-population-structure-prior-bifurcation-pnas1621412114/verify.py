#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Critical Transition Index I_C Prior to Stem-Cell Lineage Bifurcation
Problem ID: cell-population-structure-prior-bifurcation-pnas1621412114
Source: Bargaje R, Trachana K, Shelton MN, McGinnis CS, Zhou JX, Chadick C, Cook S,
        Cavanaugh C, Huang S, Hood L (2017), PNAS 114(9):2271-2276 (PMC5338498).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    # 1. Exact identity between consensus distance d = 1 - R and half-squared spherical chord distance
    x1, x2, y1, y2 = sp.symbols("x1 x2 y1 y2", real=True)
    nx = sp.sqrt(x1**2 + x2**2)
    ny = sp.sqrt(y1**2 + y2**2)
    ux = sp.Matrix([x1 / nx, x2 / nx])
    uy = sp.Matrix([y1 / ny, y2 / ny])
    R = ux.dot(uy)
    chord_half_sq = sp.simplify((ux - uy).dot(ux - uy) / 2)
    assert sp.simplify(chord_half_sq - (1 - R)) == 0

    # 2. Critical Transition Index I_C = r_G / r_C monotonicity & pre-bifurcation divergence
    rG, rC = sp.symbols("rG rC", positive=True)
    IC = rG / rC
    assert sp.simplify(sp.diff(IC, rG) - 1 / rC) == 0
    assert sp.simplify(sp.diff(IC, rC) + rG / rC**2) == 0

    # Exact cell-cell correlation drop during balanced two-branch (M vs En) priming of 2k cells:
    # k cells at +v, k cells at -v => off-diagonal cell correlation average = -1 / (2k - 1)
    k = sp.Symbol("k", integer=True, positive=True)
    same_pairs = 2 * k * (k - 1) / 2  # correlation +1
    opp_pairs = k**2                  # correlation -1
    total_pairs = 2 * k * (2 * k - 1) / 2
    rC_split = sp.simplify((same_pairs * 1 + opp_pairs * (-1)) / total_pairs)
    assert sp.simplify(rC_split + 1 / (2 * k - 1)) == 0

    # Noisy single-branch attractor vs rank-1 priming mode with SNR ratio eta^2:
    # r_C(eta) = 1 / (1 + eta^2) decreases strictly as dispersion eta grows near bifurcation
    eta = sp.Symbol("eta", positive=True)
    rC_attr = 1 / (1 + eta**2)
    assert sp.simplify(sp.diff(rC_attr, eta) + 2 * eta / (1 + eta**2) ** 2) == 0

    # 3. Exact subsampling invariance (Fig. S3): average of off-diagonal mean over all C(n, m) subsets equals full mean
    for n, m in [(5, 3), (6, 3), (6, 4)]:
        from itertools import combinations
        # Symbolic symmetric matrix entries M_{ij} for i < j
        syms = {(i, j): sp.Symbol(f"M_{i}_{j}") for i in range(n) for j in range(i + 1, n)}
        full_mean = sum(syms.values()) / sp.binomial(n, 2)
        sub_means = []
        for sub in combinations(range(n), m):
            sm = sum(syms[(sub[a], sub[b])] for a in range(m) for b in range(a + 1, m)) / sp.binomial(m, 2)
            sub_means.append(sm)
        avg_sub = sp.simplify(sum(sub_means) / len(sub_means))
        assert sp.simplify(avg_sub - full_mean) == 0

    payload = {
        "problem_id": "cell-population-structure-prior-bifurcation-pnas1621412114",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {"name": "consensus_distance_spherical_identity", "identity": "1 - R = ||u-v||^2 / 2", "ok": True},
            {"name": "ic_monotonicity_and_balanced_branch_drop", "rC_two_branch": "-1/(2*k-1)", "ok": True},
            {"name": "fig_s3_subsampling_unbiasedness_exact", "tested_pairs": [[5, 3], [6, 3], [6, 4]], "residual": 0, "ok": True},
        ],
    }
    raw = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()

    out = Path(__file__).parent / "certificate.json"
    out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"OK {payload['problem_id']} sha256={payload['sha256'][:16]}")


if __name__ == "__main__":
    main()
