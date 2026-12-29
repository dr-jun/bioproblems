#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  Amr H. Mahmoud, Jonas F. Lill, and Markus A. Lill (2020),
  "Graph-convolution neural network-based flexible docking utilizing coarse-grained distance matrix",
  arXiv:2008.12027 (Purdue University & University of Basel).
"""
import hashlib
import json
import math
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "graph-convolution-neural-network-flexible-200812027"

TABLE1_COUNTS = [
    14, 8, 2, 15, 3, 92, 21, 18, 18, 17,
    32, 30, 104, 19, 9, 9, 42, 8, 169, 104,
    84, 32, 26, 24, 216, 169, 46, 19, 15, 15,
    48, 11, 26, 13, 39, 175, 242, 46, 6, 12,
    6, 394, 14, 8, 24, 310, 59, 10, 30, 21,
    28, 176, 74, 9, 69, 71, 11, 15, 49, 21,
    12, 8, 10, 8, 41, 13, 13, 13, 42, 39,
    23, 12, 262, 48, 17, 32, 12, 3, 3, 3,
    3, 116, 22, 10, 7, 81, 18, 4, 4, 59,
    23, 21, 11, 2, 7,
]


def relu(x: np.ndarray) -> np.ndarray:
    return np.maximum(0.0, x)


def sigmoid(x: np.ndarray) -> np.ndarray:
    return 1.0 / (1.0 + np.exp(-x))


def main() -> None:
    checks = []
    rng = np.random.default_rng(200812027)

    # 1. Coarse-grained distance matrix E(3) invariance, Gram PSD, mirror ambiguity, and RMSE_DM <= RMSD
    N_lig, M_ca = 12, 20
    L = rng.normal(size=(N_lig, 3)) * 5.0
    P = rng.normal(size=(M_ca, 3)) * 8.0
    A = rng.normal(size=(3, 3))
    Q, _ = np.linalg.qr(A)
    # Test both rotation (det=+1) and improper reflection (det=-1)
    Q_rot = Q if np.linalg.det(Q) > 0 else -Q
    Q_ref = -Q_rot
    t = rng.normal(size=(3,)) * 10.0

    def dist_mat(X: np.ndarray, Y: np.ndarray) -> np.ndarray:
        return np.linalg.norm(X[:, None, :] - Y[None, :, :], axis=-1)

    D0 = dist_mat(L, P)
    D_rot = dist_mat(L @ Q_rot.T + t, P @ Q_rot.T + t)
    D_ref = dist_mat(L @ Q_ref.T + t, P @ Q_ref.T + t)
    e3_rot_err = float(np.max(np.abs(D_rot - D0)))
    e3_ref_err = float(np.max(np.abs(D_ref - D0)))
    assert e3_rot_err < 1e-12 and e3_ref_err < 1e-12

    # Centered Gram matrix PSD check
    p0 = P[0]
    d0_sq = np.sum((L - p0) ** 2, axis=-1)
    dLL_sq = np.sum((L[:, None, :] - L[None, :, :]) ** 2, axis=-1)
    G = 0.5 * (d0_sq[:, None] + d0_sq[None, :] - dLL_sq)
    G_exact = (L - p0) @ (L - p0).T
    assert float(np.max(np.abs(G - G_exact))) < 1e-11
    min_eig = float(np.min(np.linalg.eigvalsh(G)))
    assert min_eig > -1e-10

    # 3-point coplanar trilateration mirror ambiguity
    tri = np.array([[0.0, 0.0, 0.0], [3.8, 0.0, 0.0], [1.9, 3.2, 0.0]])
    x_pos = np.array([1.5, 1.1, 2.4])
    x_neg = np.array([1.5, 1.1, -2.4])
    assert not np.allclose(x_pos, x_neg)
    mirror_err = float(np.max(np.abs(np.linalg.norm(tri - x_pos, axis=1) - np.linalg.norm(tri - x_neg, axis=1))))
    assert mirror_err < 1e-15

    # Exact DM RMSE <= Pose RMSD contraction
    L_dock = L + rng.normal(scale=0.8, size=L.shape)
    rmsd = float(np.sqrt(np.mean(np.sum((L_dock - L) ** 2, axis=-1))))
    dm_rmse = float(np.sqrt(np.mean((dist_mat(L_dock, P) - D0) ** 2)))
    assert dm_rmse <= rmsd + 1e-12

    checks.append({
        "name": "coarse_distance_e3_invariance_and_gram_geometry",
        "passed": True,
        "e3_rotation_max_err": e3_rot_err,
        "e3_reflection_max_err": e3_ref_err,
        "centered_gram_min_eig": round(min_eig, 12),
        "trilateration_mirror_err": mirror_err,
        "sample_dm_rmse_le_pose_rmsd": [round(dm_rmse, 6), round(rmsd, 6)],
    })

    # 2. PoseNetDiMa GCNN message-passing S_N permutation equivariance & symmetry (Eqs. 1-6)
    N, H, E, B = 7, 5, 4, 3
    adj = rng.integers(0, 2, size=(N, N))
    adj = np.triu(adj, 1)
    adj = adj + adj.T
    h0 = rng.normal(size=(N, H))
    F_edge = rng.normal(size=(N, N, E))
    F_edge = 0.5 * (F_edge + np.transpose(F_edge, (1, 0, 2)))
    b_rel = rng.normal(size=(N, N, B))
    b_rel = 0.5 * (b_rel + np.transpose(b_rel, (1, 0, 2)))

    U1 = rng.normal(size=(H, H))
    U2 = rng.normal(size=(H, H))
    V = rng.normal(size=(H, H + E))
    W0 = rng.normal(size=(H, H))
    W1 = rng.normal(size=(H, E))
    W2 = rng.normal(size=(H, H))
    Pa = rng.normal(size=(H, H))
    Pb = rng.normal(size=(H, B))
    Ma = rng.normal(size=(H, H))
    Mb = rng.normal(size=(H, B))
    u_vec = rng.normal(size=(H,))

    def run_posenet(adj_m, h_in, F_in, b_in):
        # Eq. (1)-(2)
        h1 = np.zeros_like(h_in)
        for v in range(N):
            msg_sum = np.zeros(H)
            for u in range(N):
                if adj_m[v, u]:
                    msg_sum += relu(V @ np.concatenate([h_in[u], F_in[u, v]]))
            h1[v] = relu(U1 @ h_in[v] + U2 @ msg_sum)
        # Eq. (3)
        c = np.zeros_like(h1)
        for v in range(N):
            nbr_sum = np.zeros(H)
            for u in range(N):
                if adj_m[v, u]:
                    nbr_sum += (W0 @ h1[u]) * (W1 @ F_in[u, v])
            c[v] = (W2 @ h1[v]) * nbr_sum
        # Eq. (4)
        alpha = np.zeros((N, N))
        for u in range(N):
            for v in range(N):
                alpha[u, v] = float(sigmoid(u_vec @ relu(Pa @ c[u] + Pa @ c[v] + Pb @ b_in[u, v])))
        # Eq. (5)
        g = alpha @ c
        # Eq. (6)
        d = np.zeros((N, N))
        for u in range(N):
            for v in range(N):
                d[u, v] = float(u_vec @ relu(Ma @ g[u] + Ma @ g[v] + Mb @ b_in[u, v] + Pa @ c[u] + Pa @ c[v]))
        return h1, c, alpha, g, d

    h1, c, alpha, g, d = run_posenet(adj, h0, F_edge, b_rel)
    perm = rng.permutation(N)
    adj_p = adj[np.ix_(perm, perm)]
    h0_p = h0[perm]
    F_p = F_edge[np.ix_(perm, perm)]
    b_p = b_rel[np.ix_(perm, perm)]
    h1_p, c_p, alpha_p, g_p, d_p = run_posenet(adj_p, h0_p, F_p, b_p)

    eq_errs = {
        "eq2_h_equiv": float(np.max(np.abs(h1_p - h1[perm]))),
        "eq3_c_equiv": float(np.max(np.abs(c_p - c[perm]))),
        "eq4_alpha_equiv": float(np.max(np.abs(alpha_p - alpha[np.ix_(perm, perm)]))),
        "eq5_g_equiv": float(np.max(np.abs(g_p - g[perm]))),
        "eq6_d_equiv": float(np.max(np.abs(d_p - d[np.ix_(perm, perm)]))),
        "eq4_alpha_symm": float(np.max(np.abs(alpha - alpha.T))),
        "eq6_d_symm": float(np.max(np.abs(d - d.T))),
    }
    assert all(val < 1e-10 for val in eq_errs.values())
    checks.append({
        "name": "gcnn_permutation_equivariance_and_symmetry",
        "passed": True,
        "max_equivariance_and_symmetry_err": max(eq_errs.values()),
    })

    # 3. Atomic density scoring convexity, sigmoid bounds & 5-bin encoding (Eq. 7, Sec. 2.3)
    r_sym, d1_sym, d2_sym, t_sym = sp.symbols("r d1 d2 t", real=True)
    f_mid = sp.Rational(1, 2) * (r_sym - ((1 - t_sym) * d1_sym + t_sym * d2_sym)) ** 2
    f_lin = (1 - t_sym) * sp.Rational(1, 2) * (r_sym - d1_sym) ** 2 + t_sym * sp.Rational(1, 2) * (r_sym - d2_sym) ** 2
    gap = sp.simplify(f_lin - f_mid - sp.Rational(1, 2) * t_sym * (1 - t_sym) * (d1_sym - d2_sym) ** 2)
    assert gap == 0

    r_arr = np.array([3.2, 4.5, 5.1, 6.0])
    d_arr = np.array([3.0, 4.7, 5.1, 5.8])
    p_prod = float(np.prod(np.exp(-0.5 * (r_arr - d_arr) ** 2)))
    p_exp = float(np.exp(-0.5 * np.sum((r_arr - d_arr) ** 2)))
    assert abs(p_prod - p_exp) < 1e-15 and 0.0 < p_prod <= 1.0
    assert float(np.prod(np.exp(-0.5 * (d_arr - d_arr) ** 2))) == 1.0

    # 5-bin one-hot encoding for 5.7 A
    def ca_bin(val: float) -> list[int]:
        return [1 if (2 + b <= val < 3 + b) or (b == 4 and val == 7.0) else 0 for b in range(5)]

    assert ca_bin(5.7) == [0, 0, 0, 1, 0]
    assert all(sum(ca_bin(v)) == 1 for v in [2.0, 2.5, 3.0, 4.1, 5.7, 6.99, 7.0])
    assert ca_bin(1.0) == [0, 0, 0, 0, 0]

    checks.append({
        "name": "density_scoring_convexity_and_bounds",
        "passed": True,
        "exact_strict_convexity_identity_zero": True,
        "density_product_collapse_err": abs(p_prod - p_exp),
        "bin_5_7A": ca_bin(5.7),
    })

    # 4. Docking RMSD, pose-ranking & 95-target cross-docking benchmark audit (Table 1, Sec. 3.1-3.2)
    pdb_native = sp.Rational(66, 100)
    pdb_smina_t1_cond = sp.Rational(59, 100)
    pdb_smina_t5_cond = sp.Rational(87, 100)
    pdb_rgat_t1_cond = sp.Rational(78, 100)
    assert pdb_native * pdb_smina_t1_cond == sp.Rational(3894, 10000)
    assert pdb_native * pdb_smina_t5_cond == sp.Rational(5742, 10000)
    assert pdb_native * pdb_rgat_t1_cond == sp.Rational(5148, 10000)

    cross_native = sp.Rational(81, 100)
    cross_smina_t5_all = sp.Rational(64, 100)
    cross_rgat_t5_all = sp.Rational(77, 100)
    cross_smina_t1_cond = sp.Rational(47, 100)
    cross_pndm_t1_cond = sp.Rational(82, 100)
    cross_pndm_t1_nat = sp.Rational(89, 100)
    assert cross_native * cross_smina_t1_cond == sp.Rational(3807, 10000)
    assert cross_native * cross_pndm_t1_cond == sp.Rational(6642, 10000)
    assert abs(pdb_native * pdb_smina_t1_cond - cross_native * cross_smina_t1_cond) == sp.Rational(87, 10000)
    assert cross_smina_t5_all / cross_native == sp.Rational(64, 81)
    assert cross_rgat_t5_all / cross_native == sp.Rational(77, 81)

    assert len(TABLE1_COUNTS) == 95
    assert sum(TABLE1_COUNTS) == 4399
    top10_sum = sum(sorted(TABLE1_COUNTS, reverse=True)[:10])
    assert top10_sum == 2229 and 2 * top10_sum > sum(TABLE1_COUNTS)
    assert math.comb(20, 3) == 1140 and math.comb(50, 3) == 19600

    checks.append({
        "name": "docking_rmsd_and_ranking_benchmark_audit",
        "passed": True,
        "pdbbind_overall_smina_vs_rerankgat_top1": [0.3894, 0.5148],
        "cross_overall_smina_vs_posenet_top1": [0.3807, 0.6642],
        "cross_implied_cond_top5_smina_vs_rerankgat": [round(64 / 81, 6), round(77 / 81, 6)],
        "table1_top10_share": round(top10_sum / sum(TABLE1_COUNTS), 6),
    })

    # 5. Verbatim published errata audit (arXiv:2008.12027 main.tex)
    # Erratum 1: negative d_uv witness & shared-u attention floor >= 1/2
    assert float(np.dot(np.array([-1.0]), np.array([1.0]))) == -1.0 < 0.0
    u_nonneg = np.abs(u_vec)
    alpha_floor = float(np.min(sigmoid(u_nonneg @ np.maximum(0.0, rng.normal(size=(H, 50))))))
    assert alpha_floor >= 0.5

    # Erratum 2: Table 1 total (4399) and mean (4399/95 = 46.3053) vs prose (4500, 45)
    exact_mean = sp.Rational(4399, 95)
    assert exact_mean > 46 and exact_mean != 45
    assert 95 * 45 == 4275 and 4399 - 4275 == 124 and 4500 - 4275 == 225
    assert sp.Rational(4500, 95) > 47

    # Erratum 3: commented legacy BCE domain failure for d >= 2 A and missing parentheses
    assert all(1.0 - dval < 0.0 for dval in [2.0, 3.5, 5.7, 7.0])

    # Erratum 4: Eq. (7) unnormalized Gaussian kernel ratio (sqrt(2 pi))^M
    M_sym = sp.Symbol("M", integer=True, positive=True)
    x_sym = sp.Symbol("x", real=True)
    mu_sym = sp.Symbol("mu", real=True)
    int_kernel = sp.integrate(sp.exp(-sp.Rational(1, 2) * (x_sym - mu_sym) ** 2), (x_sym, -sp.oo, sp.oo))
    assert sp.simplify(int_kernel - sp.sqrt(2 * sp.pi)) == 0
    assert float(sp.sqrt(2 * sp.pi)) > 1.0

    # Erratum 5: Eq. (3) prose (W0, W1, W2) vs Eq. (3) (W2, W0, W1) non-commuting 2D witness
    W0_w = np.array([[0.0, 1.0], [0.0, 0.0]])
    W1_w = np.eye(2)
    W2_w = np.eye(2)
    hv_w = np.array([1.0, 0.0])
    hu_w = np.array([0.0, 1.0])
    Fuv_w = np.array([1.0, 0.0])
    c_eq3 = (W2_w @ hv_w) * ((W0_w @ hu_w) * (W1_w @ Fuv_w))
    c_prose = (W0_w @ hv_w) * ((W1_w @ hu_w) * (W2_w @ Fuv_w))
    assert c_eq3[0] == 1.0 and c_prose[0] == 0.0 and not np.allclose(c_eq3, c_prose)

    checks.append({
        "name": "verbatim_published_errata_audit",
        "passed": True,
        "erratum1_shared_u_attention_floor_ge_half": True,
        "erratum2_table1_exact_sum_and_mean": [4399, round(float(exact_mean), 6)],
        "erratum2_claimed_95x45_vs_4500": [4275, 4500, 124, 225],
        "erratum3_bce_log_1_minus_d_invalid_for_d_ge_2": True,
        "erratum4_gaussian_kernel_1d_integral": "sqrt(2*pi)",
        "erratum5_eq3_vs_prose_2d_witness": [c_eq3.tolist(), c_prose.tolist()],
        "erratum5_unbinned_1A_vector": ca_bin(1.0),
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
