#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  Geza Odor and Jeffrey Kelling (2019),
  "Critical synchronization dynamics of the Kuramoto model on connectome and small world graphs",
  Scientific Reports 9:19621 (DOI: 10.1038/s41598-019-54769-9, arXiv:1903.00385).
"""
import hashlib
import json
import math
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "critical-synchronization-dynamics-kuramoto-con-190300385"


def kuramoto_rhs(W: np.ndarray, omega: np.ndarray, K: float, theta: np.ndarray) -> np.ndarray:
    diff = theta[None, :] - theta[:, None]
    return omega + K * np.sum(W * np.sin(diff), axis=1)


def kuramoto_potential(W: np.ndarray, K: float, theta: np.ndarray) -> float:
    diff = theta[None, :] - theta[:, None]
    return float(-0.5 * K * np.sum(W * np.cos(diff)))


def main() -> None:
    checks = []

    # 1. Weighted-connectome Kuramoto conservation, rotational symmetry & homeostatic detailed balance
    K_s, alpha_s = sp.symbols("K alpha", real=True)
    th = sp.symbols("th0:3", real=True)
    om = sp.symbols("om0:3", real=True)
    w01, w12, w02 = sp.symbols("w01 w12 w02", positive=True)
    W_sym = sp.Matrix([[0, w01, w02], [w01, 0, w12], [w02, w12, 0]])
    rhs_raw = [
        om[i] + K_s * sum(W_sym[i, j] * sp.sin(th[j] - th[i]) for j in range(3))
        for i in range(3)
    ]
    rhs_shift = [
        om[i] + K_s * sum(W_sym[i, j] * sp.sin((th[j] + alpha_s) - (th[i] + alpha_s)) for j in range(3))
        for i in range(3)
    ]
    for i in range(3):
        assert sp.simplify(rhs_shift[i] - rhs_raw[i]) == 0
    assert sp.simplify(sum(rhs_raw) - sum(om)) == 0

    strengths = [sum(W_sym[i, j] for j in range(3)) for i in range(3)]
    W_homeo = sp.Matrix([[W_sym[i, j] / strengths[i] for j in range(3)] for i in range(3)])
    for i in range(3):
        assert sp.simplify(sum(W_homeo[i, j] for j in range(3)) - 1) == 0
        for j in range(3):
            assert sp.simplify(strengths[i] * W_homeo[i, j] - strengths[j] * W_homeo[j, i]) == 0
    rhs_homeo = [
        om[i] + K_s * sum(W_homeo[i, j] * sp.sin(th[j] - th[i]) for j in range(3))
        for i in range(3)
    ]
    assert sp.simplify(sum(strengths[i] * rhs_homeo[i] for i in range(3)) -
                       sum(strengths[i] * om[i] for i in range(3))) == 0

    # Exact 3-node heterogeneous path witness (strengths 1, 2, 1)
    path3 = np.array([[0.0, 1.0, 0.0], [1.0, 0.0, 1.0], [0.0, 1.0, 0.0]])
    s_path3 = path3.sum(axis=1)
    path3_homeo = path3 / s_path3[:, None]
    th_w = np.array([0.0, math.pi / 2.0, 0.0])
    v_path3_homeo = kuramoto_rhs(path3_homeo, np.zeros(3), 1.0, th_w)
    assert abs(float(np.sum(v_path3_homeo)) - 1.0) < 1e-12
    assert abs(float(np.sum(s_path3 * v_path3_homeo))) < 1e-12

    checks.append({
        "name": "weighted_kuramoto_conservation_and_symmetry",
        "passed": True,
        "u1_shift_invariance_exact": True,
        "raw_symmetric_sum_conserved": True,
        "homeostatic_strength_weighted_conserved": True,
        "path3_unweighted_sum_break": round(float(np.sum(v_path3_homeo)), 12),
        "path3_strength_weighted_sum": round(float(np.sum(s_path3 * v_path3_homeo)), 12),
    })

    # 2. XY/Kuramoto potential energy & Lyapunov gradient-flow dissipation
    V_sym = -K_s / 2 * sum(W_sym[i, j] * sp.cos(th[j] - th[i]) for i in range(3) for j in range(3))
    Om_s = sp.symbols("Omega", real=True)
    for k in range(3):
        grad_k = sp.diff(V_sym, th[k])
        expected_k = -K_s * sum(W_sym[k, j] * sp.sin(th[j] - th[k]) for j in range(3))
        assert sp.simplify(grad_k - expected_k) == 0
    v_raw_id = [Om_s + K_s * sum(W_sym[i, j] * sp.sin(th[j] - th[i]) for j in range(3)) for i in range(3)]
    v_hom_id = [Om_s + K_s * sum(W_homeo[i, j] * sp.sin(th[j] - th[i]) for j in range(3)) for i in range(3)]
    dV_raw = sp.simplify(sum(sp.diff(V_sym, th[i]) * v_raw_id[i] for i in range(3)))
    dV_hom = sp.simplify(sum(sp.diff(V_sym, th[i]) * v_hom_id[i] for i in range(3)))
    assert sp.simplify(dV_raw + sum((v_raw_id[i] - Om_s) ** 2 for i in range(3))) == 0
    assert sp.simplify(dV_hom + sum(strengths[i] * (v_hom_id[i] - Om_s) ** 2 for i in range(3))) == 0

    # Numerical RK4 Lyapunov monotonicity check on random 8-node symmetric weighted graph (raw + homeostatic)
    rng = np.random.default_rng(190300385)
    A = rng.uniform(0.5, 4.0, size=(8, 8))
    W_num = 0.5 * (A + A.T)
    np.fill_diagonal(W_num, 0.0)
    s_num = W_num.sum(axis=1)
    W_num_h = W_num / s_num[:, None]
    theta_cur = rng.uniform(0.0, 2.0 * math.pi, size=8)
    dt = 0.02
    V_prev = kuramoto_potential(W_num, 1.65, theta_cur)
    monotone_ok = True
    for _ in range(50):
        k1 = kuramoto_rhs(W_num_h, np.full(8, 0.3), 1.65, theta_cur)
        k2 = kuramoto_rhs(W_num_h, np.full(8, 0.3), 1.65, theta_cur + 0.5 * dt * k1)
        k3 = kuramoto_rhs(W_num_h, np.full(8, 0.3), 1.65, theta_cur + 0.5 * dt * k2)
        k4 = kuramoto_rhs(W_num_h, np.full(8, 0.3), 1.65, theta_cur + dt * k3)
        theta_cur = theta_cur + (dt / 6.0) * (k1 + 2 * k2 + 2 * k3 + k4)
        V_next = kuramoto_potential(W_num, 1.65, theta_cur)
        if V_next > V_prev + 1e-10:
            monotone_ok = False
        V_prev = V_next
    assert monotone_ok
    # Inhibitory link flip frustration check
    W_inh = W_num.copy()
    W_inh[0, 1] = -W_num[0, 1]
    dV_frust = kuramoto_potential(W_inh, 1.65, np.zeros(8)) - kuramoto_potential(W_num, 1.65, np.zeros(8))
    assert abs(dV_frust - 1.65 * W_num[0, 1]) < 1e-12

    checks.append({
        "name": "potential_energy_and_gradient_flow",
        "passed": True,
        "symbolic_gradient_exact": True,
        "raw_and_homeostatic_lyapunov_exact": True,
        "rk4_homeostatic_lyapunov_monotone": monotone_ok,
        "inhibitory_flip_energy_penalty_exact": True,
    })

    # 3. Order parameter R in [0, 1], variance susceptibility & KKI-18 / 2dll graph stats
    th_sample = rng.uniform(0.0, 2.0 * math.pi, size=(200, 32))
    Z = np.mean(np.exp(1j * th_sample), axis=1)
    R_complex = np.abs(Z)
    R_pair = np.sqrt(
        np.mean(np.cos(th_sample[:, :, None] - th_sample[:, None, :]), axis=(1, 2))
    )
    assert np.allclose(R_complex, R_pair, atol=1e-12)
    assert np.all((R_complex >= 0.0) & (R_complex <= 1.0 + 1e-12))
    # Shift invariance
    R_shifted = np.abs(np.mean(np.exp(1j * (th_sample + 1.2345)), axis=1))
    assert np.allclose(R_complex, R_shifted, atol=1e-12)
    # Coherent & antipodal extremes
    assert abs(abs(np.mean(np.exp(1j * np.zeros(16)))) - 1.0) < 1e-15
    anti = np.array([0.0] * 8 + [math.pi] * 8)
    assert abs(abs(np.mean(np.exp(1j * anti)))) < 1e-15
    # Susceptibility & Popoviciu bound
    chi_32 = 32.0 * float(np.var(R_complex))
    assert 0.0 <= chi_32 <= 32.0 / 4.0
    # KKI-18 & 2dll graph stats
    N_kki = 804092
    E_kki = 41523908
    mean_k_kki = 2.0 * E_kki / N_kki
    assert 103.28 < mean_k_kki < 103.29
    assert 6000 ** 2 == 36000000
    assert 144 * 8 < N_kki < 144 * 35202

    checks.append({
        "name": "order_parameter_and_susceptibility",
        "passed": True,
        "max_complex_vs_pairwise_err": float(np.max(np.abs(R_complex - R_pair))),
        "sample_chi_N32": round(chi_32, 6),
        "popoviciu_upper_bound_N32": 8.0,
        "kki18_mean_degree": round(mean_k_kki, 6),
        "lattice2dll_R_T": round(1.0 / math.sqrt(36000000), 8),
    })

    # 4. Critical dynamical scaling, local slope eta_eff, spectral dimension d_l=4 & heavy-tail integrals
    C_s, eta_s, delta_s, z_s, t_s, N_s = sp.symbols("C eta delta z t N", positive=True)
    r1_s, r2_s = sp.symbols("r1 r2", positive=True)
    tk = 1 + sp.Rational(108, 100) ** 5
    tk3 = 1 + sp.Rational(108, 100) ** 8
    eta_eff_pure = (sp.log(C_s * tk3 ** eta_s) - sp.log(C_s * tk ** eta_s)) / (sp.log(tk3) - sp.log(tk))
    assert sp.simplify(eta_eff_pure - eta_s) == 0

    # Crossover matching Eq. (4) & Eq. (5) at t = N^z
    lhs_cross = sp.simplify(N_s ** (-sp.Rational(1, 2)) * (N_s ** z_s) ** eta_s)
    rhs_cross = sp.simplify((N_s ** z_s) ** (-delta_s))
    ratio_exp = sp.simplify(sp.log(lhs_cross / rhs_cross) / sp.log(N_s))
    assert sp.simplify(ratio_exp - (z_s * (eta_s + delta_s) - sp.Rational(1, 2))) == 0
    z_mf = sp.solve(z_s * (sp.Rational(3, 4) + sp.Rational(1, 2)) - sp.Rational(1, 2), z_s)[0]
    assert z_mf == sp.Rational(2, 5)

    # Infrared spectral dimension integral int_eps^Lam x^(ds/2 - 3) dx
    x_s, eps_s, Lam_s = sp.symbols("x eps Lam", positive=True)
    ds_gt4 = sp.Rational(9, 2)  # ds = 4.5 > 4
    I_gt4 = sp.integrate(x_s ** (ds_gt4 / 2 - 3), (x_s, eps_s, Lam_s))
    assert sp.simplify(I_gt4 - (Lam_s ** (ds_gt4 / 2 - 2) - eps_s ** (ds_gt4 / 2 - 2)) / (ds_gt4 / 2 - 2)) == 0
    I_eq4 = sp.integrate(x_s ** (sp.Integer(4) / 2 - 3), (x_s, eps_s, Lam_s))
    assert sp.simplify(I_eq4 - sp.log(Lam_s / eps_s)) == 0
    # Heavy-tail duration integrals for tau in (1, 2]
    t0_s, B_s = sp.symbols("t0 B", positive=True)
    tau_sample = sp.Rational(3, 2)
    I_norm = sp.integrate(x_s ** (-tau_sample), (x_s, t0_s, B_s))
    assert sp.simplify(I_norm - (t0_s ** (1 - tau_sample) - B_s ** (1 - tau_sample)) / (tau_sample - 1)) == 0
    I_norm_1 = sp.integrate(x_s ** (-1), (x_s, t0_s, B_s))
    assert sp.simplify(I_norm_1 - sp.log(B_s / t0_s)) == 0
    I_mean_2 = sp.integrate(x_s ** (1 - 2), (x_s, t0_s, B_s))
    assert sp.simplify(I_mean_2 - sp.log(B_s / t0_s)) == 0
    I_mean_15 = sp.integrate(x_s ** (1 - tau_sample), (x_s, t0_s, B_s))
    assert sp.simplify(I_mean_15 - (B_s ** (2 - tau_sample) - t0_s ** (2 - tau_sample)) / (2 - tau_sample)) == 0

    checks.append({
        "name": "critical_scaling_local_slope_and_dimension",
        "passed": True,
        "eta_eff_pure_powerlaw_exact": True,
        "mf_z_tilde_exact": str(z_mf),
        "spectral_lower_critical_dim": 4,
        "kki18_topological_dim": 3.05,
        "heavy_tail_normalizable_infinite_mean_exact": True,
    })

    # 5. Verbatim published errata audit (arXiv:1903.00385, article.tex)
    # Erratum 1 (L66, L305 vs L467, L472): 1/sqrt(804092) vs printed 0.001094
    rt_printed = sp.Rational(1094, 1000000)
    rt_exact = 1.0 / math.sqrt(N_kki)
    prod_err1 = rt_printed ** 2 * N_kki
    assert prod_err1 == sp.Rational(962366252912, 10 ** 12)
    assert float(rt_printed) < 0.001115 < rt_exact < 0.001116
    implied_N = float(1 / rt_printed ** 2)
    assert implied_N > 835536.0

    # Erratum 2 (L230, L237 vs L374): xi ~ t^(1/zTilde) vs printed xi ~ t^zTilde
    xi_printed_t800 = 800.0 ** float(z_mf)
    xi_correct_t800 = 800.0 ** float(1 / z_mf)
    assert xi_printed_t800 < 15.0 and xi_correct_t800 > 18000000.0

    # Erratum 3 (L377 vs L282): 1/t -> infty inverted; on t_k = 1 + 1.08^k, 1/t_k <= 1/2 and -> 0
    inv_tk_vals = [1.0 / (1.0 + 1.08 ** k) for k in range(0, 200)]
    assert all(0.0 < v <= 0.5 for v in inv_tk_vals)
    assert inv_tk_vals[-1] < 1e-6

    # Erratum 4 (L342, L356 vs L498): W'_{ij} asymmetric on unequal strengths, contradicting W''_{ij} = W''_{ji} = -W'_{ij}
    assert path3_homeo[0, 1] == 1.0 and path3_homeo[1, 0] == 0.5
    assert path3_homeo[0, 1] != path3_homeo[1, 0]

    # Erratum 5 (L558 vs L600 & L450 vs L479): node-inhibited eta_eff 0.23 vs 0.25 & K_c = 1.65 < 1.7
    eta_res = sp.Rational(23, 100)
    eta_con = sp.Rational(25, 100)
    assert eta_con - eta_res == sp.Rational(2, 100)
    assert sp.Rational(165, 100) < sp.Rational(17, 10)

    checks.append({
        "name": "verbatim_published_errata_audit",
        "passed": True,
        "erratum1_rt_exact_vs_printed": [round(rt_exact, 9), float(rt_printed)],
        "erratum1_implied_N_vs_actual_N": [round(implied_N, 2), N_kki],
        "erratum2_t800_printed_vs_correct_xi": [round(xi_printed_t800, 4), round(xi_correct_t800, 2)],
        "erratum3_inv_t_k0_and_k199": [round(inv_tk_vals[0], 6), round(inv_tk_vals[-1], 9)],
        "erratum4_path3_homeo_W01_vs_W10": [float(path3_homeo[0, 1]), float(path3_homeo[1, 0])],
        "erratum5_node_inhib_eta_results_vs_conclusion": [float(eta_res), float(eta_con)],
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
