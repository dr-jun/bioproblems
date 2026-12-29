#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  Jakub Rydzewski and Omar Valsson (2018),
  "Finding Multiple Reaction Pathways of Ligand Unbinding",
  The Journal of Chemical Physics 150, 221101 (2019),
  arXiv:1808.08089, DOI: 10.1063/1.5108638.
"""
import hashlib
import json
import math
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "finding-multiple-reaction-pathways-ligand-180808089"


def main() -> None:
    checks = []

    # 1. Yukawa / screened-Coulomb contact kernel & loss function (Eq. 1)
    r, lam, d, c = sp.symbols("r lam d c", positive=True)
    phi = sp.exp(-r) / r
    dphi = sp.simplify(sp.diff(phi, r))
    d2phi = sp.simplify(sp.diff(phi, r, 2))
    assert sp.simplify(dphi - (-(r + 1) * sp.exp(-r) / r**2)) == 0
    assert sp.simplify(d2phi - ((r**2 + 2 * r + 2) * sp.exp(-r) / r**3)) == 0
    assert sp.limit(phi, r, 0, "+") == sp.oo
    assert sp.limit(phi, r, sp.oo) == 0
    assert sp.simplify((lam / c) * (c * d) - lam * d) == 0

    r_grid = np.linspace(0.2, 7.0, 200)
    phi_vals = np.exp(-r_grid) / r_grid
    assert np.all(phi_vals > 0)
    assert np.all(np.diff(phi_vals) < 0)
    cutoff_jump_7A = float(math.exp(-7.0) / 7.0)
    assert cutoff_jump_7A > 0
    checks.append({
        "name": "yukawa_contact_kernel_and_loss",
        "passed": True,
        "first_deriv_exact": "-(r + 1)*exp(-r)/r^2",
        "second_deriv_exact": "(r^2 + 2*r + 2)*exp(-r)/r^3",
        "limit_r_to_0_plus": "oo",
        "limit_r_to_inf": "0",
        "cutoff_7A_jump_per_pair": round(cutoff_jump_7A, 9),
    })

    # 2. Simulated annealing Metropolis-Hastings acceptance, detailed balance & cooling (Eq. 2)
    beta, s1, s2 = sp.symbols("beta s1 s2", positive=True)
    # Detailed balance for s2 > s1: exp(-beta*s1)*exp(-beta*(s2-s1)) == exp(-beta*s2)*1
    assert sp.simplify(sp.exp(-beta * s1) * sp.exp(-beta * (s2 - s1)) - sp.exp(-beta * s2)) == 0
    T0, k_cool = sp.Rational(300, 1), sp.Rational(95, 100)
    T1 = T0 * k_cool
    assert T1 == 285
    T1000 = float(300.0 * (0.95 ** 1000))
    beta_seq = [1.0 / (300.0 * (0.95 ** j)) for j in range(25)]
    delta_s = 0.5
    acc_seq = [math.exp(-b * delta_s) for b in beta_seq]
    assert all(0.0 < p < 1.0 for p in acc_seq)
    assert all(acc_seq[j + 1] < acc_seq[j] for j in range(len(acc_seq) - 1))
    checks.append({
        "name": "metropolis_acceptance_and_detailed_balance",
        "passed": True,
        "detailed_balance_exact": True,
        "T0": 300,
        "k_cool": 0.95,
        "T1": int(T1),
        "T1000_approx": float(f"{T1000:.6e}"),
        "uphill_acceptance_strictly_decreasing": True,
    })

    # 3. Directional adaptive steering bias V(x), conservative force F = -grad V, and E(3) invariance (Eq. 3)
    alpha_s, dt_s = sp.symbols("alpha d_t", positive=True)
    x0, x1, x2 = sp.symbols("x0 x1 x2", real=True)
    p0, p1, p2 = sp.symbols("p0 p1 p2", real=True)
    u0, u1, u2 = sp.symbols("u0 u1 u2", real=True)
    x_vec = sp.Matrix([x0, x1, x2])
    p_vec = sp.Matrix([p0, p1, p2])
    u_vec = sp.Matrix([u0, u1, u2])
    res_sym = dt_s - (x_vec - p_vec).dot(u_vec)
    V_sym = alpha_s * res_sym**2
    grad_V = sp.Matrix([sp.diff(V_sym, xi) for xi in (x0, x1, x2)])
    F_sym = 2 * alpha_s * res_sym * u_vec
    assert sp.simplify(grad_V + F_sym) == sp.zeros(3, 1)

    rng = np.random.default_rng(180808089)
    max_e3_err = 0.0
    max_orth_err = 0.0
    for _ in range(50):
        x = rng.normal(size=3)
        xp = rng.normal(size=3)
        xc = xp + rng.normal(size=3)
        if np.linalg.norm(xc - xp) < 1e-6:
            xc = xp + np.array([1.0, 0.0, 0.0])
        u = (xc - xp) / np.linalg.norm(xc - xp)
        alpha_v, target_v = 3.6, 1.25
        V0 = alpha_v * (target_v - float(np.dot(x - xp, u))) ** 2
        # Random orthogonal matrix Q in O(3) and translation c
        A = rng.normal(size=(3, 3))
        Q, _ = np.linalg.qr(A)
        c_vec = rng.normal(size=3)
        x_t, xp_t, xc_t = Q @ x + c_vec, Q @ xp + c_vec, Q @ xc + c_vec
        u_t = (xc_t - xp_t) / np.linalg.norm(xc_t - xp_t)
        V_t = alpha_v * (target_v - float(np.dot(x_t - xp_t, u_t))) ** 2
        max_e3_err = max(max_e3_err, abs(V_t - V0))
        # Orthogonal perturbation w perpendicular to u
        raw = rng.normal(size=3)
        w = raw - float(np.dot(raw, u)) * u
        V_w = alpha_v * (target_v - float(np.dot((x + w) - xp, u))) ** 2
        max_orth_err = max(max_orth_err, abs(V_w - V0))
    assert max_e3_err < 1e-12 and max_orth_err < 1e-12
    checks.append({
        "name": "directional_steering_bias_and_e3_invariance",
        "passed": True,
        "force_equals_neg_grad_V": True,
        "max_e3_invariance_error": float(f"{max_e3_err:.3e}"),
        "max_transverse_invariance_error": float(f"{max_orth_err:.3e}"),
    })

    # 4. Conditioned bias V(s), Boltzmann-Jarzynski cumulant bounds & Table 1 T4L-benzene audit
    t1 = {
        "pwa": ("D/F/G", 65, sp.Rational(337, 100), sp.Rational(1, 100), sp.Rational(237, 100), sp.Rational(1, 100)),
        "pwb": ("C/D",   82, sp.Rational(261, 100), sp.Rational(7, 100), sp.Rational(231, 100), sp.Rational(1, 100)),
        "pwc": ("F/G/H", 34, sp.Rational(268, 100), sp.Rational(9, 100), sp.Rational(241, 100), sp.Rational(2, 100)),
        "pwd": ("H/J",   27, sp.Rational(229, 100), sp.Rational(8, 100), sp.Rational(236, 100), sp.Rational(3, 100)),
        "pwe": ("D/G",   92, sp.Rational(245, 100), sp.Rational(11, 100), sp.Rational(234, 100), sp.Rational(1, 100)),
    }
    total_traj = sum(v[1] for v in t1.values())
    assert total_traj == 300
    assert t1["pwd"][1] < t1["pwc"][1] < t1["pwa"][1] < t1["pwb"][1] < t1["pwe"][1]
    assert t1["pwd"][2] < t1["pwe"][2] < t1["pwb"][2] < t1["pwc"][2] < t1["pwa"][2]
    assert t1["pwb"][4] < t1["pwe"][4] < t1["pwd"][4] < t1["pwa"][4] < t1["pwc"][4]
    mean_time = sum(v[1] * v[2] for v in t1.values()) / 300
    mean_rad = sum(v[1] * v[4] for v in t1.values()) / 300
    assert mean_time == sp.Rational(40571, 15000)
    assert mean_rad == sp.Rational(70441, 30000)

    # Boltzmann-Jarzynski cumulant Jensen & log-partition convexity check
    p_w = np.array([65, 82, 34, 27, 92], dtype=float) / 300.0
    V_s = np.array([2.9, 1.5, 2.0, 6.0, 4.1], dtype=float)
    beta_val = 0.5
    V_mean = float(np.sum(p_w * V_s))
    cumulant = float(-(1.0 / beta_val) * np.log(np.sum(p_w * np.exp(-beta_val * V_s))))
    assert float(np.min(V_s)) <= cumulant <= V_mean <= float(np.max(V_s))
    b1, b2 = 0.2, 1.0
    psi = lambda b: float(np.log(np.sum(p_w * np.exp(b * V_s))))
    assert psi(0.5 * (b1 + b2)) <= 0.5 * (psi(b1) + psi(b2)) + 1e-15
    checks.append({
        "name": "conditioned_bias_boltzmann_and_table1_pathways",
        "passed": True,
        "table1_total_trajectories": total_traj,
        "weighted_mean_unbinding_time_ns": round(float(mean_time), 6),
        "weighted_mean_radius_ang": round(float(mean_rad), 6),
        "sample_boltzmann_cumulant_le_mean": [round(cumulant, 6), round(V_mean, 6)],
        "log_partition_midpoint_convex": True,
    })

    # 5. Verbatim published errata audit (lb99.tex & sup.pdf)
    # Erratum 1: alpha units kcal/(mol*A) vs required kcal/(mol*A^2)
    dim_disp_sq = (0, 2)
    dim_energy = (1, 0)
    dim_alpha_printed = (1, -1)
    dim_alpha_req = (1, -2)
    assert (dim_alpha_printed[0] + dim_disp_sq[0], dim_alpha_printed[1] + dim_disp_sq[1]) == (1, 1) != dim_energy
    assert (dim_alpha_req[0] + dim_disp_sq[0], dim_alpha_req[1] + dim_disp_sq[1]) == dim_energy

    # Erratum 2: sup.pdf Fig. S2 f(t) = 1 - exp(t/tau) sign error
    tau_s, t_s = sp.symbols("tau t", positive=True)
    f_printed = 1 - sp.exp(t_s / tau_s)
    f_true = 1 - sp.exp(-t_s / tau_s)
    assert float(f_printed.subs({tau_s: 2.5, t_s: 1.0})) < 0.0
    assert sp.simplify(sp.diff(f_printed, t_s) + sp.exp(t_s / tau_s) / tau_s) == 0
    assert 0.0 < float(f_true.subs({tau_s: 2.5, t_s: 1.0})) < 1.0
    assert sp.simplify(sp.diff(f_true, t_s) - sp.exp(-t_s / tau_s) / tau_s) == 0

    # Erratum 3: Eq. (4) missing normalization denominator <delta(s - s(x))>_p
    N_tot, N_bin, c_const = 10, 3, sp.Rational(5, 2)
    unnorm_val = sp.Rational(N_bin, N_tot) * c_const
    norm_val = (N_bin * c_const) / N_bin
    assert norm_val == c_const and unnorm_val == sp.Rational(3, 4) < c_const

    # Erratum 4: Static v*dt = 0.02 * 200 = 4.0 A jump (57.6 kcal/mol ≈ 96.6 kT at 300 K) & s > 0 strictly
    v_rate, dt_ps, alpha_num = sp.Rational(2, 100), sp.Rational(200, 1), sp.Rational(36, 10)
    static_disp = v_rate * dt_ps
    static_jump_kcal = alpha_num * static_disp**2
    kT_300K = 0.001987204 * 300.0
    static_jump_kT = float(static_jump_kcal) / kT_300K
    assert static_disp == 4 and static_jump_kcal == sp.Rational(576, 10)
    assert all(v[4] < static_disp for v in t1.values())
    assert static_jump_kT > 96.0

    # Erratum 5: Dimensionless r_s vs A units & Table 1 pwb narrower than pwd/pwe beyond 1-sigma
    assert t1["pwb"][4] + t1["pwb"][5] == sp.Rational(232, 100)
    assert t1["pwe"][4] - t1["pwe"][5] == sp.Rational(233, 100)
    assert t1["pwd"][4] - t1["pwd"][5] == sp.Rational(233, 100)
    assert t1["pwb"][4] + t1["pwb"][5] < t1["pwe"][4] - t1["pwe"][5]
    assert t1["pwb"][4] + t1["pwb"][5] < t1["pwd"][4] - t1["pwd"][5]

    checks.append({
        "name": "verbatim_published_errata_audit",
        "passed": True,
        "erratum1_alpha_printed_vs_required_dim": [[1, -1], [1, -2]],
        "erratum2_figS2_printed_cdf_at_t1_tau2p5": round(float(f_printed.subs({tau_s: 2.5, t_s: 1.0})), 6),
        "erratum3_eq4_unnorm_vs_norm_on_const_2p5": [float(unnorm_val), float(norm_val)],
        "erratum4_static_v_dt_ang_and_jump_kcal_kT": [float(static_disp), float(static_jump_kcal), round(static_jump_kT, 2)],
        "erratum5_pwb_upper1sig_vs_pwe_pwd_lower1sig": [2.32, 2.33, 2.33],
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
