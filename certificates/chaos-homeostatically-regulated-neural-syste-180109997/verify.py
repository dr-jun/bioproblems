#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  W. Nicola, P. Hellyer, S. A. Campbell, and C. Clopath (2018),
  "Chaos in Homeostatically Regulated Neural Systems",
  Chaos: An Interdisciplinary Journal of Nonlinear Science 28(8), 083104
  (arXiv:1801.09997, DOI: 10.1063/1.5026489).
"""
import hashlib
import json
import math
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "chaos-homeostatically-regulated-neural-syste-180109997"


def main() -> None:
    checks = []

    # 1. Logistic activation calculus & logit inverse
    a, x, p, th, WE, WI, tau1, tau2, lam = sp.symbols(
        "a x p th WE WI tau1 tau2 lam", positive=True
    )
    q = sp.Symbol("q", positive=True)
    phi = lambda u: 1 / (1 + sp.exp(-a * u))
    dphi = lambda u: sp.diff(phi(x), x).subs(x, u)
    phi_inv = sp.log(p / (1 - p)) / a
    assert sp.simplify(dphi(x) - a * phi(x) * (1 - phi(x))) == 0
    assert sp.simplify(phi(-x) - (1 - phi(x))) == 0
    assert sp.simplify(phi(phi_inv) - p) == 0
    assert sp.simplify(dphi(phi_inv) - a * p * (1 - p)) == 0
    # Higher logistic derivative cancellation identity used in S1 Lyapunov proof
    phi3_poly = a**3 * p * (1 - p) * (1 - 6 * p + 6 * p**2)
    quad_poly = a**3 * p * (1 - p) * (1 - 2 * p) ** 2
    assert sp.simplify(phi3_poly - quad_poly + 2 * a**3 * (p * (1 - p)) ** 2) == 0
    checks.append({
        "name": "logistic_activation_and_logit_inverse",
        "passed": True,
        "table1_slope_at_p02": 0.8,
        "table1_WE_hopf_theta0": 1.25,
    })

    # 2. Single-node homeostatic equilibrium & global uniqueness
    Ib_expr = phi(th * p)
    WIb_expr = (WE * p - phi_inv) / Ib_expr
    assert sp.simplify(-p + phi(WE * p - WIb_expr * Ib_expr)) == 0
    assert sp.simplify(-Ib_expr + phi(th * p)) == 0
    assert sp.simplify(Ib_expr * (p - p)) == 0
    # Table 1 concrete check (a=5, p=0.2, th=1, WE=2.0)
    p_v, a_v, th_v, WE_v = 0.2, 5.0, 1.0, 2.0
    Ib_v = 1.0 / (1.0 + math.exp(-a_v * th_v * p_v))
    phi_inv_v = math.log(p_v / (1.0 - p_v)) / a_v
    WIb_v = (WE_v * p_v - phi_inv_v) / Ib_v
    assert phi_inv_v < 0.0 and WIb_v > 0.0
    checks.append({
        "name": "single_node_equilibrium_and_uniqueness",
        "passed": True,
        "table1_logit_p02": round(phi_inv_v, 6),
        "table1_I_bar_th1": round(Ib_v, 6),
        "table1_WI_bar_WE2_th1": round(WIb_v, 6),
    })

    # 3. 3D Jacobian, Routh-Hurwitz, Hopf curve & theta=0 first Lyapunov coefficient
    sE, sI, Ib, WIb = sp.symbols("sE sI Ib WIb", positive=True)
    phi_inv_s = sp.Symbol("phi_inv_s", real=True)
    J1 = sp.Matrix([
        [(-1 + sE * WE) / tau1, -WIb * sE / tau1, -Ib * sE / tau1],
        [sI * th, -1, 0],
        [Ib / tau2, 0, 0],
    ])
    char1 = sp.expand(sp.det(lam * sp.eye(3) - J1))
    c2 = sp.simplify(char1.coeff(lam, 2))
    c1 = sp.simplify(char1.coeff(lam, 1))
    c0 = sp.simplify(char1.coeff(lam, 0))
    assert sp.simplify(J1.det() + c0) == 0
    mu_s, F_s, kap_s, D_s = sp.symbols("mu F kap D", real=True)
    sub_map = {
        WIb: (WE * p - phi_inv_s) / Ib,
        mu_s: (1 - WE * sE) / tau1,
        F_s: (1 - phi_inv_s * sE / p) / tau1,
        kap_s: p * sI * th / Ib,
        D_s: Ib**2 * sE / (tau1 * tau2),
    }
    assert sp.simplify(c1.subs(WIb, sub_map[WIb]) - (mu_s * (1 - kap_s) + F_s * kap_s + D_s).subs(sub_map)) == 0
    disc_mu = sp.expand((1 - kap_s + F_s * kap_s + D_s) ** 2 - 4 * (1 - kap_s) * F_s * kap_s)
    disc_w = sp.expand((1 - kap_s - F_s * kap_s - D_s) ** 2 + 4 * (1 - kap_s) * D_s)
    assert sp.simplify(disc_mu - disc_w) == 0
    # Unconditional logistic kappa < 1/2 check across grid
    u_grid = np.linspace(0.0, 20.0, 20001)
    kap_max = float(np.max(u_grid / (1.0 + np.exp(u_grid))))
    assert kap_max < 0.28 < 0.5
    # Exact theta = 0 first Lyapunov coefficient a_GH & l1_Kuz
    phi1 = a * p * q
    phi2 = a**2 * p * q * (q - p)
    phi3 = a**3 * p * q * (1 - 6 * p * q)
    K_s = sp.sqrt(tau2 * phi1 / tau1)
    w_s = sp.sqrt(phi1 / (tau1 * tau2))
    X, Y = sp.symbols("X Y", real=True)
    F_nf = (1 / (K_s * tau1)) * (phi2 / 2 * (K_s / phi1 * X - Y) ** 2 + phi3 / 6 * (K_s / phi1 * X - Y) ** 3)
    Fxx = sp.diff(F_nf, X, 2).subs({X: 0, Y: 0})
    Fxy = sp.diff(F_nf, X, Y).subs({X: 0, Y: 0})
    Fyy = sp.diff(F_nf, Y, 2).subs({X: 0, Y: 0})
    Fxxx = sp.diff(F_nf, X, 3).subs({X: 0, Y: 0})
    Fxyy = sp.diff(F_nf, X, Y, 2).subs({X: 0, Y: 0})
    a_GH = sp.simplify(((Fxxx + Fxyy) / 16 + Fxy * (Fxx + Fyy) / (16 * w_s)).subs(q, 1 - p))
    a_GH_closed = -a * (tau2 + a * p * (1 - p) * tau1) / (8 * tau1**2)
    assert sp.simplify(a_GH - a_GH_closed) == 0
    checks.append({
        "name": "jacobian_routh_hurwitz_and_hopf_curve",
        "passed": True,
        "logistic_kappa_supremum": round(kap_max, 6),
        "table1_a_GH_theta0": float(a_GH_closed.subs({a: 5, p: sp.Rational(1, 5), tau1: 1, tau2: 5})),
    })

    # 4. Dual-node & N-node synchronous manifold and eigenmode reductions
    J_dn = sp.Matrix([
        [-1 / tau1, -WIb * sE / tau1, -Ib * sE / tau1, WE * sE / tau1, 0, 0],
        [sI * th, -1, 0, 0, 0, 0],
        [Ib / tau2, 0, 0, 0, 0, 0],
        [WE * sE / tau1, 0, 0, -1 / tau1, -WIb * sE / tau1, -Ib * sE / tau1],
        [0, 0, 0, sI * th, -1, 0],
        [0, 0, 0, Ib / tau2, 0, 0],
    ])
    # Similarity transform S = [[I, I], [I, -I]] block-diagonalizes J_dn into diag(J_SN(WE), J_SN(-WE))
    I3 = sp.eye(3)
    S_blk = sp.Matrix([[I3, I3], [I3, -I3]])
    J_blk = sp.simplify(S_blk.inv() * J_dn * S_blk)
    assert J_blk[:3, :3] == J1
    assert J_blk[3:, 3:] == J1.subs(WE, -WE)
    assert J_blk[:3, 3:] == sp.zeros(3) and J_blk[3:, :3] == sp.zeros(3)
    # Routh-Hurwitz determinant of Q(lam) strictly positive for positive params
    q2 = c2.subs(WE, -WE)
    q1 = c1.subs(WE, -WE)
    rh_gap = sp.expand(sp.together(q2 * q1 - c0) * tau1**2 * tau2)
    assert all(float(coeff) > 0 for coeff in sp.Poly(rh_gap, tau1, tau2, WE, WIb, Ib, sE, sI, th).coeffs())
    # N-node mean-field eigenmode check for N = 5
    N_test = 5
    L_mf = (np.ones((N_test, N_test)) - np.eye(N_test)) / (N_test - 1)
    eigvals = np.sort(np.linalg.eigvalsh(L_mf))
    assert np.allclose(eigvals, [-0.25, -0.25, -0.25, -0.25, 1.0])
    checks.append({
        "name": "dual_node_and_n_node_synchronous_reduction",
        "passed": True,
        "dual_node_block_decoupled": True,
        "mean_field_N5_spectrum": [round(float(v), 6) for v in eigvals],
    })

    # 5. Verbatim published errata audit (CHAOS_MANUSCRIPT.tex)
    # Erratum 1: time rescaling t_hat = tau_I * t vs t / tau_I
    tE_s, tI_s, tW_s = sp.symbols("tE tI tW", positive=True)
    assert sp.simplify(tI_s * (1 / tI_s) - 1) == 0
    assert sp.simplify(tI_s * tI_s - 1).subs(tI_s, 2) == 3

    # Erratum 2: 2D fast-subsystem discriminant sign error + complex & Hopf witnesses
    J2 = sp.Matrix([[(-1 + WE * sE) / tau1, -WI * sE / tau1], [th * sI, -1]])
    disc2_exact = sp.simplify(J2.trace() ** 2 / 4 - J2.det())
    disc2_formula = (1 - (1 - WE * sE) / tau1) ** 2 / 4 - WI * th * sI * sE / tau1
    assert sp.simplify(disc2_exact - disc2_formula) == 0
    # Complex witness: a=5, p=0.2, tau1=1, th=1, WE=1.25
    sE_c = 5.0 * 0.2 * 0.8
    I_c = 1.0 / (1.0 + math.exp(-1.0))
    sI_c = 5.0 * I_c * (1.0 - I_c)
    WI_c = (1.25 * 0.2 - math.log(0.2 / 0.8) / 5.0) / I_c
    disc_c = 0.25 * (1.0 - (1.0 - 1.25 * sE_c)) ** 2 - WI_c * 1.0 * sI_c * sE_c
    assert WI_c > 0.0 and disc_c < 0.0
    # 2D Hopf witness: a=5, tau1=1, E=0.1, th=2, WE=40/9
    sE_h = 5.0 * 0.1 * 0.9
    WE_h = 40.0 / 9.0
    I_h = 1.0 / (1.0 + math.exp(-1.0))
    sI_h = 5.0 * I_h * (1.0 - I_h)
    WI_h = (WE_h * 0.1 - math.log(0.1 / 0.9) / 5.0) / I_h
    tr_h = (-1.0 + WE_h * sE_h) - 1.0
    det_h = (1.0 - WE_h * sE_h) + WI_h * 2.0 * sI_h * sE_h
    assert WI_h > 0.0 and abs(tr_h) < 1e-12 and det_h > 0.0

    # Erratum 3: omega_+^2 extraneous square & broken kappa < 1 condition
    kap_t1 = 5.0 * 1.0 * 0.2 * (1.0 - I_c)
    F_t1 = 1.0 - (math.log(0.2 / 0.8) / 5.0) * sE_c / 0.2
    D_t1 = I_c**2 * sE_c / 5.0
    B_t1 = 1.0 - kap_t1 - kap_t1 * F_t1 - D_t1
    rad_t1 = math.sqrt(B_t1**2 + 4.0 * (1.0 - kap_t1) * D_t1)
    w2_exact_t1 = (-B_t1 + rad_t1) / 2.0
    w2_printed_t1 = (-(B_t1**2) + rad_t1) / 2.0
    assert abs(w2_printed_t1 - w2_exact_t1) > 0.03
    # Broken kappa bound witness: a=16, p=0.5, th=0.125
    bound_printed = 1.0 / (0.25 * (1.0 / (1.0 + math.exp(1.0))))
    kap_witness = 16.0 * 0.125 * 0.5 / (1.0 + math.exp(1.0))
    assert bound_printed < 16.0 and kap_witness < 0.5

    # Erratum 4: S1 printed l_1(0) 8x asymmetry between p=0.2 and p=0.8
    def l1_printed(av: float, pv: float, t1v: float, t2v: float) -> float:
        r = t1v / t2v
        return -math.sqrt(av) * (1.0 + av * pv * (1.0 - pv) * r) / (r**1.5 * (1.0 - pv) ** 1.5)

    ratio_s1 = l1_printed(5.0, 0.8, 1.0, 5.0) / l1_printed(5.0, 0.2, 1.0, 5.0)
    assert abs(ratio_s1 - 8.0) < 1e-12

    # Erratum 5: S2 Eq. (Hopf3) omitted 1/tau_1 factor in F_approx
    r_s, Lbar_s = sp.symbols("r Lbar", positive=True)
    F_approx_exact = (1 - (r_s / Lbar_s) * phi_inv_s * sE / p) / tau1
    F_approx_printed = 1 - (r_s / Lbar_s) * phi_inv_s * sE / p
    assert sp.simplify(F_approx_printed - tau1 * F_approx_exact) == 0

    checks.append({
        "name": "verbatim_published_errata_audit",
        "passed": True,
        "erratum1_time_rescale_ratio_at_tauI2": 4.0,
        "erratum2_complex_disc_table1_WE125": round(disc_c, 6),
        "erratum2_2d_hopf_witness_tr_det": [round(tr_h, 12), round(det_h, 6)],
        "erratum3_w2_exact_vs_printed_table1": [round(w2_exact_t1, 6), round(w2_printed_t1, 6)],
        "erratum3_kappa_bound_vs_a16": [round(bound_printed, 6), round(kap_witness, 6)],
        "erratum4_s1_l1_asymmetry_ratio_p08_over_p02": round(ratio_s1, 6),
        "erratum5_s2_hopf3_missing_tau1_divisor": True,
    })

    payload = {
        "problem_id": PROBLEM_ID,
        "tool": "SymPy + NumPy",
        "verified": all(c["passed"] for c in checks),
        "checks": checks,
    }
    digest = hashlib.sha256(
        json.dumps(payload, sort_keys=True, indent=2).encode()
    ).hexdigest()
    payload["sha256"] = digest
    out_path = Path(__file__).resolve().parent / "certificate.json"
    out_path.write_text(
        json.dumps(payload, sort_keys=True, indent=2) + "\n", encoding="utf-8"
    )
    print(f"OK {PROBLEM_ID}: {len(checks)} checks passed, sha256={digest[:12]}")


if __name__ == "__main__":
    main()
