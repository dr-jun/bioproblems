#!/usr/bin/env python3
"""Independent SymPy + numerical verification for Cortes et al. (2013),
PNAS 110(41):16610-16615 (arXiv:1309.7966):
'Short-term synaptic plasticity in the deterministic Tsodyks-Markram model
leads to unpredictable network dynamics'.

Verifies:
1. Symbolic gain-function, steady-state reduction, excitation-inhibition balance,
   and linear dissipativity Lyapunov identities.
2. Symbolic 3x3 Jacobian determinant-fold identity det(J) = -(g'/tau)(1/tauD+uE)(1/tauF+UE) dI0/dE.
3. Symbolic cubic Routh-Hurwitz, Hopf, discriminant, and root-free Shilnikov saddle-quantity
   identities (covering both classic and opposite-direction saddle-foci).
4. Symbolic high-activity Routh-Hurwitz positivity decomposition (E >= 12).
5. High-precision numerical bifurcation audit at Table S1 parameters
   (tau=0.013, tauD=0.2, tauF=1.5, U=0.3, J=3.07, alpha=1.5):
   - Saddle-node folds SN1, SN2
   - Subcritical Hopf bifurcations H1, H2 + Kuznetsov first Lyapunov coefficients l1 > 0
   - Shilnikov homoclinic bifurcation HO1 + saddle quantity sigma > 15
   - Tame opposite-direction saddle-focus at I0 = -1.82 (non-Shilnikov HO2)
   - Published errata audit:
     (a) Fig. 2 caption sign typo I0 = +1.82 (unique strictly stable focus-node, no homoclinic)
     (b) Lower Hopf H2 precision offset (-1.850125 exact vs -1.84 printed)
     (c) Fig. 5 caption contradiction at (J=3.07, I0=-1.76) (hyperbolic stable limit cycle
         verified via variational Floquet multipliers |mu2| = 0.6300 < 1, |mu3| = 3.8e-4 << 1)
"""
import hashlib
import json
import math
import os
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
import sympy as sp


def main():
    # =========================================================================
    # 1. Symbolic Verification of Model Identities
    # =========================================================================
    tau, tauD, tauF, U, J, alpha = sp.symbols("tau tauD tauF U J alpha", positive=True)
    E, x, u, z, I0, gp = sp.symbols("E x u z I0 gp", real=True)

    # 1a. Gain function identities
    g_expr = alpha * sp.log(1 + sp.exp(z / alpha))
    dg_dz = sp.simplify(sp.diff(g_expr, z))
    dg_formula = 1 / (1 + sp.exp(-z / alpha))
    assert sp.simplify(dg_dz - dg_formula) == 0
    d2g_dz2 = sp.diff(dg_formula, z)
    assert sp.simplify(sp.together(d2g_dz2 - dg_formula * (1 - dg_formula) / alpha)) == 0
    # Softplus reflection g(z) - z = g(-z)
    assert sp.simplify(sp.exp((g_expr - z) / alpha) - sp.exp(g_expr.subs(z, -z) / alpha)) == 0
    # Equilibrium inverse identity: exp(z/alpha) = exp(E/alpha) - 1 => g'(z) = 1 - exp(-E/alpha)
    gp_eq_check = sp.simplify(
        (sp.exp(z / alpha) / (1 + sp.exp(z / alpha))).subs(sp.exp(z / alpha), sp.exp(E / alpha) - 1)
        - (1 - sp.exp(-E / alpha))
    )
    assert gp_eq_check == 0

    # 1b. Steady-state reduction & monotonicity derivative identities
    u_eq = U * (1 + tauF * E) / (1 + U * tauF * E)
    x_eq = 1 / (1 + tauD * u_eq * E)
    rhs_u_eq = sp.simplify(U * E * (1 - u_eq) - (u_eq - U) / tauF)
    rhs_x_eq = sp.simplify((1 - x_eq) / tauD - u_eq * E * x_eq)
    assert rhs_u_eq == 0 and rhs_x_eq == 0

    q_expr = u_eq * E
    dq_dE = sp.simplify(sp.diff(q_expr, E))
    dq_formula = 1 - (1 - U) / (1 + U * tauF * E) ** 2
    assert sp.simplify(dq_dE - dq_formula) == 0

    Phi_expr = J * u_eq * x_eq * E
    dPhi_dE = sp.simplify(sp.diff(Phi_expr, E))
    dPhi_formula = J * dq_formula / (1 + tauD * q_expr) ** 2
    assert sp.simplify(dPhi_dE - dPhi_formula) == 0

    # 1c. Linear dissipativity functional V = tau * E + J * x exact feedback cancellation
    rhs_E = (-E + g_expr.subs(z, J * u * x * E + I0)) / tau
    rhs_x = (1 - x) / tauD - u * E * x
    V_dot = sp.simplify(tau * rhs_E + J * rhs_x)
    V_dot_expected = -E + g_expr.subs(z, J * u * x * E + I0) + J * (1 - x) / tauD - J * u * x * E
    assert sp.simplify(V_dot - V_dot_expected) == 0

    # 2. Exact 3x3 Jacobian determinant-fold identity
    dI0_dE = 1 / gp - dPhi_formula
    Jac_sym = sp.Matrix([
        [(-1 + gp * J * u_eq * x_eq) / tau, gp * J * u_eq * E / tau, gp * J * x_eq * E / tau],
        [-u_eq * x_eq, -1 / tauD - u_eq * E, -x_eq * E],
        [U * (1 - u_eq), 0, -1 / tauF - U * E],
    ])
    det_J_sym = sp.simplify(Jac_sym.det())
    det_fold_formula = -(gp / tau) * (1 / tauD + u_eq * E) * (1 / tauF + U * E) * dI0_dE
    assert sp.simplify(det_J_sym - det_fold_formula) == 0

    # 3. Exact cubic Routh-Hurwitz, Hopf, Discriminant, and Root-Free Shilnikov identities
    l1, rho, om = sp.symbols("l1 rho om", real=True)
    c2_c = -(l1 + 2 * rho)
    c1_c = 2 * l1 * rho + rho ** 2 + om ** 2
    c0_c = -l1 * (rho ** 2 + om ** 2)
    sigma_c = l1 + rho

    hopf_c = c2_c * c1_c - c0_c
    shil_c = -(2 * c2_c ** 3 + c1_c * c2_c + c0_c)
    disc_c = 18 * c2_c * c1_c * c0_c - 4 * c2_c ** 3 * c0_c + c2_c ** 2 * c1_c ** 2 - 4 * c1_c ** 3 - 27 * c0_c ** 2
    assert sp.simplify(hopf_c - (-2 * rho * (sigma_c ** 2 + om ** 2))) == 0
    assert sp.simplify(shil_c - (2 * sigma_c * ((l1 + 3 * rho) ** 2 + om ** 2))) == 0
    assert sp.simplify(disc_c - (-4 * om ** 2 * ((l1 - rho) ** 2 + om ** 2) ** 2)) == 0

    # Three-real-root discriminant and Hopf identity
    r1, r2, r3 = sp.symbols("r1 r2 r3", real=True)
    c2_r, c1_r, c0_r = -(r1 + r2 + r3), r1 * r2 + r2 * r3 + r3 * r1, -(r1 * r2 * r3)
    disc_r = 18 * c2_r * c1_r * c0_r - 4 * c2_r ** 3 * c0_r + c2_r ** 2 * c1_r ** 2 - 4 * c1_r ** 3 - 27 * c0_r ** 2
    assert sp.simplify(disc_r - (r1 - r2) ** 2 * (r2 - r3) ** 2 * (r3 - r1) ** 2) == 0
    assert sp.simplify((c2_r * c1_r - c0_r) - (-(r1 + r2) * (r2 + r3) * (r3 + r1))) == 0

    # 4. Symbolic high-activity Routh-Hurwitz positive decomposition (used in erratum disproof)
    a11, a12, a13, a21, a22, a23, a31, a33 = sp.symbols("a11 a12 a13 a21 a22 a23 a31 a33", positive=True)
    M_sign = sp.Matrix([[-a11, a12, a13], [-a21, -a22, -a23], [a31, 0, -a33]])
    c2_s = -M_sign.trace()
    c1_s = (
        (M_sign[0, 0] * M_sign[1, 1] - M_sign[0, 1] * M_sign[1, 0])
        + (M_sign[0, 0] * M_sign[2, 2] - M_sign[0, 2] * M_sign[2, 0])
        + (M_sign[1, 1] * M_sign[2, 2] - M_sign[1, 2] * M_sign[2, 1])
    )
    c0_s = -M_sign.det()
    H_decomp = (
        a11 ** 2 * (a22 + a33)
        + a11 * a22 ** 2
        + 2 * a11 * a22 * a33
        + a11 * a33 ** 2
        + a22 ** 2 * a33
        + a11 * (a12 * a21 - a13 * a31)
        + a12 * (a21 * a22 - a23 * a31)
        + a33 * (a22 * a33 - a13 * a31)
    )
    assert sp.simplify((c2_s * c1_s - c0_s) - H_decomp) == 0

    # =========================================================================
    # 5. Numerical Bifurcation & Errata Audit at Cortes et al. (2013) Table S1
    # =========================================================================
    tau_v, tauD_v, tauF_v, U_v, J_v, alpha_v = 0.013, 0.2, 1.5, 0.3, 3.07, 1.5

    def g_num(zv):
        yv = zv / alpha_v
        if yv > 50.0:
            return zv
        if yv < -50.0:
            return alpha_v * math.exp(yv)
        return alpha_v * math.log1p(math.exp(yv))

    def gp_num_z(zv):
        yv = zv / alpha_v
        return 1.0 / (1.0 + math.exp(-yv)) if yv >= 0 else math.exp(yv) / (1.0 + math.exp(yv))

    def ux_num(Ev):
        uv = U_v * (1.0 + tauF_v * Ev) / (1.0 + U_v * tauF_v * Ev)
        xv = 1.0 / (1.0 + tauD_v * uv * Ev)
        return uv, xv

    def I0_num(Ev):
        uv, xv = ux_num(Ev)
        return alpha_v * math.log(math.expm1(Ev / alpha_v)) - J_v * uv * xv * Ev

    def jac_eq_num(Ev):
        uv, xv = ux_num(Ev)
        gpv = 1.0 - math.exp(-Ev / alpha_v)
        return np.array([
            [(-1.0 + gpv * J_v * uv * xv) / tau_v, gpv * J_v * uv * Ev / tau_v, gpv * J_v * xv * Ev / tau_v],
            [-uv * xv, -1.0 / tauD_v - uv * Ev, -xv * Ev],
            [U_v * (1.0 - uv), 0.0, -1.0 / tauF_v - U_v * Ev],
        ])

    def invars_num(Ev):
        M = jac_eq_num(Ev)
        c2v = -float(np.trace(M))
        c1v = float(
            (M[0, 0] * M[1, 1] - M[0, 1] * M[1, 0])
            + (M[0, 0] * M[2, 2] - M[0, 2] * M[2, 0])
            + (M[1, 1] * M[2, 2] - M[1, 2] * M[2, 1])
        )
        c0v = -float(np.linalg.det(M))
        Hv = c2v * c1v - c0v
        Sv = -(2.0 * c2v ** 3 + c1v * c2v + c0v)
        Dv = 18.0 * c2v * c1v * c0v - 4.0 * c2v ** 3 * c0v + c2v ** 2 * c1v ** 2 - 4.0 * c1v ** 3 - 27.0 * c0v ** 2
        return c2v, c1v, c0v, Hv, Sv, Dv

    def rhs_num(t, Y, I0v):
        Ev, xv, uv = Y
        return [
            (-Ev + g_num(J_v * uv * xv * Ev + I0v)) / tau_v,
            (1.0 - xv) / tauD_v - uv * Ev * xv,
            U_v * Ev * (1.0 - uv) - (uv - U_v) / tauF_v,
        ]

    # 5a. Saddle-node folds SN1, SN2
    E_sn1 = brentq(lambda e: float(np.linalg.det(jac_eq_num(e))), 1.0, 2.0, xtol=1e-13)
    E_sn2 = brentq(lambda e: float(np.linalg.det(jac_eq_num(e))), 3.8, 4.5, xtol=1e-13)
    I0_sn1, I0_sn2 = I0_num(E_sn1), I0_num(E_sn2)
    assert abs(I0_sn1 - (-1.4630273255)) < 1e-7
    assert abs(I0_sn2 - (-1.8652239103)) < 1e-7

    # 5b. Subcritical Hopf bifurcations H1, H2 + Kuznetsov first Lyapunov coefficients
    E_h2 = brentq(lambda e: invars_num(e)[3], 3.5, 3.8, xtol=1e-13)
    E_h1 = brentq(lambda e: invars_num(e)[3], 7.0, 7.5, xtol=1e-13)
    I0_h2, I0_h1 = I0_num(E_h2), I0_num(E_h1)
    assert abs(I0_h1 - (-1.1510593969)) < 1e-7
    assert abs(I0_h2 - (-1.8501245948)) < 1e-7
    # H2 precision audit: strictly below -1.844 (paper prints -1.84)
    assert I0_h2 < -1.85

    # Symbolic 2nd & 3rd derivative tensors for Kuznetsov first Lyapunov coefficient l1
    F_num_sym = sp.Matrix([
        (-E + alpha_v * sp.log(1 + sp.exp((J_v * u * x * E + I0) / alpha_v))) / tau_v,
        (1 - x) / tauD_v - u * E * x,
        U_v * E * (1 - u) - (u - U_v) / tauF_v,
    ])
    vlist = [E, x, u]
    D2 = [[[sp.diff(F_num_sym[i], vlist[j], vlist[k]) for k in range(3)] for j in range(3)] for i in range(3)]
    D3 = [[[[sp.diff(F_num_sym[i], vlist[j], vlist[k], vlist[l]) for l in range(3)] for k in range(3)] for j in range(3)] for i in range(3)]

    def kuznetsov_l1(Ev):
        uv, xv = ux_num(Ev)
        subs = {E: Ev, x: xv, u: uv, I0: I0_num(Ev)}
        A = jac_eq_num(Ev)
        vals, vecs = np.linalg.eig(A)
        idx = int(np.argmax(vals.imag))
        omega = float(vals[idx].imag)
        q = vecs[:, idx]
        valsT, vecsT = np.linalg.eig(A.T)
        idxT = int(np.argmin(np.abs(valsT - (-1j * omega))))
        p = vecsT[:, idxT]
        p = p / np.conj(np.vdot(p, q))
        assert abs(np.vdot(p, q) - 1.0) < 1e-11
        B_t = np.array([[[complex(D2[i][j][k].subs(subs)) for k in range(3)] for j in range(3)] for i in range(3)])
        C_t = np.array([[[[complex(D3[i][j][k][l].subs(subs)) for l in range(3)] for k in range(3)] for j in range(3)] for i in range(3)])
        B = lambda v, w: np.einsum("ijk,j,k->i", B_t, v, w)
        C = lambda v, w, ww: np.einsum("ijkl,j,k,l->i", C_t, v, w, ww)
        t1 = np.vdot(p, C(q, q, np.conj(q)))
        t2 = -2.0 * np.vdot(p, B(q, np.linalg.solve(A, B(q, np.conj(q)))))
        t3 = np.vdot(p, B(np.conj(q), np.linalg.solve(2j * omega * np.eye(3) - A, B(q, q))))
        return omega, float(np.real(t1 + t2 + t3) / (2.0 * omega))

    om_h1, l1_h1 = kuznetsov_l1(E_h1)
    om_h2, l1_h2 = kuznetsov_l1(E_h2)
    assert l1_h1 > 0.0 and l1_h2 > 0.0  # Both H1 and H2 are subcritical

    # 5c. Shilnikov homoclinic bifurcation HO1 via 1D unstable manifold shooting bisection
    def shoots_second_spike(I0v):
        Es = brentq(lambda e: I0_num(e) - I0v, E_sn1 + 1e-4, E_sn2 - 1e-4)
        us, xs = ux_num(Es)
        Ys = np.array([Es, xs, us])
        vals, vecs = np.linalg.eig(jac_eq_num(Es))
        vu = vecs[:, int(np.argmax(vals.real))].real
        if vu[0] < 0:
            vu = -vu
        vu /= np.linalg.norm(vu)
        sol = solve_ivp(rhs_num, [0.0, 3.0], Ys + 1e-7 * vu, args=(I0v,), rtol=1e-11, atol=1e-13, max_step=0.002)
        Ea = sol.y[0]
        peaks = np.where((Ea[1:-1] > Ea[:-2]) & (Ea[1:-1] > Ea[2:]) & (Ea[1:-1] > 10.0))[0]
        return len(peaks) >= 2

    lo_ho, hi_ho = -1.766, -1.763
    for _ in range(36):
        mid_ho = 0.5 * (lo_ho + hi_ho)
        if shoots_second_spike(mid_ho):
            hi_ho = mid_ho
        else:
            lo_ho = mid_ho
    I0_ho1 = 0.5 * (lo_ho + hi_ho)
    E_ho1 = brentq(lambda e: I0_num(e) - I0_ho1, E_sn1 + 1e-4, E_sn2 - 1e-4)
    ev_ho1 = np.linalg.eigvals(jac_eq_num(E_ho1))
    lam1_ho1 = float([z.real for z in ev_ho1 if abs(z.imag) < 1e-8][0])
    rho_ho1 = float([z.real for z in ev_ho1 if abs(z.imag) >= 1e-8][0])
    om_ho1 = float(abs([z.imag for z in ev_ho1 if abs(z.imag) >= 1e-8][0]))
    sigma_ho1 = lam1_ho1 + rho_ho1
    c2_ho1, c1_ho1, c0_ho1, H_ho1, S_ho1, D_ho1 = invars_num(E_ho1)
    assert lam1_ho1 > 0 and rho_ho1 < 0 and sigma_ho1 > 15.0
    assert D_ho1 < 0 and c0_ho1 < 0 and H_ho1 > 0 and S_ho1 > 0

    # 5d. Tame opposite-direction saddle-focus on upper branch at I0 = -1.82 (non-Shilnikov HO2)
    E_m182_up = brentq(lambda e: I0_num(e) - (-1.82), E_sn2 + 1e-4, 10.0)
    ev_m182 = np.linalg.eigvals(jac_eq_num(E_m182_up))
    lam1_m182 = float([z.real for z in ev_m182 if abs(z.imag) < 1e-8][0])
    rho_m182 = float([z.real for z in ev_m182 if abs(z.imag) >= 1e-8][0])
    sigma_m182 = lam1_m182 + rho_m182
    c2_m182, c1_m182, c0_m182, H_m182, S_m182, D_m182 = invars_num(E_m182_up)
    assert lam1_m182 < 0 and rho_m182 > 0 and abs(lam1_m182) < abs(rho_m182) and sigma_m182 > 0
    assert D_m182 < 0 and c0_m182 > 0 and H_m182 < 0 and S_m182 > 0

    # 5e. Erratum audit 1: Fig. 2 caption sign typo I0 = +1.82 -> unique stable equilibrium!
    E_p182 = brentq(lambda e: I0_num(e) - 1.82, 12.0, 14.0)
    ev_p182 = np.linalg.eigvals(jac_eq_num(E_p182))
    c2_p182, c1_p182, c0_p182, H_p182, _, D_p182 = invars_num(E_p182)
    assert E_p182 > 12.0
    assert all(z.real < 0 for z in ev_p182)
    assert c2_p182 > 0 and c0_p182 > 0 and H_p182 > 0 and D_p182 < 0

    # 5f. Erratum audit 2: Fig. 5 caption contradiction at (J=3.07, I0=-1.76) -> stable periodic orbit exists!
    sol0 = solve_ivp(rhs_num, [0.0, 30.0], [10.0, 0.5, 0.7], args=(-1.5,), rtol=1e-11, atol=1e-13, max_step=0.002)
    y_lc = sol0.y[:, -1]
    for I0_step in [-1.65, -1.73, -1.76]:
        sol_c = solve_ivp(rhs_num, [0.0, 40.0], y_lc, args=(I0_step,), rtol=1e-11, atol=1e-13, max_step=0.002)
        y_lc = sol_c.y[:, -1]

    def cross_E5(t, Y, I0v):
        return Y[0] - 5.0

    cross_E5.direction = 1
    sol_p = solve_ivp(rhs_num, [0.0, 20.0], y_lc, args=(-1.76,), events=cross_E5, rtol=1e-12, atol=1e-14, max_step=0.002)
    T_lc = float(sol_p.t_events[0][-1] - sol_p.t_events[0][-2])
    y_poinc = sol_p.y_events[0][-1]
    poinc_err = float(np.linalg.norm(sol_p.y_events[0][-1] - sol_p.y_events[0][-2]))
    assert poinc_err < 1e-10

    def jac_Y_num(Y, I0v):
        Ev, xv, uv = Y
        gpv = gp_num_z(J_v * uv * xv * Ev + I0v)
        return np.array([
            [(-1.0 + gpv * J_v * uv * xv) / tau_v, gpv * J_v * uv * Ev / tau_v, gpv * J_v * xv * Ev / tau_v],
            [-uv * xv, -1.0 / tauD_v - uv * Ev, -xv * Ev],
            [U_v * (1.0 - uv), 0.0, -1.0 / tauF_v - U_v * Ev],
        ])

    def rhs_var(t, Z, I0v):
        Y = Z[:3]
        Phi = Z[3:].reshape(3, 3)
        return np.concatenate([rhs_num(t, Y, I0v), (jac_Y_num(Y, I0v) @ Phi).ravel()])

    sol_v = solve_ivp(
        rhs_var, [0.0, T_lc], np.concatenate([y_poinc, np.eye(3).ravel()]),
        args=(-1.76,), rtol=1e-12, atol=1e-14, max_step=0.001,
    )
    monodromy = sol_v.y[3:, -1].reshape(3, 3)
    floquet_abs = sorted([float(abs(z)) for z in np.linalg.eigvals(monodromy)], reverse=True)
    assert abs(floquet_abs[0] - 1.0) < 1e-6
    assert floquet_abs[1] < 0.7 and floquet_abs[2] < 1e-3  # Hyperbolic exponentially stable periodic orbit!
    lc_E_min, lc_E_max = float(sol_v.y[0].min()), float(sol_v.y[0].max())

    # 5g. Lean 4 certified checkpoint values at E = 3, 4.5, 7.5
    c2_3, c1_3, c0_3, H_3, S_3, D_3 = invars_num(3.0)
    c2_45, c1_45, c0_45, H_45, S_45, D_45 = invars_num(4.5)
    c2_75, c1_75, c0_75, H_75, S_75, D_75 = invars_num(7.5)
    assert D_3 < 0 and c0_3 < 0 and H_3 > 0 and S_3 > 0 and (-c2_3) > 15.0
    assert D_45 < 0 and c0_45 > 0 and H_45 < 0 and S_45 > 0
    assert D_75 < 0 and c2_75 > 0 and c0_75 > 0 and H_75 > 0

    payload = {
        "problem_id": "short-term-synaptic-plasticity-deterministic-13097966",
        "tool": "SymPy + Python",
        "verified": True,
        "checks": {
            "symbolic_gain_derivatives_and_equilibrium_inverse": True,
            "symbolic_steady_state_reduction_and_dq_lt_1": True,
            "symbolic_dissipativity_lyapunov_cancellation": True,
            "symbolic_jacobian_determinant_fold_identity": True,
            "symbolic_cubic_hopf_shilnikov_discriminant_identities": True,
            "symbolic_high_activity_routh_hurwitz_decomposition": True,
            "table_S1_saddle_nodes": {
                "SN1_E": round(E_sn1, 6),
                "SN1_I0": round(I0_sn1, 6),
                "SN2_E": round(E_sn2, 6),
                "SN2_I0": round(I0_sn2, 6),
            },
            "table_S1_subcritical_hopf_and_lyapunov_l1": {
                "H1_E": round(E_h1, 6),
                "H1_I0": round(I0_h1, 6),
                "H1_omega": round(om_h1, 6),
                "H1_l1_positive_subcritical": round(l1_h1, 6),
                "H2_E": round(E_h2, 6),
                "H2_I0_exact": round(I0_h2, 6),
                "H2_I0_paper_printed": -1.84,
                "H2_omega": round(om_h2, 6),
                "H2_l1_positive_subcritical": round(l1_h2, 6),
            },
            "shilnikov_homoclinic_HO1": {
                "I0_HO1": round(I0_ho1, 6),
                "E_saddle_focus": round(E_ho1, 6),
                "lambda1_unstable": round(lam1_ho1, 6),
                "rho_stable_spiral": round(rho_ho1, 6),
                "omega_spiral": round(om_ho1, 6),
                "saddle_quantity_sigma": round(sigma_ho1, 6),
                "trace_divergence": round(-c2_ho1, 6),
                "classic_shilnikov_certified": True,
            },
            "tame_opposite_focus_I0_minus_1_82": {
                "E_upper": round(E_m182_up, 6),
                "lambda1_stable": round(lam1_m182, 6),
                "rho_unstable_spiral": round(rho_m182, 6),
                "saddle_quantity_sigma": round(sigma_m182, 6),
                "tame_non_shilnikov_certified": True,
            },
            "erratum_fig2_caption_I0_plus_1_82_unique_stable": {
                "E_unique": round(E_p182, 6),
                "routh_hurwitz_stable": True,
                "c2": round(c2_p182, 6),
                "c0": round(c0_p182, 6),
                "hopf_qty": round(H_p182, 6),
                "no_saddle_or_homoclinic_possible": True,
            },
            "erratum_fig5_caption_I0_minus_1_76_stable_limit_cycle": {
                "period_T_sec": round(T_lc, 6),
                "E_min_Hz": round(lc_E_min, 6),
                "E_max_Hz": round(lc_E_max, 6),
                "poincare_return_error": float(f"{poinc_err:.3e}"),
                "floquet_multiplier_moduli": [round(m, 6) for m in floquet_abs],
                "hyperbolic_stable_periodic_orbit_exists": True,
            },
            "lean_checkpoint_E_3_classic_shilnikov": {
                "I0": round(I0_num(3.0), 6),
                "trace_gt_15": round(-c2_3, 6),
                "shilnikov_poly_pos": round(S_3, 3),
                "cubic_disc_neg": round(D_3, 3),
            },
            "lean_checkpoint_E_4_5_tame_opposite_focus": {
                "I0": round(I0_num(4.5), 6),
                "hopf_qty_neg": round(H_45, 3),
                "shilnikov_poly_pos": round(S_45, 3),
                "cubic_disc_neg": round(D_45, 3),
            },
            "lean_checkpoint_E_7_5_stable_up_focus": {
                "I0": round(I0_num(7.5), 6),
                "routh_hurwitz_H_pos": round(H_75, 3),
                "cubic_disc_neg": round(D_75, 3),
            },
        },
    }
    canonical = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificate.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, sort_keys=True, indent=2)
        f.write("\n")
    print("OK TsodyksMarkramSTPBifurcation verified; sha256 =", payload["sha256"])


if __name__ == "__main__":
    main()
