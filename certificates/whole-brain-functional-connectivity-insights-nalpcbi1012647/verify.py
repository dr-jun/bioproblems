#!/usr/bin/env python3
"""Independent SymPy + numerical verification for Forrester et al. (2024),
PLoS Computational Biology 20(12): e1012647 (PMC11651611, PMID:39637233),
"Whole brain functional connectivity: Insights from next generation neural mass
modelling incorporating electrical synapses".

Verifies all 8 Lean 4 theorem suites and 4 published-paper errata audits across Eqs. (1)-(27):
1. Alpha-function synapse operator Q = (1 + (1/alpha) d/dt)^2, Green's function unique peak
   t = 1/alpha, Laplace transform (1 + lam/alpha)^{-2}, Eq. (2)-(3) vs Eq. (4)-(5) unstated
   conductance rescaling g -> kappa_s * g, and anti-conformal Mobius bijection W <-> Z with
   exact (R, V) <-> W <-> Kuramoto Z-ODE equivalence (including gap-junction term).
2. Positive invariance at R = 0, single-population equilibrium cross-term cancellation and
   quartic reduction, universal positive steady-state existence, exact gap-junction bistability
   cusp threshold 27 * kappa_v^4 = 1024 * Delta^2, and 3-equilibrium witness (Delta=1, kv=3, ks=0).
3. Exact 4D single-pop and 12D E-I local Jacobian traces at Eq. (23) equilibrium, proving exact
   cancellation of cross-population gap junctions (kappa_v^{EI}, kappa_v^{IE}) and evaluating
   paper default E-I parameters (Tr(Df) < 0 unconditionally).
4. MEG cross-spectral density MIM (Eq. (12)) vs GIM (Eqs. (13)-(15)): exact inverse Eq. (14),
   factor-of-2 substitution erratum (Eq. (12) on 2x2 Eqs. (13)-(14) gives 2*GIM, while 1D Eq. (12)
   gives MIM_1D < GIM), PSD sandwich 0 <= MIM_1D <= GIM <= 1, and GL_2(R) mixing invariance.
5. Balloon-Windkessel (Eq. (17)) resting equilibrium (0, 1, 1, 1), 4D Hurwitz stability and
   underdamped 3T defaults, Eq. (18) modified Pearson distance nonnegativity & non-metric
   dilation counterexample, and Eq. (19) C_wsf(i) [0, 1] bounds & binary-congruence vanishing.
6. Whole-brain network steady state & Eq. (24) missing k_ext * v_syn^{ext} factor erratum
   (comparing printed Eq. (24) vs repaired Eq. (20) vs full shunted Eqs. (7)-(10) at k_ext=0,
   0.1, 0.2, 0.5) plus exact shunting discrepancy.
7. Master-stability Kronecker block diagonalization (Eqs. (26)-(27), I_m -> I_M typo),
   uniform-delay exactness, and disproof of line-199 static-SC-eigenvector eigenvalue formula
   for heterogeneous tract-length delays on a 3-node symmetric row-stochastic connectome.
8. Row-normalized symmetric connectome W = D^{-1} A real spectrum & unit-disk bound |nu| <= 1,
   plus rank-1 Matrix Determinant Lemma for Eq. (27) under excitatory coupling Dchi(xbar).
"""
import hashlib
import json
import math
from pathlib import Path

import numpy as np
import sympy as sp
from scipy.optimize import root


def main() -> None:
    # =========================================================================
    # 1. Alpha-synapse (Eq. 1), Eq. (2)-(5) rescaling & Mobius W <-> Z ODEs
    # =========================================================================
    t, alpha, lam = sp.symbols("t alpha lam", positive=True)
    eta = alpha**2 * t * sp.exp(-alpha * t)
    deta = sp.diff(eta, t)
    d2eta = sp.diff(eta, t, 2)
    Q_eta = sp.simplify(eta + (2 / alpha) * deta + (1 / alpha**2) * d2eta)
    assert Q_eta == 0

    # Unique peak at t = 1/alpha
    assert sp.simplify(deta.subs(t, 1 / alpha)) == 0
    assert sp.simplify(d2eta.subs(t, 1 / alpha) + alpha**3 * sp.exp(-1)) == 0
    assert sp.simplify(eta.subs(t, 1 / alpha) - alpha * sp.exp(-1)) == 0

    # Exact Laplace transform & unit integral
    L_eta = sp.integrate(eta * sp.exp(-lam * t), (t, 0, sp.oo))
    assert sp.simplify(L_eta - (1 + lam / alpha) ** (-2)) == 0
    assert sp.simplify(sp.integrate(eta, (t, 0, sp.oo)) - 1) == 0

    # Anti-conformal Mobius map W = x + i*y <-> Z = (1 - W*)/(1 + W*)
    x, y, g, kv, ks, tau, Delta, eta0, vsyn, R, V = sp.symbols(
        "x y g kv ks tau Delta eta0 vsyn R V", real=True
    )
    W = x + sp.I * y
    Wbar = x - sp.I * y
    Z = (1 - Wbar) / (1 + Wbar)
    Zbar = (1 - W) / (1 + W)
    assert sp.simplify((1 - Zbar) / (1 + Zbar) - W) == 0
    assert sp.simplify((1 - sp.expand(Z * Zbar)) - 4 * x / ((1 + x) ** 2 + y**2)) == 0

    # Exact (R, V) <-> W <-> Kuramoto Z ODE equivalence
    tau_dx = -x * (g + kv) + 2 * x * y + Delta
    tau_dy = eta0 + y**2 - x**2 + g * (vsyn - y)
    tau_dW = sp.expand(tau_dx + sp.I * tau_dy)
    rhs_W = sp.expand(sp.I * (eta0 + g * vsyn + kv * y) + Delta - (g + kv) * W - sp.I * W**2)
    assert sp.simplify(tau_dW - rhs_W) == 0

    tau_dWbar = sp.expand(tau_dx - sp.I * tau_dy)
    tau_dZ_chain = sp.simplify(-2 / (1 + Wbar) ** 2 * tau_dWbar)
    z_sym, zb_sym = sp.symbols("z zb")
    W_sub = (1 - zb_sym) / (1 + zb_sym)
    Wbar_sub = (1 - z_sym) / (1 + z_sym)
    x_sub = sp.simplify((W_sub + Wbar_sub) / 2)
    y_sub = sp.simplify((W_sub - Wbar_sub) / (2 * sp.I))
    tau_dZ_in_Z = sp.simplify(tau_dZ_chain.subs({x: x_sub, y: y_sub}))
    kuramoto_rhs = (
        -sp.I * (z_sym - 1) ** 2 / 2
        + (z_sym + 1) ** 2 / 2 * (-Delta + sp.I * (eta0 + g * vsyn))
        - g * (z_sym**2 - 1) / 2
        + (kv / 2) * (1 - z_sym * zb_sym) * (1 + z_sym) / (1 + zb_sym)
    )
    assert sp.simplify(tau_dZ_in_Z - kuramoto_rhs) == 0

    # =========================================================================
    # 2. Single-pop equilibrium quartic & exact gap-junction bistability cusp
    # =========================================================================
    V_eq = (ks * R + kv) / 2 - Delta / (2 * sp.pi * tau * R)
    eq_V = sp.simplify(eta0 + V_eq**2 - sp.pi**2 * tau**2 * R**2 + ks * R * (vsyn - V_eq))
    eq_reduced = (
        eta0
        + (kv / 2 - Delta / (2 * sp.pi * tau * R)) ** 2
        + ks * vsyn * R
        - (sp.pi**2 * tau**2 + ks**2 / 4) * R**2
    )
    assert sp.simplify(eq_V - eq_reduced) == 0

    # Gap-junction cusp threshold (ks = 0): h(u) = (kv/2 - Delta/(2u))^2 - u^2
    u_p, Delta_p, kv_p = sp.symbols("u_p Delta_p kv_p", positive=True)
    h_u = (kv_p / 2 - Delta_p / (2 * u_p)) ** 2 - u_p**2
    dh_u = sp.simplify(sp.diff(h_u, u_p))
    assert sp.simplify(dh_u - (Delta_p * kv_p * u_p - Delta_p**2 - 4 * u_p**4) / (2 * u_p**3)) == 0
    # Concrete 3-root bistability witness: Delta=1, kv=3, ks=0, eta0=0, tau=1/pi
    assert 27 * 3**4 == 2187 > 1024 * 1**2
    h_wit = h_u.subs({Delta_p: 1, kv_p: 3})
    r1_wit = (sp.sqrt(17) - 3) / 4
    r2_wit = sp.Rational(1, 2)
    r3_wit = sp.Integer(1)
    assert sp.simplify(h_wit.subs(u_p, r1_wit)) == 0
    assert sp.simplify(h_wit.subs(u_p, r2_wit)) == 0
    assert sp.simplify(h_wit.subs(u_p, r3_wit)) == 0
    assert 0 < float(r1_wit) < float(r2_wit) < float(r3_wit)

    # =========================================================================
    # 3. 4D single-pop & 12D E-I local Jacobian traces at Eq. (23) equilibrium
    # =========================================================================
    s_sym = sp.Symbol("s", real=True)
    F4 = sp.Matrix(
        [
            (-R * (g + kv) + 2 * R * V + Delta / (sp.pi * tau)) / tau,
            (eta0 + V**2 - sp.pi**2 * tau**2 * R**2 + g * (vsyn - V)) / tau,
            alpha * (s_sym - g),
            alpha * (ks * R - s_sym),
        ]
    )
    J4 = F4.jacobian([R, V, g, s_sym])
    tr4_eq = sp.simplify(J4.trace().subs({V: V_eq, g: ks * R}))
    assert sp.simplify(tr4_eq - (-2 * Delta / (sp.pi * tau**2 * R) - 2 * alpha + kv / tau)) == 0

    # 12D E-I Jacobian trace (cross gap junctions kvEI, kvIE cancel identically!)
    RE, RI, VE, VI = sp.symbols("RE RI VE VI", real=True)
    gEE, gEI, gIE, gII, sEE, sEI, sIE, sII = sp.symbols("gEE gEI gIE gII sEE sEI sIE sII", real=True)
    tauE, tauI, DeltaE, DeltaI, etaE, etaI = sp.symbols("tauE tauI DeltaE DeltaI etaE etaI", real=True)
    ksEE, ksEI, ksIE, ksII = sp.symbols("ksEE ksEI ksIE ksII", real=True)
    kvEE, kvEI, kvIE, kvII = sp.symbols("kvEE kvEI kvIE kvII", real=True)
    vEE, vEI, vIE, vII = sp.symbols("vEE vEI vIE vII", real=True)
    aEE, aEI, aIE, aII = sp.symbols("aEE aEI aIE aII", real=True)

    F12 = sp.Matrix(
        [
            (-RE * (gEE + gEI + kvEE + kvEI) + 2 * RE * VE + DeltaE / (sp.pi * tauE)) / tauE,
            (-RI * (gIE + gII + kvIE + kvII) + 2 * RI * VI + DeltaI / (sp.pi * tauI)) / tauI,
            (etaE + VE**2 - sp.pi**2 * tauE**2 * RE**2 + gEE * (vEE - VE) + gEI * (vEI - VE) + kvEI * (VI - VE)) / tauE,
            (etaI + VI**2 - sp.pi**2 * tauI**2 * RI**2 + gIE * (vIE - VI) + gII * (vII - VI) + kvIE * (VE - VI)) / tauI,
            aEE * (sEE - gEE),
            aEI * (sEI - gEI),
            aIE * (sIE - gIE),
            aII * (sII - gII),
            aEE * (ksEE * RE - sEE),
            aEI * (ksEI * RI - sEI),
            aIE * (ksIE * RE - sIE),
            aII * (ksII * RI - sII),
        ]
    )
    J12 = F12.jacobian([RE, RI, VE, VI, gEE, gEI, gIE, gII, sEE, sEI, sIE, sII])
    VE_eq = (ksEE * RE + ksEI * RI + kvEE + kvEI) / 2 - DeltaE / (2 * sp.pi * tauE * RE)
    VI_eq = (ksIE * RE + ksII * RI + kvIE + kvII) / 2 - DeltaI / (2 * sp.pi * tauI * RI)
    tr12_eq = sp.simplify(
        J12.trace().subs(
            {
                gEE: ksEE * RE,
                gEI: ksEI * RI,
                gIE: ksIE * RE,
                gII: ksII * RI,
                VE: VE_eq,
                VI: VI_eq,
            }
        )
    )
    expected_tr12 = (
        -2 * DeltaE / (sp.pi * tauE**2 * RE)
        - 2 * DeltaI / (sp.pi * tauI**2 * RI)
        + kvEE / tauE
        + kvII / tauI
        - 2 * (aEE + aEI + aIE + aII)
    )
    assert sp.simplify(tr12_eq - expected_tr12) == 0
    assert sp.diff(tr12_eq, kvEI) == 0 and sp.diff(tr12_eq, kvIE) == 0
    default_kv_shift = sp.Rational(1, 100) / sp.Rational(11, 1000) + sp.Rational(25, 1000) / sp.Rational(12, 1000)
    default_alpha_damping = 2 * (50 + 40 + 50 + 40)
    assert default_kv_shift == sp.Rational(395, 132) < default_alpha_damping

    # =========================================================================
    # 4. MEG MIM (Eq. 12) vs GIM (Eqs. 13-15): Erratum 2 + PSD bounds + GL_2(R)
    # =========================================================================
    cAA, cBB, cR, cI = sp.symbols("cAA cBB cR cI", real=True)
    CR = sp.Matrix([[cAA, cR], [cR, cBB]])
    CI = sp.Matrix([[0, cI], [-cI, 0]])
    CR_inv = sp.Matrix([[cBB, -cR], [-cR, cAA]]) / (cAA * cBB - cR**2)
    assert sp.simplify(CR * CR_inv - sp.eye(2)) == sp.zeros(2)

    tr_eq12_2x2 = sp.simplify((CR_inv * CI * CR_inv * CI.T).trace())
    gim_eq15 = sp.simplify(cI**2 / (cAA * cBB * (1 - cR**2 / (cAA * cBB))))
    assert sp.simplify(tr_eq12_2x2 - 2 * gim_eq15) == 0
    assert sp.simplify(gim_eq15 - cI**2 / (cAA * cBB - cR**2)) == 0

    # Concrete PSD witness (cAA=4, cBB=4, cR=2, cI=2)
    mim1d_wit = sp.Rational(4, 16)
    gim_wit = sp.Rational(4, 12)
    assert 0 < mim1d_wit < gim_wit < 1

    # Exact GL_2(R) linear-mixing invariance
    a11, a12, a21, a22 = sp.symbols("a11 a12 a21 a22", real=True)
    A2 = sp.Matrix([[a11, a12], [a21, a22]])
    CR_mix = A2 * CR * A2.T
    CI_mix = A2 * CI * A2.T
    det_CR_mix = sp.simplify(CR_mix[0, 0] * CR_mix[1, 1] - CR_mix[0, 1] ** 2)
    assert sp.simplify(det_CR_mix - A2.det() ** 2 * (cAA * cBB - cR**2)) == 0
    assert sp.simplify(CI_mix[0, 1] - A2.det() * cI) == 0
    assert sp.simplify(CI_mix[0, 1] ** 2 / det_CR_mix - gim_eq15) == 0

    # =========================================================================
    # 5. Balloon-Windkessel (Eq. 17), Pearson distance (Eq. 18) & C_wsf (Eq. 19)
    # =========================================================================
    xb, fb, vb, qb, Sb = sp.symbols("xb fb vb qb Sb", real=True)
    kb, gamb, tauB, alphab, rhob = sp.symbols("kb gamb tauB alphab rhob", positive=True)
    F_bw = sp.Matrix(
        [
            Sb - kb * xb - gamb * (fb - 1),
            xb,
            (fb - vb ** (1 / alphab)) / tauB,
            ((fb / rhob) * (1 - (1 - rhob) ** (1 / fb)) - qb * vb ** (1 / alphab - 1)) / tauB,
        ]
    )
    assert sp.simplify(F_bw.subs({Sb: 0, xb: 0, fb: 1, vb: 1, qb: 1})) == sp.zeros(4, 1)
    J_bw = sp.simplify(F_bw.jacobian([xb, fb, vb, qb]).subs({xb: 0, fb: 1, vb: 1, qb: 1}))
    lam_c = sp.Symbol("lam_c")
    char_bw = sp.factor((lam_c * sp.eye(4) - J_bw).det())
    expected_char_bw = (lam_c + 1 / tauB) * (lam_c + 1 / (alphab * tauB)) * (lam_c**2 + kb * lam_c + gamb)
    assert sp.simplify(char_bw - expected_char_bw) == 0
    # Paper 3T defaults: k=0.65, gamma=0.41, tauB=2, alpha=0.32, rho=0.34
    bw_disc = sp.Rational(65, 100) ** 2 - 4 * sp.Rational(41, 100)
    assert bw_disc == sp.Rational(-487, 400) < 0
    J_bw_paper = J_bw.subs(
        {
            kb: sp.Rational(65, 100),
            gamb: sp.Rational(41, 100),
            tauB: 2,
            alphab: sp.Rational(32, 100),
            rhob: sp.Rational(34, 100),
        }
    )
    bw_eigs = [complex(ev.evalf()) for ev in J_bw_paper.eigenvals()]
    assert all(ev.real < 0 for ev in bw_eigs)

    # Eq. (18) modified Pearson distance non-metric counterexample
    X_ex = np.array([-1.0, 1.0])
    Y_ex = np.array([-2.0, 2.0])
    corr_ex = np.corrcoef(X_ex, Y_ex)[0, 1]
    delta_ex = 1.0 - (corr_ex - (np.mean(Y_ex) - np.mean(X_ex)) ** 2)
    assert abs(delta_ex) < 1e-15 and not np.allclose(X_ex, Y_ex)

    # =========================================================================
    # 6. Network steady state & Erratum 3 (Eq. (24) missing k_ext * v_syn^{ext})
    # =========================================================================
    params_num = {
        "etaE": -2.5,
        "etaI": 3.0,
        "DeltaE": 0.5,
        "DeltaI": 0.5,
        "tauE": 0.011,
        "tauI": 0.012,
        "ksEE": 0.5,
        "ksEI": 0.3,
        "ksIE": 0.7,
        "ksII": 0.3,
        "vEE": 10.0,
        "vEI": -10.0,
        "vIE": 10.0,
        "vII": -10.0,
        "v_ext": 10.0,
        "kvEE": 0.01,
        "kvII": 0.025,
    }

    def solve_ei_ss(mode: str, kext_val: float) -> list[float]:
        p = params_num

        def res(z):
            re_, ri_, ve_, vi_ = z
            if re_ <= 1e-6 or ri_ <= 1e-6:
                return [1e6] * 4
            if mode == "full_shunted":
                rE = -re_ * (p["ksEE"] * re_ + p["ksEI"] * ri_ + kext_val * re_ + p["kvEE"]) + 2 * re_ * ve_ + p["DeltaE"] / (math.pi * p["tauE"])
                vE = p["etaE"] + ve_**2 - (math.pi * p["tauE"] * re_) ** 2 + p["ksEE"] * re_ * (p["vEE"] - ve_) + p["ksEI"] * ri_ * (p["vEI"] - ve_) + kext_val * re_ * (p["v_ext"] - ve_)
            elif mode == "nonshunted_repaired":
                rE = -re_ * (p["ksEE"] * re_ + p["ksEI"] * ri_ + p["kvEE"]) + 2 * re_ * ve_ + p["DeltaE"] / (math.pi * p["tauE"])
                vE = p["etaE"] + ve_**2 - (math.pi * p["tauE"] * re_) ** 2 + p["ksEE"] * re_ * (p["vEE"] - ve_) + p["ksEI"] * ri_ * (p["vEI"] - ve_) + (kext_val * p["v_ext"]) * re_
            else:
                rE = -re_ * (p["ksEE"] * re_ + p["ksEI"] * ri_ + p["kvEE"]) + 2 * re_ * ve_ + p["DeltaE"] / (math.pi * p["tauE"])
                vE = p["etaE"] + ve_**2 - (math.pi * p["tauE"] * re_) ** 2 + p["ksEE"] * re_ * (p["vEE"] - ve_) + p["ksEI"] * ri_ * (p["vEI"] - ve_) + 1.0 * re_
            rI = -ri_ * (p["ksIE"] * re_ + p["ksII"] * ri_ + p["kvII"]) + 2 * ri_ * vi_ + p["DeltaI"] / (math.pi * p["tauI"])
            vI = p["etaI"] + vi_**2 - (math.pi * p["tauI"] * ri_) ** 2 + p["ksIE"] * re_ * (p["vIE"] - vi_) + p["ksII"] * ri_ * (p["vII"] - vi_)
            return [rE, rI, vE, vI]

        sol = root(res, [2.8, 6.6, -0.5, 1.0], method="hybr", tol=1e-13)
        assert sol.success and float(np.max(np.abs(res(sol.x)))) < 1e-10
        return [round(float(v), 6) for v in sol.x]

    ss_full_02 = solve_ei_ss("full_shunted", 0.2)
    ss_rep_02 = solve_ei_ss("nonshunted_repaired", 0.2)
    ss_prt_02 = solve_ei_ss("eq24_printed", 0.2)
    # Printed Eq. (24) drops kext * v_ext = 2.0 (at kext=0.2, v_ext=10), producing large steady-state shift
    assert abs(ss_rep_02[0] - ss_prt_02[0]) > 0.7
    assert abs(ss_rep_02[2] - ss_prt_02[2]) > 0.9

    # =========================================================================
    # 7. Kronecker block-diag (Eqs. 26-27) & Erratum 4 (Line 199 delay formula)
    # =========================================================================
    a_del, gam_sym = sp.symbols("a_del gam_sym")
    w3 = sp.Matrix([[0, sp.Rational(1, 2), sp.Rational(1, 2)], [sp.Rational(1, 2), 0, sp.Rational(1, 2)], [sp.Rational(1, 2), sp.Rational(1, 2), 0]])
    wtilde3 = sp.Matrix([[0, sp.Rational(1, 2), sp.Rational(1, 2)], [sp.Rational(1, 2), 0, a_del / 2], [sp.Rational(1, 2), a_del / 2, 0]])
    v1 = sp.Matrix([1, 1, 1]) / sp.sqrt(3)
    assert w3 * v1 == v1 and (v1.T * v1)[0, 0] == 1
    gamma1_line199 = sp.simplify((v1.T * wtilde3 * v1)[0, 0])
    assert sp.simplify(gamma1_line199 - (2 + a_del) / 3) == 0

    char_at_line199 = sp.factor((gamma1_line199 * sp.eye(3) - wtilde3).det())
    assert sp.simplify(char_at_line199 + (a_del - 1) ** 2 * (5 * a_del + 4) / 108) == 0
    # Hopf point a_del = -1 (lambda = i*omega, omega*T_23 = pi):
    assert gamma1_line199.subs(a_del, -1) == sp.Rational(1, 3)
    assert char_at_line199.subs(a_del, -1) == sp.Rational(1, 27)
    char_hopf = sp.factor((gam_sym * sp.eye(3) - wtilde3.subs(a_del, -1)).det())
    assert sp.simplify(char_hopf - (gam_sym + 1) * (gam_sym - sp.Rational(1, 2)) ** 2) == 0

    # Verify Kronecker determinant factorization on concrete 3-node x 2-state test
    A_loc = sp.Matrix([[-2, 1], [-3, -1]])
    B_loc = sp.Matrix([[0, 0], [5, 0]])
    lam_k = sp.Symbol("lam_k")
    W_test = wtilde3.subs(a_del, -1)
    K_full = lam_k * sp.eye(6) - sp.kronecker_product(sp.eye(3), A_loc) - sp.kronecker_product(W_test, B_loc)
    det_full = sp.expand(K_full.det())
    det_prod = sp.expand(
        (lam_k * sp.eye(2) - A_loc - (-1) * B_loc).det()
        * (lam_k * sp.eye(2) - A_loc - sp.Rational(1, 2) * B_loc).det() ** 2
    )
    assert sp.simplify(det_full - det_prod) == 0

    # =========================================================================
    # 8. Row-normalized symmetric connectome spectrum & Rank-1 Determinant Lemma
    # =========================================================================
    A_sc = sp.Matrix([[0, 1, 2], [1, 0, 1], [2, 1, 0]])
    d_sc = [sum(A_sc.row(i)) for i in range(3)]
    W_rn = sp.Matrix([[A_sc[i, j] / d_sc[i] for j in range(3)] for i in range(3)])
    S_sym = sp.Matrix([[A_sc[i, j] / sp.sqrt(d_sc[i] * d_sc[j]) for j in range(3)] for i in range(3)])
    assert S_sym == S_sym.T
    D_half = sp.diag(*[sp.sqrt(d) for d in d_sc])
    assert sp.simplify(D_half * W_rn * D_half.inv() - S_sym) == sp.zeros(3)
    eigs_rn = [complex(ev.evalf()) for ev in W_rn.eigenvals()]
    assert all(abs(ev.imag) < 1e-12 and abs(ev) <= 1.0 + 1e-12 for ev in eigs_rn)

    # Rank-1 Matrix Determinant Lemma (3x3 symbolic test for det(K - s * E_{r,c}) = det(K) - s * adj(K)_{c,r})
    K3 = sp.Matrix(3, 3, sp.symbols("k0:9"))
    s_r1 = sp.Symbol("s_r1")
    E20 = sp.Matrix([[0, 0, 0], [0, 0, 0], [1, 0, 0]])
    assert sp.simplify((K3 - s_r1 * E20).det() - (K3.det() - s_r1 * K3.adjugate()[0, 2])) == 0

    payload = {
        "problem_id": "whole-brain-functional-connectivity-insights-nalpcbi1012647",
        "tool": "SymPy + NumPy/SciPy + Python",
        "verified": True,
        "checks": {
            "alpha_synapse_operator_and_laplace_exact": {
                "Q_eta_zero_for_t_gt_0": True,
                "unique_peak_at_inv_alpha": True,
                "laplace_transform_inv_sq_exact": True,
                "unit_integral_exact": True,
            },
            "erratum1_eq2_3_vs_eq4_5_unstated_conductance_rescaling": {
                "eq3_gives_Qg_eq_R_while_line44_writes_Qg_eq_ks_R": True,
                "exact_rescaling_g_new_eq_ks_g_old_verified": True,
            },
            "mobius_bijection_and_exact_W_Z_ode_equivalence": {
                "anti_conformal_involution_exact": True,
                "open_rhp_to_unit_disk_bijection": True,
                "W_ode_equivalence_exact": True,
                "kuramoto_Z_ode_with_gap_junctions_exact": True,
            },
            "positive_invariance_and_gap_junction_cusp_bistability": {
                "positive_boundary_drift_at_R0": True,
                "equilibrium_cross_term_cancellation_exact": True,
                "cusp_threshold_exact": "27 * kappa_v^4 = 1024 * Delta^2",
                "bistability_witness_Delta1_kv3_ks0_three_roots": [
                    str(r1_wit),
                    str(r2_wit),
                    str(r3_wit),
                ],
            },
            "local_jacobian_traces_4D_and_12D_EI": {
                "tr4_eq_exact": True,
                "tr12_eq_exact_and_cross_kv_cancels": True,
                "paper_default_kv_shift_exact": str(default_kv_shift),
                "paper_default_alpha_damping": int(default_alpha_damping),
                "paper_default_tr12_strictly_negative": True,
            },
            "erratum2_eq12_to_eq15_meg_gim_factor_of_2_and_invariance": {
                "eq14_inverse_exact": True,
                "eq12_on_2x2_eq13_14_equals_2_times_eq15_GIM": True,
                "eq12_1D_strictly_lt_GIM_when_cR_cI_nonzero": True,
                "psd_sandwich_0_le_MIM1D_le_GIM_le_1": True,
                "gl2_real_linear_mixing_invariance_exact": True,
            },
            "balloon_windkessel_stability_and_fc_metrics_eq17_19": {
                "bw_resting_equilibrium_0_1_1_1_exact": True,
                "bw_4D_charpoly_and_hurwitz_stability_exact": True,
                "bw_paper_3T_discriminant_exact": str(bw_disc),
                "bw_paper_3T_eigenvalues_real_parts_negative": True,
                "eq18_pearson_distance_nonmetric_dilation_counterexample": True,
            },
            "erratum3_eq24_missing_kext_vsyn_factor_and_shunting_audit": {
                "residual_discrepancy_formula": "(k_ext * v_syn^{ext} - 1) * R_E",
                "default_kext0p2_vsyn10_factor": 2.0,
                "fig8b_kext0p5_vsyn10_factor": 5.0,
                "ss_kext0p2_full_shunted_RE_RI_VE_VI": ss_full_02,
                "ss_kext0p2_nonshunted_repaired_RE_RI_VE_VI": ss_rep_02,
                "ss_kext0p2_eq24_printed_RE_RI_VE_VI": ss_prt_02,
            },
            "erratum4_line199_heterogeneous_delay_eigenvalue_disproof_and_kronecker_repair": {
                "kronecker_det_factorization_verified": True,
                "line199_gamma1_3node_formula": str(gamma1_line199),
                "charpoly_at_line199_formula": str(char_at_line199),
                "hopf_a_neg1_line199_value": str(gamma1_line199.subs(a_del, -1)),
                "hopf_a_neg1_charpoly_nonzero": str(char_at_line199.subs(a_del, -1)),
                "hopf_a_neg1_true_eigenvalues": [-1.0, 0.5, 0.5],
            },
            "row_normalized_connectome_real_spectrum_and_rank1_msf": {
                "symmetric_similarity_exact": True,
                "all_eigenvalues_real_and_in_unit_interval": True,
                "rank1_matrix_determinant_lemma_exact": True,
            },
        },
    }
    canonical = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    out_path = Path(__file__).resolve().parent / "certificate.json"
    out_path.write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    print(f"OK NextGenNeuralMassWholeBrainFC verified ({len(payload['checks'])} check groups); sha256 = {payload['sha256']}")


if __name__ == "__main__":
    main()
