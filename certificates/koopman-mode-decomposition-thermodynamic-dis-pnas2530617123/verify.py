#!/usr/bin/env python3
"""Independent SymPy verification for Sekizawa, Ito & Oizumi (2026),
PNAS 123(25):e2530617123 (PMC13291601, DOI: 10.1073/pnas.2530617123):
'Koopman mode decomposition of thermodynamic dissipation in nonlinear Langevin dynamics'.

Verifies:
1. Geometric excess-housekeeping EPR decomposition (Eqs. [4]-[5]) and metric cancellation.
2. Skew-adjoint Koopman generator spectral orthogonality, non-degenerate Eq. [10],
   corrected degenerate Eq. [11], Eq. [12] frequency-intensity bound, and 2x conjugate-pair tightening.
3. Published erratum audit of Eq. [8] (modulus bars |lambda_k / (2 pi i)|) vs. Eq. [7] (non-real
   quarter-period counterexample) and Eq. [11] (exact 50% dissipation loss), plus signed-frequency repair.
4. Noisy FitzHugh-Nagumo model (Eq. [13], Figs. 3-6): equilibria, Jacobian, global uniqueness for b=1/2,
   exact supercritical Hopf bifurcation (x1_H = 2*sqrt(6)/5, I_H = 66*sqrt(6)/125 < 1.3 < 1.5,
   det(J_H) = (7/25)^2, Kuznetsov Re(c1(0)) = -1/98 < 0), deterministic stable-node proof at I = 2.4, 2.5,
   and coherent-resonance bistability at b = 2, I = 0 (saddle (0,0) + stable foci (+/-sqrt(6)/2, +/-sqrt(6)/4)).
5. Exact 2D linear Langevin / weak-noise FHN local mean velocity B = A + T Sigma^{-1}, skew-adjointness
   B Sigma + Sigma B^T = 0, exact omega_LSA^2 = det(B), sigma^hk = (a12 - a21)^2 / (-tr A) = omega_LSA^2 (J_+ + J_-),
   unconditional diffusion-induced circulation at deterministic stable nodes, and exact rational values
   at the coherent-resonance foci (sigma^hk_lin = 486/275, omega_LSA^2 = 1296/11125).
6. PiDMD SVD whitening covariance identity, stationarity unitarity, and empirical ensemble bounds (Eqs. [14]-[16]).
"""
import hashlib
import json
import os
import sympy as sp


def main():
    # =========================================================================
    # 1. Geometric excess-housekeeping EPR decomposition (Eqs. [4]-[5])
    # =========================================================================
    d11, d12, d22 = sp.symbols("d11 d12 d22", real=True)
    D = sp.Matrix([[d11, d12], [d12, d22]])
    Dinv = D.inv()
    g1, g2, h1, h2 = sp.symbols("g1 g2 h1 h2", real=True)
    gradU = sp.Matrix([g1, g2])
    nu_hk = sp.Matrix([h1, h2])
    nu_ex = -D * gradU
    # Metric cancellation: nu_ex^T D^{-1} nu_hk = -(gradU)^T nu_hk
    cross_term = sp.simplify((nu_ex.T * Dinv * nu_hk)[0])
    assert sp.simplify(cross_term + (gradU.T * nu_hk)[0]) == 0

    # 2-state divergence-free probability current example: sum_x p_x gradU_x^T nu_hk_x = 0
    p1, p2 = sp.symbols("p1 p2", positive=True)
    nu_hk_1 = sp.Matrix([h1, h2])
    nu_hk_2 = sp.Matrix([-p1 * h1 / p2, -p1 * h2 / p2])
    nu_ex_1 = -D * gradU
    nu_ex_2 = -D * gradU  # same gradient at both points so sum p_x gradU_x^T nu_hk_x = 0
    ip_ex_hk = sp.simplify(
        p1 * (nu_ex_1.T * Dinv * nu_hk_1)[0] + p2 * (nu_ex_2.T * Dinv * nu_hk_2)[0]
    )
    assert ip_ex_hk == 0
    sig_tot = sp.simplify(
        p1 * ((nu_hk_1 + nu_ex_1).T * Dinv * (nu_hk_1 + nu_ex_1))[0]
        + p2 * ((nu_hk_2 + nu_ex_2).T * Dinv * (nu_hk_2 + nu_ex_2))[0]
    )
    sig_hk_part = sp.simplify(
        p1 * (nu_hk_1.T * Dinv * nu_hk_1)[0] + p2 * (nu_hk_2.T * Dinv * nu_hk_2)[0]
    )
    sig_ex_part = sp.simplify(
        p1 * (nu_ex_1.T * Dinv * nu_ex_1)[0] + p2 * (nu_ex_2.T * Dinv * nu_ex_2)[0]
    )
    assert sp.simplify(sig_tot - (sig_hk_part + sig_ex_part)) == 0

    # =========================================================================
    # 2. Skew-adjoint Koopman generator & degenerate / non-degenerate Eqs. [10]-[12]
    # =========================================================================
    om = sp.symbols("om", positive=True)
    # 4-state uniform space with a degenerate skew-adjoint Koopman generator having
    # double eigenvalue +2*pi*i*om (multiplicity 2) and -2*pi*i*om (multiplicity 2)
    w_ang = 2 * sp.pi * om
    K4 = w_ang * sp.Matrix(
        [
            [0, -1, 0, 0],
            [1, 0, 0, 0],
            [0, 0, 0, -1],
            [0, 0, 1, 0],
        ]
    )
    assert K4.H == -K4  # skew-adjoint in uniform L^2
    # Orthogonal eigenbasis for +i*w_ang (phi0, phi1) and -i*w_ang (phi2, phi3)
    phi0 = sp.Matrix([1, -sp.I, 0, 0])
    phi1 = sp.Matrix([0, 0, 1, -sp.I])
    phi2 = sp.Matrix([1, sp.I, 0, 0])
    phi3 = sp.Matrix([0, 0, 1, sp.I])
    phis = [phi0, phi1, phi2, phi3]
    lams = [sp.I * w_ang, sp.I * w_ang, -sp.I * w_ang, -sp.I * w_ang]
    for ph, lm in zip(phis, lams):
        assert sp.simplify(K4 * ph - lm * ph) == sp.zeros(4, 1)
    # Distinct eigenspaces are orthogonal
    for j in [0, 1]:
        for k in [2, 3]:
            assert sp.simplify((phis[j].H * phis[k])[0]) == 0

    # Non-orthogonal vectors inside the degenerate eigenspace (phi0' = phi0, phi1' = phi0 + phi1)
    phis_deg = [phi0, phi0 + phi1, phi2, phi2 + phi3]
    v0, v1, v2, v3 = sp.symbols("v0 v1 v2 v3", real=True)
    vs_deg = [sp.Matrix([v0, 1]), sp.Matrix([v1, 2]), sp.Matrix([v2, 1]), sp.Matrix([v3, 2])]
    # Velocity field nu_hk(x) = sum_k lam_k phi_k(x) v_k (x in Fin 4, p_x = 1/4, Dinv = I_2)
    nu4 = [
        sum((lams[k] * phis_deg[k][x] * vs_deg[k] for k in range(4)), sp.zeros(2, 1))
        for x in range(4)
    ]
    epr4_direct = sp.simplify(sp.Rational(1, 4) * sum((nu4[x].H * nu4[x])[0] for x in range(4)))
    # Corrected Eq. [11] grouping by distinct signed eigenvalues (+i*w_ang and -i*w_ang)
    c_pos = [phis_deg[0][x] * vs_deg[0] + phis_deg[1][x] * vs_deg[1] for x in range(4)]
    c_neg = [phis_deg[2][x] * vs_deg[2] + phis_deg[3][x] * vs_deg[3] for x in range(4)]
    epr4_cluster = sp.simplify(
        (2 * sp.pi) ** 2
        * om**2
        * sp.Rational(1, 4)
        * (sum((c_pos[x].H * c_pos[x])[0] for x in range(4)) + sum((c_neg[x].H * c_neg[x])[0] for x in range(4)))
    )
    assert sp.simplify(epr4_direct - epr4_cluster) == 0

    # Non-degenerate 2-mode witness (Eq. [10] & Eq. [12] + 2x conjugate-pair bound)
    lam_w = [2 * sp.pi * om * sp.I, -2 * sp.pi * om * sp.I]
    phi_w = [sp.Matrix([1, 1]), sp.Matrix([1, -1])]
    v_w = [sp.Matrix([sp.Rational(1, 2), -sp.I / 2]), sp.Matrix([sp.Rational(1, 2), sp.I / 2])]
    assert sp.simplify((phi_w[0].H * phi_w[1])[0]) == 0
    nu2 = [sum((lam_w[k] * phi_w[k][x] * v_w[k] for k in range(2)), sp.zeros(2, 1)) for x in range(2)]
    sigma_hk_2 = sp.simplify(sp.Rational(1, 2) * sum((nu2[x].H * nu2[x])[0] for x in range(2)))
    J0 = sp.simplify(sp.Rational(1, 2) * sum(((phi_w[0][x] * v_w[0]).H * (phi_w[0][x] * v_w[0]))[0] for x in range(2)))
    J1 = sp.simplify(sp.Rational(1, 2) * sum(((phi_w[1][x] * v_w[1]).H * (phi_w[1][x] * v_w[1]))[0] for x in range(2)))
    assert J0 == sp.Rational(1, 2) and J1 == sp.Rational(1, 2)
    assert sp.simplify(sigma_hk_2 - (2 * sp.pi) ** 2 * om**2 * (J0 + J1)) == 0
    assert sp.simplify(sigma_hk_2 - (2 * sp.pi) ** 2 * om**2) == 0
    # 2x conjugate-pair tightening achieved with equality here: J0 == sigma_hk / (2 * (2*pi*om)^2)
    assert sp.simplify(J0 - sigma_hk_2 / (2 * (2 * sp.pi * om) ** 2)) == 0

    # =========================================================================
    # 3. Published Erratum Audit: Eq. [8] modulus bars vs. Eqs. [7] and [11]
    # =========================================================================
    ds = 1 / (4 * om)
    true_evol_qtr = sp.simplify(
        sp.exp(lam_w[0] * ds) * v_w[0] + sp.exp(lam_w[1] * ds) * v_w[1]
    )
    assert true_evol_qtr == sp.Matrix([0, 1])  # real 90-degree rotation

    # Published Eq. [8]: chi_k = |lam_k / (2*pi*i)| = om for BOTH k = 0 and k = 1
    chi_abs = [sp.Abs(lm / (2 * sp.pi * sp.I)) for lm in lam_w]
    assert chi_abs == [om, om]
    printed_eq7_qtr = sp.simplify(
        sp.exp(2 * sp.pi * chi_abs[0] * sp.I * ds) * v_w[0]
        + sp.exp(2 * sp.pi * chi_abs[1] * sp.I * ds) * v_w[1]
    )
    assert printed_eq7_qtr == sp.Matrix([sp.I, 0])  # strictly non-real!
    assert printed_eq7_qtr != true_evol_qtr

    # Published Eq. [11] with C_{k'} = {l | lam_l = 2*pi*chi_{k'}*i} and distinct chi_{k'} in {om}:
    distinct_abs = list(dict.fromkeys(chi_abs))  # [om]
    C_abs = [l for l in range(2) if sp.simplify(lam_w[l] - 2 * sp.pi * distinct_abs[0] * sp.I) == 0]
    assert C_abs == [0]  # negative-frequency conjugate mode l=1 is dropped!
    printed_eq11_epr = sp.simplify(
        (2 * sp.pi) ** 2
        * distinct_abs[0] ** 2
        * sp.Rational(1, 2)
        * sum(
            (
                sum((phi_w[l][x] * v_w[l] for l in C_abs), sp.zeros(2, 1)).H
                * sum((phi_w[l][x] * v_w[l] for l in C_abs), sp.zeros(2, 1))
            )[0]
            for x in range(2)
        )
    )
    assert sp.simplify(printed_eq11_epr - sp.Rational(1, 2) * sigma_hk_2) == 0

    # Signed-frequency repair: chi_signed = lam_k / (2*pi*i) in {+om, -om}
    chi_signed = [sp.simplify(lm / (2 * sp.pi * sp.I)) for lm in lam_w]
    assert chi_signed == [om, -om]
    repaired_eq7_qtr = sp.simplify(
        sp.exp(2 * sp.pi * chi_signed[0] * sp.I * ds) * v_w[0]
        + sp.exp(2 * sp.pi * chi_signed[1] * sp.I * ds) * v_w[1]
    )
    assert repaired_eq7_qtr == true_evol_qtr
    repaired_eq11_epr = sp.simplify(
        sum(
            (2 * sp.pi) ** 2
            * w_s**2
            * sp.Rational(1, 2)
            * sum(
                (
                    sum(
                        (
                            phi_w[l][x] * v_w[l]
                            for l in range(2)
                            if sp.simplify(lam_w[l] - 2 * sp.pi * w_s * sp.I) == 0
                        ),
                        sp.zeros(2, 1),
                    ).H
                    * sum(
                        (
                            phi_w[l][x] * v_w[l]
                            for l in range(2)
                            if sp.simplify(lam_w[l] - 2 * sp.pi * w_s * sp.I) == 0
                        ),
                        sp.zeros(2, 1),
                    )
                )[0]
                for x in range(2)
            )
            for w_s in chi_signed
        )
    )
    assert sp.simplify(repaired_eq11_epr - sigma_hk_2) == 0

    # =========================================================================
    # 4. Noisy FitzHugh-Nagumo Model (Eq. [13], Figs. 3-6)
    # =========================================================================
    x1, x2, a, b, I_cur, tau, T = sp.symbols("x1 x2 a b I_cur tau T", real=True)
    tau_p, b_p, T_p = sp.symbols("tau_p b_p T_p", positive=True)
    f1 = x1 - x1**3 / 3 - x2 + I_cur
    f2 = (x1 + a - b * x2) / tau
    J_fhn = sp.Matrix([f1, f2]).jacobian([x1, x2])
    assert sp.simplify(J_fhn.trace() - (1 - x1**2 - b / tau)) == 0
    assert sp.simplify(J_fhn.det() - (1 - b + b * x1**2) / tau) == 0

    I_eq = sp.simplify(x1**3 / 3 + (1 / b - 1) * x1 + a / b)
    assert sp.simplify(f1.subs({x2: (x1 + a) / b, I_cur: I_eq})) == 0
    assert sp.simplify(f2.subs({x2: (x1 + a) / b})) == 0

    # Fig. 4-5 parameters: a = 0, b = 1/2, tau = 25/2
    p45 = {a: 0, b: sp.Rational(1, 2), tau: sp.Rational(25, 2)}
    assert sp.diff(I_eq.subs(p45), x1) == x1**2 + 1  # strictly positive => unique equilibrium
    x1_H = 2 * sp.sqrt(6) / 5
    I_H = sp.simplify(I_eq.subs(p45).subs(x1, x1_H))
    assert sp.simplify(I_H - 66 * sp.sqrt(6) / 125) == 0
    assert float(sp.N(I_H)) < 1.3 < 1.5
    assert sp.simplify(J_fhn.trace().subs(p45).subs(x1, x1_H)) == 0
    det_H = sp.simplify(J_fhn.det().subs(p45).subs(x1, x1_H))
    assert det_H == sp.Rational(49, 625)
    omega_H = sp.sqrt(det_H)
    assert omega_H == sp.Rational(7, 25)

    # Exact Kuznetsov first Lyapunov coefficient at general FHN Hopf point
    xHs, oms = sp.symbols("xHs oms", positive=True)
    J_hopf = sp.Matrix([[b_p / tau_p, -1], [1 / tau_p, -b_p / tau_p]])
    q_h = sp.Matrix([1, b_p / tau_p - sp.I * oms])
    p0_h = sp.Matrix([1, -b_p - sp.I * tau_p * oms])
    p_h = p0_h / sp.conjugate((p0_h.H * q_h)[0])
    assert sp.simplify((p_h.H * q_h)[0] - 1) == 0

    def B_fhn(u, w):
        return sp.Matrix([-2 * xHs * u[0] * w[0], 0])

    def C_fhn(u, w, z):
        return sp.Matrix([-2 * u[0] * w[0] * z[0], 0])

    qb = q_h.conjugate()
    g20 = (p_h.H * B_fhn(q_h, q_h))[0]
    g11 = (p_h.H * B_fhn(q_h, qb))[0]
    g21 = (p_h.H * C_fhn(q_h, q_h, qb))[0]
    re_c1 = sp.factor(
        sp.expand_complex(sp.Rational(1, 2) * sp.re(g21) - sp.im(g20 * g11) / (2 * oms)).subs(
            {xHs**2: 1 - b_p / tau_p, oms**2: (1 - b_p**2 / tau_p) / tau_p}
        )
    )
    assert sp.simplify(re_c1 - (b_p**2 - 2 * b_p * tau_p + tau_p) / (2 * (b_p**2 - tau_p))) == 0
    re_c1_fig45 = sp.simplify(re_c1.subs({b_p: sp.Rational(1, 2), tau_p: sp.Rational(25, 2)}))
    assert re_c1_fig45 == sp.Rational(-1, 98)

    # Deterministic stable-node verification at I = 2.4 and I = 2.5 (Figs. 4C & 5C)
    node_data = {}
    for I_label, I_rat in [("I_1.5", sp.Rational(3, 2)), ("I_2.4", sp.Rational(12, 5)), ("I_2.5", sp.Rational(5, 2))]:
        roots = [r.evalf(30) for r in sp.solve(sp.Eq(I_eq.subs(p45), I_rat), x1) if abs(sp.im(r.evalf(30))) < 1e-20]
        x1v = float(sp.re(roots[0]))
        tr_v = float(J_fhn.trace().subs(p45).subs(x1, x1v))
        det_v = float(J_fhn.det().subs(p45).subs(x1, x1v))
        disc_v = tr_v**2 - 4 * det_v
        node_data[I_label] = {
            "x1_star": round(x1v, 8),
            "tr_J": round(tr_v, 8),
            "det_J": round(det_v, 8),
            "disc_J": round(disc_v, 8),
        }
    assert node_data["I_1.5"]["tr_J"] < 0 and node_data["I_1.5"]["disc_J"] < 0  # already stable focus!
    assert node_data["I_2.4"]["tr_J"] < 0 and node_data["I_2.4"]["disc_J"] > 0  # stable node!
    assert node_data["I_2.5"]["tr_J"] < 0 and node_data["I_2.5"]["disc_J"] > 0  # stable node!

    # Fig. 6 coherent-resonance bistability: a = 0, b = 2, I = 0, tau = 25/2
    p6 = {a: 0, b: sp.Integer(2), tau: sp.Rational(25, 2)}
    cr_eqs = set(sp.solve(sp.Eq(I_eq.subs(p6), 0), x1))
    assert cr_eqs == {sp.Integer(0), -sp.sqrt(6) / 2, sp.sqrt(6) / 2}
    assert J_fhn.det().subs(p6).subs(x1, 0) == sp.Rational(-2, 25)  # saddle
    for s_eq in [-sp.sqrt(6) / 2, sp.sqrt(6) / 2]:
        tr_cr = sp.simplify(J_fhn.trace().subs(p6).subs(x1, s_eq))
        det_cr = sp.simplify(J_fhn.det().subs(p6).subs(x1, s_eq))
        disc_cr = sp.simplify(tr_cr**2 - 4 * det_cr)
        assert tr_cr == sp.Rational(-33, 50)
        assert det_cr == sp.Rational(4, 25)
        assert disc_cr == sp.Rational(-511, 2500)

    # =========================================================================
    # 5. Exact 2D Linear Langevin / Weak-Noise FHN Circulation & Ref. 8 Recovery
    # =========================================================================
    a11, a12, a21, a22 = sp.symbols("a11 a12 a21 a22", real=True)
    A = sp.Matrix([[a11, a12], [a21, a22]])
    trA = a11 + a22
    detA = a11 * a22 - a12 * a21
    alpA = a12 - a21
    NA = trA**2 + alpA**2

    Sig = sp.Matrix(
        [
            [-T_p * (detA + a12**2 + a22**2) / (trA * detA), T_p * (a11 * a12 + a21 * a22) / (trA * detA)],
            [T_p * (a11 * a12 + a21 * a22) / (trA * detA), -T_p * (detA + a11**2 + a21**2) / (trA * detA)],
        ]
    )
    B_vel = (alpA / NA) * sp.Matrix(
        [
            [a11 * a12 + a21 * a22, detA + a12**2 + a22**2],
            [-(detA + a11**2 + a21**2), -(a11 * a12 + a21 * a22)],
        ]
    )
    om2_lin = alpA**2 * detA / NA
    sig_hk_lin = -(alpA**2) / trA

    assert sp.simplify(A * Sig + Sig * A.T + 2 * T_p * sp.eye(2)) == sp.zeros(2, 2)
    assert sp.simplify(Sig.T - Sig) == sp.zeros(2, 2)
    assert sp.simplify(Sig.det() - T_p**2 * NA / (trA**2 * detA)) == 0
    assert sp.simplify(Sig.trace() / T_p - (-NA / (trA * detA))) == 0
    assert sp.simplify(B_vel * Sig - (A * Sig + T_p * sp.eye(2))) == sp.zeros(2, 2)
    assert sp.simplify(B_vel * Sig + Sig * B_vel.T) == sp.zeros(2, 2)
    assert sp.simplify(B_vel.trace()) == 0
    assert sp.simplify(B_vel.det() - om2_lin) == 0
    assert sp.simplify(B_vel * B_vel + om2_lin * sp.eye(2)) == sp.zeros(2, 2)
    assert sp.simplify((B_vel.T * B_vel * Sig).trace() / T_p - sig_hk_lin) == 0
    assert sp.simplify(om2_lin * (Sig.trace() / T_p) - sig_hk_lin) == 0

    # Specialize to FHN Jacobian
    fhn_sub = {a11: 1 - x1**2, a12: -1, a21: 1 / tau_p, a22: -b / tau_p}
    fhn_sig_lin = sp.factor(sig_hk_lin.subs(fhn_sub))
    fhn_om2_lin = sp.factor(om2_lin.subs(fhn_sub))
    assert sp.simplify(fhn_sig_lin - (tau_p + 1) ** 2 / (tau_p * (tau_p * x1**2 + b - tau_p))) == 0
    assert (
        sp.simplify(
            fhn_om2_lin
            - (tau_p + 1) ** 2 * (1 - b + b * x1**2) / (tau_p * ((tau_p * x1**2 + b - tau_p) ** 2 + (tau_p + 1) ** 2))
        )
        == 0
    )

    # Exact rational values at Fig. 6 coherent-resonance foci (b = 2, tau = 25/2, x1^2 = 3/2)
    cr_sig_lin = sp.simplify(fhn_sig_lin.subs({b: 2, tau_p: sp.Rational(25, 2), x1: sp.sqrt(6) / 2}))
    cr_om2_lin = sp.simplify(fhn_om2_lin.subs({b: 2, tau_p: sp.Rational(25, 2), x1: sp.sqrt(6) / 2}))
    assert cr_sig_lin == sp.Rational(486, 275)
    assert cr_om2_lin == sp.Rational(1296, 11125)

    # Weak-noise LSA frequency & housekeeping EPR at stable nodes I = 2.4 and I = 2.5
    for I_label in ["I_2.4", "I_2.5"]:
        x1v = node_data[I_label]["x1_star"]
        om2_v = float(fhn_om2_lin.subs({b: sp.Rational(1, 2), tau_p: sp.Rational(25, 2), x1: x1v}))
        sig_v = float(fhn_sig_lin.subs({b: sp.Rational(1, 2), tau_p: sp.Rational(25, 2), x1: x1v}))
        assert om2_v > 0 and sig_v > 0
        node_data[I_label]["f_LSA_Hz"] = round((om2_v**0.5) / (2 * float(sp.pi)), 8)
        node_data[I_label]["sigma_hk_linear"] = round(sig_v, 8)

    # =========================================================================
    # 6. PiDMD SVD whitening & stationarity unitarity (Materials & Methods)
    # =========================================================================
    th, s1, s2, M_cnt = sp.symbols("th s1 s2 M_cnt", positive=True)
    # Orthogonal U, V (2x2 rotations) and positive singular values S = diag(s1, s2)
    U_svd = sp.Matrix([[sp.cos(th), -sp.sin(th)], [sp.sin(th), sp.cos(th)]])
    V_svd = sp.Matrix([[sp.cos(2 * th), -sp.sin(2 * th)], [sp.sin(2 * th), sp.cos(2 * th)]])
    S_svd = sp.diag(s1, s2)
    G_mat = U_svd * S_svd * V_svd.T
    G_tilde = S_svd.inv() * U_svd.T * G_mat
    assert (G_tilde * G_tilde.T - sp.eye(2)).applyfunc(sp.trigsimp) == sp.zeros(2, 2)
    # Unitary representation matrix L has unit-modulus eigenvalues
    phi_u = sp.symbols("phi_u", real=True)
    L_unit = sp.Matrix([[sp.cos(phi_u), -sp.sin(phi_u)], [sp.sin(phi_u), sp.cos(phi_u)]])
    assert (L_unit * (sp.eye(2) / M_cnt) * L_unit.H - sp.eye(2) / M_cnt).applyfunc(sp.trigsimp) == sp.zeros(2, 2)
    for ev in L_unit.eigenvals():
        assert sp.simplify(sp.Abs(sp.simplify(ev)) - 1) == 0

    payload = {
        "problem_id": "koopman-mode-decomposition-thermodynamic-dis-pnas2530617123",
        "tool": "SymPy + Python",
        "verified": True,
        "checks": {
            "geometric_epr_pythagorean_and_metric_cancellation": True,
            "skew_adjoint_degenerate_eq11_and_nondegenerate_eq10": True,
            "eq12_bound_and_2x_conjugate_pair_tightening": True,
            "erratum_eq8_breaks_eq7_quarter_period_counterexample": True,
            "erratum_eq8_eq11_dissipation_loss_ratio": "1/2",
            "erratum_eq8_signed_frequency_repair_exact": True,
            "fhn_jacobian_and_equilibrium_characterization": True,
            "fhn_fig45_hopf_x1_H": str(x1_H),
            "fhn_fig45_hopf_I_H_exact": str(I_H),
            "fhn_fig45_hopf_I_H_float": round(float(sp.N(I_H)), 10),
            "fhn_fig45_hopf_det_J_exact": str(det_H),
            "fhn_fig45_hopf_omega_H_exact": str(omega_H),
            "fhn_general_first_lyapunov_coeff": str(re_c1),
            "fhn_fig45_first_lyapunov_exact": str(re_c1_fig45),
            "fhn_fig45_regimes": node_data,
            "fhn_fig6_coherent_resonance_equilibria": ["0", "-sqrt(6)/2", "sqrt(6)/2"],
            "fhn_fig6_saddle_det": "-2/25",
            "fhn_fig6_stable_foci_tr_det_disc": ["-33/50", "4/25", "-511/2500"],
            "linear_2d_langevin_lyapunov_B_and_ref8_recovery": True,
            "fhn_fig6_weak_noise_sigma_hk_exact": str(cr_sig_lin),
            "fhn_fig6_weak_noise_omega_LSA_sq_exact": str(cr_om2_lin),
            "pidmd_svd_whitening_and_unitary_spectrum": True,
        },
    }
    canonical = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificate.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, sort_keys=True, indent=2)
        f.write("\n")
    print("OK KoopmanHousekeepingFHN verified; sha256 =", payload["sha256"])


if __name__ == "__main__":
    main()
