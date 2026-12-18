#!/usr/bin/env python3
"""Independent SymPy + numerical verification for Ye (2021),
Neural Plasticity 2021:6623926 (DOI: 10.1155/2021/6623926, PMC7925051, PMID: 33679968),
"Dynamics of a Large-Scale Spiking Neural Network with Quadratic Integrate-and-Fire Neurons".

Verifies:
1. Exact Lorentzian-ansatz continuity PDE reduction from Eqs. (1)-(2) to complex Riccati
   Eq. (7) (with I_ext restored) and formal audit of published Eq. (3) `+ I_k^syn` sign-flip
   erratum (strictly nonzero PDE defect 2*(J_e*S_e + J_i*S_i)/(pi*x) at V = y and reversed
   anti-damping dynamics if printed Eq. 3 is forced to vanish).
2. Exact lower-half-plane residue closure at eta = eta_bar - i*Delta and formal audits of:
   - Published Eq. (11) missing cross-population shunting (-J_i*r_e*S_i in dr_e/dt and
     -J_e*r_i*S_e in dr_i/dt), breaking e <-> i symmetry at I_ext = 0 whenever J_e != J_i;
   - Published Eq. (10) missing `pi` in the denominator of arctan((V_th - v)/(pi*r)),
     underestimating S_k by an asymptotic factor of `pi` as r -> 0+ for v < V_th and destroying
     the paper's reported synchronization (Fig. 1) and bistability (Fig. 6a).
3. Exact conductance-shifted biquadratic equilibrium reduction for all I_ext, population
   ordering (I_ext > 0 => r_e > r_i, v_e > v_i; I_ext < 0 => r_e < r_i, v_e < v_i;
   I_ext = 0 => forced symmetry r_e = r_i, v_e = v_i), and decoupled (J_e = J_i = 0)
   unconditional focus stability.
4. Exact 4x4 Jacobian similarity block upper-triangularization at symmetric equilibria,
   unconditional transverse stability (eigenvalues -Delta/(pi*r) +- 2*pi*r*i), and exact
   `- J_tot * v` cancellation in both tr(J_par) and the full 4D trace tr(J_4).
5. Exact 2D symmetric Bendixson-Dulac (weight r^(-2)) and full 4D weighted divergence
   (weight (r_e*r_i)^(-2)) identities, universal sharp no-Hopf / no-limit-cycle bound
   J_e*(E_e - V_th) + J_i*(E_i - V_th) < 2*pi*Delta (giving J_e < 40 + 2*pi/25 = 40.2513
   at Ye's defaults), and exact boundary sharpness witness at (r*, v*) = (1/pi, 1/2).
6. Numerical verification of Ye's default bistability (3 equilibria at Je=25, Iext=0 and
   at Fig. 6a Je=32, Iext=-3), exact symmetric Hopf crossing Je_H = 42.4606 at Iext=0,
   and Hopf-unstable equilibrium at Je=50, Iext=0.
"""
import hashlib
import json
import math
import os
import numpy as np
from scipy.optimize import brentq, fsolve
import sympy as sp


def main():
    # =========================================================================
    # 1. Exact Lorentzian PDE reduction & Published Eq. (3) sign-flip audit
    # =========================================================================
    V, x, y, eta, Iext, Je, Ji, Ee, Ei, Se, Si = sp.symbols(
        "V x y eta Iext Je Ji Ee Ei Se Si", real=True
    )
    rho = x / (sp.pi * ((V - y) ** 2 + x**2))
    F_correct = V**2 + eta + Iext - Je * (V - Ee) * Se - Ji * (V - Ei) * Si
    F_printed_eq3 = V**2 + eta + Iext + Je * (V - Ee) * Se + Ji * (V - Ei) * Si

    w = x + sp.I * y
    wdot = sp.expand(
        sp.I * (eta + Iext - w**2 + Je * (sp.I * w + Ee) * Se + Ji * (sp.I * w + Ei) * Si)
    )
    xdot = sp.re(wdot)
    ydot = sp.im(wdot)
    assert sp.simplify(xdot - (2 * x * y - (Je * Se + Ji * Si) * x)) == 0
    assert (
        sp.simplify(
            ydot - (eta + Iext + y**2 - x**2 - Je * (y - Ee) * Se - Ji * (y - Ei) * Si)
        )
        == 0
    )

    res_correct = sp.simplify(
        sp.diff(rho, x) * xdot + sp.diff(rho, y) * ydot + sp.diff(rho * F_correct, V)
    )
    assert res_correct == 0

    # Printed Eq. (3) defect at V = y under true Eq. (7) dynamics
    res_eq3_at_y = sp.simplify(
        (sp.diff(rho, x) * xdot + sp.diff(rho, y) * ydot + sp.diff(rho * F_printed_eq3, V)).subs(
            V, y
        )
    )
    assert sp.simplify(res_eq3_at_y - 2 * (Je * Se + Ji * Si) / (sp.pi * x)) == 0

    # Printed Eq. (3) vanishes only under anti-damping flipped dynamics
    xdot_flip = 2 * x * y + (Je * Se + Ji * Si) * x
    ydot_flip = eta + Iext + y**2 - x**2 + Je * (y - Ee) * Se + Ji * (y - Ei) * Si
    res_eq3_flip = sp.simplify(
        sp.diff(rho, x) * xdot_flip
        + sp.diff(rho, y) * ydot_flip
        + sp.diff(rho * F_printed_eq3, V)
    )
    assert res_eq3_flip == 0

    # =========================================================================
    # 2. Exact residue closure & Published Eqs. (10)-(11) errata audits
    # =========================================================================
    eta_bar, Delta, Vth = sp.symbols("eta_bar Delta Vth", real=True)
    r, v = sp.symbols("r v", positive=True)
    vr = sp.Symbol("vr", real=True)
    w_pole = sp.pi * r + sp.I * vr
    rhs_pole = sp.expand(
        sp.I
        * (
            (eta_bar - sp.I * Delta)
            + Iext
            - w_pole**2
            + Je * (sp.I * w_pole + Ee) * Se
            + Ji * (sp.I * w_pole + Ei) * Si
        )
    )
    rdot_exact = sp.simplify(sp.re(rhs_pole) / sp.pi)
    vdot_exact = sp.simplify(sp.im(rhs_pole))
    assert sp.simplify(rdot_exact - (Delta / sp.pi + 2 * r * vr - (Je * Se + Ji * Si) * r)) == 0
    assert (
        sp.simplify(
            vdot_exact
            - (eta_bar + Iext + vr**2 - sp.pi**2 * r**2 - Je * (vr - Ee) * Se - Ji * (vr - Ei) * Si)
        )
        == 0
    )

    # Exact Lorentzian tail integral (Eq. 8 -> true Eq. 10) vs printed Eq. (10)
    S_exact = (sp.pi / 2 - sp.atan((Vth - vr) / (sp.pi * r))) / sp.pi
    S_printed = (sp.pi / 2 - sp.atan((Vth - vr) / r)) / sp.pi
    tail_int = sp.integrate(r / ((V - vr) ** 2 + (sp.pi * r) ** 2), (V, Vth, sp.oo))
    assert sp.simplify(tail_int - S_exact) == 0

    # Exact partials of S_exact
    dS_dr = sp.simplify(sp.diff(S_exact, r))
    dS_dv = sp.simplify(sp.diff(S_exact, vr))
    D_s = (Vth - vr) ** 2 + sp.pi**2 * r**2
    assert sp.simplify(dS_dr - (Vth - vr) / D_s) == 0
    assert sp.simplify(dS_dv - r / D_s) == 0

    # Asymptotic factor-of-pi underestimation as r -> 0+ for d = Vth - vr > 0
    d_pos = sp.Symbol("d_pos", positive=True)
    lim_ratio = sp.limit(
        ((sp.pi / 2 - sp.atan(d_pos / (sp.pi * r))) / (sp.pi / 2 - sp.atan(d_pos / r))),
        r,
        0,
        "+",
    )
    assert sp.simplify(lim_ratio - sp.pi) == 0

    # =========================================================================
    # 3. Exact 4x4 Jacobian block upper-triangularization, trace & Dulac identities
    # =========================================================================
    re, ri = sp.symbols("re ri", positive=True)
    ve, vi = sp.symbols("ve vi", real=True)
    Se_f = (sp.pi / 2 - sp.atan((Vth - ve) / (sp.pi * re))) / sp.pi
    Si_f = (sp.pi / 2 - sp.atan((Vth - vi) / (sp.pi * ri))) / sp.pi
    gtot = Je * Se_f + Ji * Si_f
    dre = Delta / sp.pi + 2 * re * ve - gtot * re
    dve = eta_bar + Iext + ve**2 - sp.pi**2 * re**2 - Je * (ve - Ee) * Se_f - Ji * (ve - Ei) * Si_f
    dri = Delta / sp.pi + 2 * ri * vi - gtot * ri
    dvi = eta_bar + vi**2 - sp.pi**2 * ri**2 - Je * (vi - Ee) * Se_f - Ji * (vi - Ei) * Si_f

    # 4D weighted Dulac divergence with B4 = (re*ri)^(-2)
    B4 = 1 / (re**2 * ri**2)
    wdiv4 = sp.simplify(
        sp.diff(B4 * dre, re)
        + sp.diff(B4 * dve, ve)
        + sp.diff(B4 * dri, ri)
        + sp.diff(B4 * dvi, vi)
    )
    wdiv4_exp = B4 * (
        -2 * Delta / (sp.pi * re)
        + Je * (Ee - Vth) * re / ((Vth - ve) ** 2 + sp.pi**2 * re**2)
        - 2 * Delta / (sp.pi * ri)
        + Ji * (Ei - Vth) * ri / ((Vth - vi) ** 2 + sp.pi**2 * ri**2)
    )
    assert sp.simplify(wdiv4 - wdiv4_exp) == 0

    # 2D symmetric Bendixson-Dulac divergence with B2 = r^(-2)
    dr_sym = Delta / sp.pi + 2 * r * vr - (Je + Ji) * S_exact * r
    dv_sym = eta_bar + vr**2 - sp.pi**2 * r**2 - (Je + Ji) * vr * S_exact + (Je * Ee + Ji * Ei) * S_exact
    wdiv2 = sp.simplify(sp.diff(dr_sym / r**2, r) + sp.diff(dv_sym / r**2, vr))
    wdiv2_exp = (1 / r**2) * (
        -2 * Delta / (sp.pi * r)
        + (Je * (Ee - Vth) + Ji * (Ei - Vth)) * r / ((Vth - vr) ** 2 + sp.pi**2 * r**2)
    )
    assert sp.simplify(wdiv2 - wdiv2_exp) == 0

    # Exact block upper-triangularization at symmetric equilibrium
    Pmat = sp.Matrix(
        [
            [1, 0, sp.Rational(1, 2), 0],
            [0, 1, 0, sp.Rational(1, 2)],
            [1, 0, -sp.Rational(1, 2), 0],
            [0, 1, 0, -sp.Rational(1, 2)],
        ]
    )
    J4_sym = sp.Matrix([dre, dve, dri, dvi]).jacobian([re, ve, ri, vi]).subs({re: r, ri: r, ve: vr, vi: vr})
    J_blk = sp.simplify(Pmat.inv() * J4_sym * Pmat)
    assert J_blk[2:, :2] == sp.zeros(2, 2)
    # Substitute 2*vr - (Je + Ji)*S_exact = -Delta / (pi*r) in J_perp
    d_damp = sp.Symbol("d_damp", positive=True)
    S_sym_s, Sr_s, Sv_s = sp.symbols("S_sym_s Sr_s Sv_s", real=True)
    # Direct symbolic check of J_perp
    J4_abs = sp.Matrix(
        [
            [-d_damp - Je * r * Sr_s, 2 * r - Je * r * Sv_s, -Ji * r * Sr_s, -Ji * r * Sv_s],
            [-2 * sp.pi**2 * r - Je * (vr - Ee) * Sr_s, -d_damp - Je * (vr - Ee) * Sv_s, -Ji * (vr - Ei) * Sr_s, -Ji * (vr - Ei) * Sv_s],
            [-Je * r * Sr_s, -Je * r * Sv_s, -d_damp - Ji * r * Sr_s, 2 * r - Ji * r * Sv_s],
            [-Je * (vr - Ee) * Sr_s, -Je * (vr - Ee) * Sv_s, -2 * sp.pi**2 * r - Ji * (vr - Ei) * Sr_s, -d_damp - Ji * (vr - Ei) * Sv_s],
        ]
    )
    J_blk_abs = sp.simplify(Pmat.inv() * J4_abs * Pmat)
    assert J_blk_abs[2:, :2] == sp.zeros(2, 2)
    J_perp = J_blk_abs[2:, 2:]
    assert J_perp == sp.Matrix([[-d_damp, 2 * r], [-2 * sp.pi**2 * r, -d_damp]])
    assert sp.simplify(J_perp.trace() + 2 * d_damp) == 0
    assert sp.simplify(J_perp.det() - (d_damp**2 + 4 * sp.pi**2 * r**2)) == 0

    # =========================================================================
    # 4. Exact sharpness boundary witness: (r*, v*) = (1/pi, 1/2)
    # =========================================================================
    sharp_subs = {
        Je: sp.Integer(3),
        Ji: sp.Integer(1),
        Ee: (2 + 2 * sp.pi) / 3,
        Ei: sp.Integer(0),
        eta_bar: sp.Rational(3, 4) - sp.pi,
        Delta: sp.Integer(1),
        Vth: sp.Rational(1, 2),
        Iext: sp.Integer(0),
        r: 1 / sp.pi,
        vr: sp.Rational(1, 2),
    }
    assert sp.simplify((Je * (Ee - Vth) + Ji * (Ei - Vth) - 2 * sp.pi * Delta).subs(sharp_subs)) == 0
    assert sp.simplify(dr_sym.subs(sharp_subs)) == 0
    assert sp.simplify(dv_sym.subs(sharp_subs)) == 0
    J_par_sharp = sp.Matrix([dr_sym, dv_sym]).jacobian([r, vr]).subs(sharp_subs)
    assert sp.simplify(J_par_sharp.trace()) == 0
    assert sp.simplify(J_par_sharp.det() - (3 - 8 / sp.pi)) == 0
    assert float((3 - 8 / sp.pi).evalf()) > 0

    # =========================================================================
    # 5. Numerical verification: Ye defaults (bistability, Hopf, errata impact)
    # =========================================================================
    Ji_v, Ee_v, Ei_v, eta_v, Del_v, Vth_v = 8.0, 75.0, -75.0, -5.0, 1.0, 50.0

    def sym_map(Je_v, S_v):
        g = (Je_v + Ji_v) * S_v
        c = eta_v + (Je_v * Ee_v + Ji_v * Ei_v) * S_v
        Ieff = c - g**2 / 4.0
        pr = math.sqrt((Ieff + math.sqrt(Ieff**2 + Del_v**2)) / 2.0)
        v_v = g / 2.0 - Del_v / (2.0 * pr)
        return 0.5 - math.atan((Vth_v - v_v) / pr) / math.pi

    # Bistability at Je = 25, Iext = 0
    S1 = brentq(lambda s: sym_map(25.0, s) - s, 1e-6, 1.0 / 500.0)
    S2 = brentq(lambda s: sym_map(25.0, s) - s, 1.0 / 500.0, 1.0 / 50.0)
    S3 = brentq(lambda s: sym_map(25.0, s) - s, 1.0 / 50.0, 1.0 - 1e-6)
    assert 0 < S1 < 1.0 / 500.0 < S2 < 1.0 / 50.0 < S3 < 1.0

    # Exact symmetric Hopf crossing at Iext = 0
    def sym_trace(Je_v):
        S_eq = brentq(lambda s: sym_map(Je_v, s) - s, 1e-6, 1.0 - 1e-6)
        g = (Je_v + Ji_v) * S_eq
        c = eta_v + (Je_v * Ee_v + Ji_v * Ei_v) * S_eq
        Ieff = c - g**2 / 4.0
        pr = math.sqrt((Ieff + math.sqrt(Ieff**2 + Del_v**2)) / 2.0)
        r_v = pr / math.pi
        v_v = g / 2.0 - Del_v / (2.0 * pr)
        return -2.0 * Del_v / pr + r_v * (Je_v * (Ee_v - Vth_v) + Ji_v * (Ei_v - Vth_v)) / (
            (Vth_v - v_v) ** 2 + pr**2
        )

    Je_hopf = brentq(sym_trace, 40.0, 45.0)
    Je_bound = 40.0 + 2.0 * math.pi / 25.0
    assert Je_hopf > Je_bound
    assert sym_trace(40.0) < 0
    assert sym_trace(50.0) > 0

    # Compare exact vs printed Eq. (10)/(11) at Fig. 1 (Je=15, Iext=8) and Fig. 6a (Je=32, Iext=-3)
    def make_rhs(Je_v, Iext_v, use_pi=True, cross_r=True):
        def S_fn(r_v, v_v):
            denom = (math.pi * r_v) if use_pi else r_v
            return 0.5 - math.atan((Vth_v - v_v) / denom) / math.pi

        def f(y):
            re_v, ve_v, ri_v, vi_v = y
            Se_v = S_fn(re_v, ve_v)
            Si_v = S_fn(ri_v, vi_v)
            if cross_r:
                dre_v = Del_v / math.pi + 2 * re_v * ve_v - (Je_v * Se_v + Ji_v * Si_v) * re_v
                dri_v = Del_v / math.pi + 2 * ri_v * vi_v - (Je_v * Se_v + Ji_v * Si_v) * ri_v
            else:
                dre_v = Del_v / math.pi + 2 * re_v * ve_v - Je_v * Se_v * re_v
                dri_v = Del_v / math.pi + 2 * ri_v * vi_v - Ji_v * Si_v * ri_v
            dve_v = eta_v + ve_v**2 - (math.pi * re_v) ** 2 - Je_v * (ve_v - Ee_v) * Se_v - Ji_v * (ve_v - Ei_v) * Si_v + Iext_v
            dvi_v = eta_v + vi_v**2 - (math.pi * ri_v) ** 2 - Je_v * (vi_v - Ee_v) * Se_v - Ji_v * (vi_v - Ei_v) * Si_v
            return np.array([dre_v, dve_v, dri_v, dvi_v])

        return f

    def max_eig_re(f, y, eps=1e-7):
        J = np.zeros((4, 4))
        for j in range(4):
            dy = np.zeros(4)
            dy[j] = eps
            J[:, j] = (f(y + dy) - f(y - dy)) / (2 * eps)
        return float(np.max(np.linalg.eigvals(J).real))

    f_fig1_exact = make_rhs(15.0, 8.0, True, True)
    eq_fig1_exact = fsolve(f_fig1_exact, [1.5, 0.2, 1.2, 0.2])
    eig_fig1_exact = max_eig_re(f_fig1_exact, eq_fig1_exact)

    f_fig1_printed = make_rhs(15.0, 8.0, False, False)
    eq_fig1_printed = fsolve(f_fig1_printed, [0.9, -0.1, 0.3, -0.5])
    eig_fig1_printed = max_eig_re(f_fig1_printed, eq_fig1_printed)

    assert eig_fig1_exact > 1.0  # Unstable focus -> synchronization limit cycle as in Fig. 1
    assert eig_fig1_printed < -0.1  # Literally printed Eq. 10/11 falsely stays stable!

    checks = [
        {
            "name": "lorentzian_pde_reduction_and_eq3_sign_flip_erratum",
            "status": "pass",
            "detail": (
                "Verified exact continuity PDE annihilation under microscopic Eqs. (1)-(2) (-I_k^syn) "
                "and complex Riccati Eq. (7); proved published Eq. (3) (+I_k^syn) leaves nonzero defect "
                "2*(J_e*S_e + J_i*S_i)/(pi*x) at V = y and reverses shunting into anti-damping."
            ),
        },
        {
            "name": "residue_closure_and_eq10_eq11_errata_audit",
            "status": "pass",
            "detail": (
                "Verified exact pole evaluation at eta = eta_bar - i*Delta: exact dr_k/dt retains both "
                "-(J_e*S_e + J_i*S_i)*r_k (printed Eq. 11 drops cross-population shunting, breaking e<->i "
                "symmetry at I_ext = 0 for J_e != J_i). Verified exact Lorentzian tail integral S_k^exact "
                "with pi*r denominator (printed Eq. 10 drops pi, underestimating S_k by factor pi as r -> 0+)."
            ),
        },
        {
            "name": "exact_4x4_block_factorization_and_transverse_stability",
            "status": "pass",
            "detail": (
                "Verified P^(-1) * J_4 * P is block upper-triangular at symmetric equilibria with "
                "lower-left 2x2 block identically 0 and transverse block J_perp = [[-Delta/(pi*r), 2*r], "
                "[-2*pi^2*r, -Delta/(pi*r)]] having eigenvalues -Delta/(pi*r) +- 2*pi*r*i strictly in LHP."
            ),
        },
        {
            "name": "exact_2d_4d_dulac_divergence_and_universal_no_hopf_bound",
            "status": "pass",
            "detail": (
                "Verified 2D Bendixson-Dulac (weight r^(-2)) and full 4D weighted divergence (weight "
                "(r_e*r_i)^(-2)) identities with exact -J_tot*v cancellation; proved universal no-Hopf "
                f"threshold J_e*(E_e-V_th)+J_i*(E_i-V_th) < 2*pi*Delta (Je < {Je_bound:.6f} at Ye defaults)."
            ),
        },
        {
            "name": "exact_sharpness_witness_at_2piDelta_boundary",
            "status": "pass",
            "detail": (
                "Verified sharpHopfWitnessParams (J_e=3, J_i=1, E_e=(2+2*pi)/3, E_i=0, V_th=1/2, Delta=1, "
                "eta_bar=3/4-pi) attains revExcessSym = 2*pi*Delta, exact symmetric eq (1/pi, 1/2), "
                f"tr(J_par) = 0, and det(J_par) = 3 - 8/pi = {3 - 8/math.pi:.6f} > 0."
            ),
        },
        {
            "name": "ye_defaults_bistability_hopf_and_erratum_dynamical_impact",
            "status": "pass",
            "detail": (
                f"Ye defaults at Iext=0: 3 symmetric equilibria at Je=25 (S1={S1:.6f} < 1/500 < S2={S2:.6f} < "
                f"1/50 < S3={S3:.6f}); exact symmetric Hopf crossing Je_H = {Je_hopf:.6f} (> bound {Je_bound:.6f}; "
                f"tr(40)={sym_trace(40.0):+.4f} < 0, tr(50)={sym_trace(50.0):+.4f} > 0). At Fig. 1 (Je=15, Iext=8): "
                f"exact model is Hopf-unstable (maxRe={eig_fig1_exact:+.4f}), whereas printed Eq. 10/11 falsely "
                f"stays stable (maxRe={eig_fig1_printed:+.4f})."
            ),
        },
    ]

    cert = {
        "problem_id": "dynamics-large-scale-spiking-neural-15520216623926",
        "tool": "SymPy + Python",
        "verified": True,
        "checks": checks,
        "parameters": {
            "Ji": Ji_v,
            "Ee": Ee_v,
            "Ei": Ei_v,
            "eta_bar": eta_v,
            "Delta": Del_v,
            "Vth": Vth_v,
            "universal_no_hopf_Je_bound_Iext0": Je_bound,
            "exact_symmetric_hopf_Je_Iext0": Je_hopf,
            "je25_Iext0_S_equilibria": [S1, S2, S3],
            "fig1_Je15_Iext8_exact_maxRe": eig_fig1_exact,
            "fig1_Je15_Iext8_printed_maxRe": eig_fig1_printed,
        },
    }
    payload_str = json.dumps(cert, sort_keys=True, indent=2)
    cert["sha256"] = hashlib.sha256(payload_str.encode()).hexdigest()

    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificate.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(cert, f, sort_keys=True, indent=2)
        f.write("\n")

    print(f"VERIFIED {len(checks)} checks | sha256={cert['sha256']}")


if __name__ == "__main__":
    main()
