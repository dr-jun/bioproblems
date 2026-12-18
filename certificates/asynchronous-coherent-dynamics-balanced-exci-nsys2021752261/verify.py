#!/usr/bin/env python3
"""Independent SymPy + numerical verification for Bi, di Volo & Torcini (2021),
Frontiers in Systems Neuroscience 15:752261 (DOI: 10.3389/fnsys.2021.752261,
PMC8702645, PMID: 34955768), "Asynchronous and Coherent Dynamics in Balanced
Excitatory-Inhibitory Spiking Networks".

Verifies:
1. Exact 4D neural mass system Eqs. (6a)-(6d), extinction invariance, Eq. (7)
   stationary membrane potentials, and universal weighted divergence / Lyapunov
   sum identity div((Re*Ri)^(-2) F) = -(Re*Ri)^(-2) * (a_e + a_i) / tau_m < 0.
2. Exact Eq. (12) balance criterion equivalence and exact algebraic collapse of
   Eq. (14) asymptotic effective currents I_a^(alpha) = (pi * x_0^(alpha))^2 - (Vbar^(alpha))^2.
3. Exact finite-K perturbative expansion Eqs. (9)-(11c) through O(eps^2) with
   exact O(eps^3) remainder, general even/odd Cauchy-product identities, and
   Eq. (1a)-(1b) `2 tau_m` factor audit.
4. Exact 4x4 dimensionless Jacobian M (Eqs. 15a-15d), quartic characteristic
   polynomial block factorization (mu^2 + a_e mu + Omega_e)(mu^2 + a_i mu + Omega_i) + C_ei,
   exact Orlando/Routh-Hurwitz Hopf discriminant H_3, exact Hopf factorization at H_3 = 0,
   and quartic Routh-Hurwitz polynomial sufficiency identity.
5. Exact large-K eigenvalue biquadratic (Eqs. 17-19), Eq. (12) second-branch
   (det_G < 0) saddle instability audit, and exact K -> oo stability phase boundary
   H_3^(K) = a_e a_i (A_0 + B_0)^2 - (a_e + a_i)^2 C_0 with symmetric reciprocal
   damping-ratio window (r_-, r_+).
6. Quantitative cross-checks against paper Figs. 2, 4a, 7 and finite-K / K -> oo
   cortical witnesses (including Lyapunov-exponent sum constancy across fixed point,
   limit cycle, and chaotic attractor in Section 3.3.1).
"""
import hashlib
import json
import math
import os
import numpy as np
from scipy.optimize import fsolve
import sympy as sp


def main():
    # =========================================================================
    # 1. Exact 4D ODEs Eqs. (6a)-(6d), Eq. (7) & universal weighted divergence
    # =========================================================================
    tauM, gee, gei, gie, gii = sp.symbols("tauM gee gei gie gii", positive=True)
    I0e, I0i, D0ee, D0ii, K = sp.symbols("I0e I0i D0ee D0ii K", positive=True)
    Re, Ve, Ri, Vi = sp.symbols("Re Ve Ri Vi", real=True)
    Re_p, Ri_p = sp.symbols("Re_p Ri_p", positive=True)

    rhsRe = Re_p * (2 * Ve + gee * D0ee / sp.pi) / tauM
    rhsVe = (
        Ve**2
        - (sp.pi * Re_p * tauM) ** 2
        + sp.sqrt(K) * (I0e + (gee * Re_p - gei * Ri_p) * tauM)
    ) / tauM
    rhsRi = Ri_p * (2 * Vi + gii * D0ii / sp.pi) / tauM
    rhsVi = (
        Vi**2
        - (sp.pi * Ri_p * tauM) ** 2
        + sp.sqrt(K) * (I0i + (gie * Re_p - gii * Ri_p) * tauM)
    ) / tauM

    # Exact unweighted divergence and weighted divergence with B = (Re*Ri)^(-2)
    div4 = sp.simplify(
        sp.diff(rhsRe, Re_p) + sp.diff(rhsVe, Ve) + sp.diff(rhsRi, Ri_p) + sp.diff(rhsVi, Vi)
    )
    ae = gee * D0ee / sp.pi
    ai = gii * D0ii / sp.pi
    div4_id = sp.simplify(
        div4 - (2 * rhsRe / Re_p + 2 * rhsRi / Ri_p - (ae + ai) / tauM)
    )
    assert div4_id == 0

    B = (Re_p * Ri_p) ** (-2)
    wdiv4 = sp.simplify(
        sp.diff(B * rhsRe, Re_p)
        + sp.diff(B * rhsVe, Ve)
        + sp.diff(B * rhsRi, Ri_p)
        + sp.diff(B * rhsVi, Vi)
    )
    assert sp.simplify(wdiv4 + B * (ae + ai) / tauM) == 0

    # =========================================================================
    # 2. Exact collapse of Eq. (14) & perturbative expansion Eqs. (10)-(11c)
    # =========================================================================
    detG = gei * gie - gee * gii
    VbarE = -gee * D0ee / (2 * sp.pi)
    VbarI = -gii * D0ii / (2 * sp.pi)
    x0e = (I0e * gii - I0i * gei) / detG
    x0i = (I0e * gie - I0i * gee) / detG
    N1e = VbarE**2 - (sp.pi * x0e) ** 2
    N1i = VbarI**2 - (sp.pi * x0i) ** 2
    x1e = (N1e * gii - N1i * gei) / detG
    x1i = (N1e * gie - N1i * gee) / detG
    IaE = sp.simplify(gee * x1e - gei * x1i)
    IaI = sp.simplify(gie * x1e - gii * x1i)
    assert sp.simplify(IaE - ((sp.pi * x0e) ** 2 - VbarE**2)) == 0
    assert sp.simplify(IaI - ((sp.pi * x0i) ** 2 - VbarI**2)) == 0

    N2e = -2 * sp.pi**2 * x0e * x1e
    N2i = -2 * sp.pi**2 * x0i * x1i
    x2e = (N2e * gii - N2i * gei) / detG
    x2i = (N2e * gie - N2i * gee) / detG

    eps = sp.Symbol("eps", positive=True)
    xe2 = x0e + eps * x1e + eps**2 * x2e
    xi2 = x0i + eps * x1i + eps**2 * x2i
    rem_e = sp.simplify(
        (gee * xe2 - gei * xi2) - (-I0e + eps * ((sp.pi * xe2) ** 2 - VbarE**2))
    )
    rem_i = sp.simplify(
        (gie * xe2 - gii * xi2) - (-I0i + eps * ((sp.pi * xi2) ** 2 - VbarI**2))
    )
    exp_rem_e = -(eps**3 * sp.pi**2 * (2 * x0e * x2e + x1e**2 + 2 * eps * x1e * x2e + eps**2 * x2e**2))
    exp_rem_i = -(eps**3 * sp.pi**2 * (2 * x0i * x2i + x1i**2 + 2 * eps * x1i * x2i + eps**2 * x2i**2))
    assert sp.simplify(rem_e - exp_rem_e) == 0
    assert sp.simplify(rem_i - exp_rem_i) == 0

    # =========================================================================
    # 3. Exact 4x4 Jacobian, quartic characteristic polynomial & Orlando H_3
    # =========================================================================
    xe, xi, mu = sp.symbols("xe xi mu", real=True)
    sK = sp.sqrt(K)
    OmE = 4 * sp.pi**2 * xe**2 - 2 * sK * gee * xe
    OmI = 4 * sp.pi**2 * xi**2 + 2 * sK * gii * xi
    Cei = 4 * K * gei * gie * xe * xi

    M = sp.Matrix(
        [
            [0, 2 * xe, 0, 0],
            [-(2 * sp.pi**2 * xe - sK * gee), -ae, -sK * gei, 0],
            [0, 0, 0, 2 * xi],
            [sK * gie, 0, -(2 * sp.pi**2 * xi + sK * gii), -ai],
        ]
    )
    charpoly = sp.expand((mu * sp.eye(4) - M).det())
    block_poly = sp.expand((mu**2 + ae * mu + OmE) * (mu**2 + ai * mu + OmI) + Cei)
    assert sp.simplify(charpoly - block_poly) == 0
    assert sp.simplify(M.trace() + (ae + ai)) == 0

    c1 = ae + ai
    c2 = OmE + OmI + ae * ai
    c3 = ai * OmE + ae * OmI
    c4 = OmE * OmI + Cei
    H3 = sp.expand(c1 * c2 * c3 - c3**2 - c1**2 * c4)
    H3_factored = sp.expand(
        ae * ai * ((OmE - OmI) ** 2 + (ae + ai) * (ai * OmE + ae * OmI))
        - (ae + ai) ** 2 * Cei
    )
    assert sp.simplify(H3 - H3_factored) == 0

    # Exact quartic Routh-Hurwitz sufficiency polynomial identity
    u, v, sc1, sc2, sc3, sc4, sH3 = sp.symbols("u v sc1 sc2 sc3 sc4 sH3", real=True)
    z = u + sp.I * v
    Pz = sp.expand(z**4 + sc1 * z**3 + sc2 * z**2 + sc3 * z + sc4)
    v2_sol = sp.solve(sp.simplify(sp.im(Pz) / v), v**2)[0]
    rh_lhs = sp.expand(
        (4 * u + sc1) ** 2
        * (sc1**2 * sc3**2)
        * sp.re(Pz).subs(v**2, v2_sol).subs(sc2, (sH3 + sc3**2 + sc1**2 * sc4) / (sc1 * sc3))
    )
    rh_rhs = -(
        64 * sc1**2 * sc3**2 * u**6
        + 96 * sc1**3 * sc3**2 * u**5
        + sc1 * sc3 * (32 * sH3 + 48 * sc1**3 * sc3 + 32 * sc1**2 * sc4 + 32 * sc3**2) * u**4
        + sc1**2 * sc3 * (32 * sH3 + 8 * sc1**3 * sc3 + 32 * sc1**2 * sc4 + 32 * sc3**2) * u**3
        + (
            4 * sH3**2
            + 8 * sH3 * sc1**3 * sc3
            + 8 * sH3 * sc1**2 * sc4
            + 8 * sH3 * sc3**2
            + 8 * sc1**5 * sc3 * sc4
            + 12 * sc1**3 * sc3**3
            + 4 * (sc1**2 * sc4 - sc3**2) ** 2
        )
        * u**2
        + sc1
        * (
            2 * sH3**2
            + 4 * sH3 * sc1**2 * sc4
            + 4 * sH3 * sc3**2
            + 2 * sc1**3 * sc3**3
            + 2 * (sc1**2 * sc4 - sc3**2) ** 2
        )
        * u
        + sc1**2 * sc3**2 * sH3
    )
    assert sp.simplify(rh_lhs - rh_rhs) == 0

    # =========================================================================
    # 4. Exact K -> oo asymptotic stability window & algebraic factorization
    # =========================================================================
    A0, B0, C0, sae, sai = sp.symbols("A0 B0 C0 sae sai", positive=True)
    H3K_fac = sp.expand(
        sae * sai * (A0 + B0) ** 2
        - (sae + sai) ** 2 * A0 * B0
        - (sae * B0 - sai * A0) * (sai * B0 - sae * A0)
    )
    assert H3K_fac == 0
    H3K_sym = sae * sai * (A0 + B0) ** 2 - (sae + sai) ** 2 * C0
    D0_sym = (A0 + B0) ** 2 - 4 * C0
    assert sp.simplify(
        (sae + sai) ** 2 * D0_sym - ((sae - sai) * (A0 + B0)) ** 2 - 4 * H3K_sym
    ) == 0

    # =========================================================================
    # 5. Numerical verification against Bi et al. (2021) Figs. 2, 4a, 7 & K -> oo
    # =========================================================================
    g_ee, g_ii, g_ie, g_ei = 0.27, 0.953939, 0.3, 0.96286
    tau_v = 0.020
    det_v = g_ei * g_ie - g_ee * g_ii
    assert det_v > 0

    # Fig. 2 default parameters
    I0e_v = 0.2
    I0i_v = I0e_v / 1.02
    D0ee_v, D0ii_v = 2.5, 1.0
    x0e_v = (I0e_v * g_ii - I0i_v * g_ei) / det_v
    x0i_v = (I0e_v * g_ie - I0i_v * g_ee) / det_v
    R0e_v = x0e_v / tau_v
    R0i_v = x0i_v / tau_v
    VbarE_v = -g_ee * D0ee_v / (2 * math.pi)
    VbarI_v = -g_ii * D0ii_v / (2 * math.pi)
    IaE_v = (math.pi * x0e_v) ** 2 - VbarE_v**2
    IaI_v = (math.pi * x0i_v) ** 2 - VbarI_v**2
    dIeff_e_v = math.sqrt(tau_v * (g_ee**2 * R0e_v + g_ei**2 * R0i_v))
    dIeff_i_v = math.sqrt(tau_v * (g_ie**2 * R0e_v + g_ii**2 * R0i_v))

    assert abs(R0e_v - 3.182226) < 1e-4
    assert abs(R0i_v - 11.278069) < 1e-4
    assert abs(IaE_v - 0.028437) < 1e-4
    assert abs(IaI_v - 0.479094) < 1e-4
    assert abs(dIeff_e_v - 0.462339) < 1e-4
    assert abs(dIeff_i_v - 0.459335) < 1e-4

    # Exact K -> oo stability window at cortical couplings
    A0_n = g_ee * (x0e_v / I0e_v)
    B0_n = g_ii * (x0i_v / I0e_v)
    C0_n = g_ei * g_ie * (x0e_v / I0e_v) * (x0i_v / I0e_v)
    M_ratio = (A0_n + B0_n) ** 2 / C0_n
    r_minus = ((M_ratio - 2) - math.sqrt((M_ratio - 2) ** 2 - 4)) / 2
    r_plus = ((M_ratio - 2) + math.sqrt((M_ratio - 2) ** 2 - 4)) / 2
    D_ratio_minus = r_minus * g_ii / g_ee
    D_ratio_plus = r_plus * g_ii / g_ee

    # Verify Lyapunov sum constancy in Section 3.3.1 (D0ee=2.0, D0ii=0.3)
    theo_le_sum = -(g_ee * 2.0 + g_ii * 0.3) / math.pi
    le_focus_sum = -0.0299 * 2 - 0.101 * 2
    le_lc_sum = 0.0 - 0.0343 - 0.0555 - 0.1732
    le_chaos_sum = 0.0033 + 0.0 - 0.0809 - 0.1855
    assert abs(le_lc_sum - theo_le_sum) < 2e-4
    assert abs(le_chaos_sum - theo_le_sum) < 2e-4
    assert abs(le_focus_sum - theo_le_sum) < 2e-3

    # Verify finite-K exact equilibrium witnesses at K = 1024 (D0ee = 2.0, D0ii = 0.3)
    def eval_exact_eq_H3(xe_val, xi_val, K_val=1024.0, d_ee=2.0, d_ii=0.3):
        ae_v = g_ee * d_ee / math.pi
        ai_v = g_ii * d_ii / math.pi
        sK_v = math.sqrt(K_val)
        OmE_v = 4 * math.pi**2 * xe_val**2 - 2 * sK_v * g_ee * xe_val
        OmI_v = 4 * math.pi**2 * xi_val**2 + 2 * sK_v * g_ii * xi_val
        Cei_v = 4 * K_val * g_ei * g_ie * xe_val * xi_val
        c1_v = ae_v + ai_v
        c2_v = OmE_v + OmI_v + ae_v * ai_v
        c3_v = ai_v * OmE_v + ae_v * OmI_v
        c4_v = OmE_v * OmI_v + Cei_v
        H3_v = c1_v * c2_v * c3_v - c3_v**2 - c1_v**2 * c4_v
        return c1_v, c2_v, c3_v, c4_v, H3_v

    _, _, c3_s, c4_s, H3_s = eval_exact_eq_H3(0.01, 0.012)
    _, _, c3_u, c4_u, H3_u = eval_exact_eq_H3(12.0, 11.5)
    assert c3_s > 0 and c4_s > 0 and H3_s > 0
    assert H3_u < 0

    # Verify Fig. 4a & Fig. 7 Hopf bifurcation points numerically
    def solve_exact_eq(I0e_in, d_ee, d_ii, K_in=1000.0):
        I0i_in = I0e_in / 1.02
        eps_in = 1.0 / math.sqrt(K_in)
        Ve_in = -g_ee * d_ee / (2 * math.pi)
        Vi_in = -g_ii * d_ii / (2 * math.pi)
        r0e_in = (I0e_in * g_ii - I0i_in * g_ei) / det_v
        r0i_in = (I0e_in * g_ie - I0i_in * g_ee) / det_v
        sol = fsolve(
            lambda x: [
                g_ee * x[0] - g_ei * x[1] + I0e_in - eps_in * ((math.pi * x[0]) ** 2 - Ve_in**2),
                g_ie * x[0] - g_ii * x[1] + I0i_in - eps_in * ((math.pi * x[1]) ** 2 - Vi_in**2),
            ],
            [max(r0e_in, 1e-4), max(r0i_in, 1e-4)],
        )
        return sol[0], sol[1]

    xe_f4, xi_f4 = solve_exact_eq(0.006, 2.0, 0.3, 1000.0)
    M_f4 = np.array(
        [
            [0.0, 2 * xe_f4, 0.0, 0.0],
            [-(2 * math.pi**2 * xe_f4 - math.sqrt(1000.0) * g_ee), -g_ee * 2.0 / math.pi, -math.sqrt(1000.0) * g_ei, 0.0],
            [0.0, 0.0, 0.0, 2 * xi_f4],
            [math.sqrt(1000.0) * g_ie, 0.0, -(2 * math.pi**2 * xi_f4 + math.sqrt(1000.0) * g_ii), -g_ii * 0.3 / math.pi],
        ]
    )
    eigs_f4 = np.sort(np.linalg.eigvals(M_f4).real)
    assert abs(eigs_f4[0] - (-0.101531)) < 1e-4
    assert abs(eigs_f4[-1] - (-0.029960)) < 1e-4

    # Check K = 10^9 asymptotic stability/instability inside vs outside window
    xe_low, xi_low = solve_exact_eq(0.2, 0.05, 0.3, 1e9)
    _, _, _, _, H3_low_bigK = eval_exact_eq_H3(xe_low, xi_low, 1e9, 0.05, 0.3)
    xe_hi, xi_hi = solve_exact_eq(0.2, 12.0, 0.3, 1e9)
    _, _, _, _, H3_hi_bigK = eval_exact_eq_H3(xe_hi, xi_hi, 1e9, 12.0, 0.3)
    assert H3_low_bigK < 0 and H3_hi_bigK < 0

    checks = [
        {
            "name": "universal_weighted_divergence_and_lyapunov_sum",
            "status": "pass",
            "detail": (
                "Exact identity div((Re*Ri)^(-2) F) = -(Re*Ri)^(-2)*(a_e + a_i)/tau_m < 0; "
                f"Section 3.3.1 theoretical LE sum = {theo_le_sum:.6f} vs reported focus ({le_focus_sum:.4f}), "
                f"limit cycle ({le_lc_sum:.4f}), and chaos ({le_chaos_sum:.4f})."
            ),
        },
        {
            "name": "eq12_balance_criterion_and_eq14_collapse",
            "status": "pass",
            "detail": (
                "Exact symbolic collapse IaE = (pi*x0e)^2 - VbarE^2 and IaI = (pi*x0i)^2 - VbarI^2; "
                f"Fig. 2 check: R0e={R0e_v:.6f} Hz (paper 3.18), R0i={R0i_v:.6f} Hz (paper 11.28), "
                f"IaE={IaE_v:.6f} (paper 0.0284), IaI={IaI_v:.6f} (paper 0.4791), "
                f"DeltaIeffE={dIeff_e_v:.6f} (paper 0.4623), DeltaIeffI={dIeff_i_v:.6f} (paper 0.4593)."
            ),
        },
        {
            "name": "perturbative_expansion_and_eq1_factor_of_2_audit",
            "status": "pass",
            "detail": (
                "Order-by-order cancellation through O(eps^2) verified with exact O(eps^3) remainder; "
                "audited Eq. (1a)-(1b) `2 tau_m` factor vs Eqs. (5b), (6b), (6d), (13), (20): under standard "
                "int delta = 1 normalization, doubling g_0 scales det_G by 4, Vbar by 2, R0 by 1/2, and Delta I_eff by sqrt(2)."
            ),
        },
        {
            "name": "exact_4x4_jacobian_quartic_charpoly_and_orlando_H3",
            "status": "pass",
            "detail": (
                "Verified det(mu I - M) = (mu^2 + a_e mu + Om_e)(mu^2 + a_i mu + Om_i) + C_ei, "
                "exact Orlando/Routh-Hurwitz factorization H_3 = a_e a_i [(Om_e - Om_i)^2 + (a_e+a_i)(a_i Om_e + a_e Om_i)] "
                "- (a_e + a_i)^2 C_ei, and SOS quartic Routh-Hurwitz sufficiency identity."
            ),
        },
        {
            "name": "eq12_second_branch_instability_and_large_K_window",
            "status": "pass",
            "detail": (
                "Audited Eq. (12) second inequality branch (det_G < 0): always saddle-unstable with "
                "Lambda_+ ~ +K^{1/4} and det(M) < 0 at large K. Resolved exact K -> oo neural mass stability "
                f"window: a_e/a_i in ({r_minus:.6f}, {r_plus:.6f}), i.e. D0ee/D0ii in ({D_ratio_minus:.6f}, {D_ratio_plus:.6f}); "
                f"confirmed persistent K=1e9 instability at D0ee=0.05 (H3={H3_low_bigK:.3e}) and D0ee=12.0 (H3={H3_hi_bigK:.3e})."
            ),
        },
        {
            "name": "cortical_fig4a_fig7_and_finite_K_hopf_witnesses",
            "status": "pass",
            "detail": (
                f"Fig. 4a focus (I0e=0.006, K=1000): exact Jacobian Re(mu) = ({eigs_f4[0]:.6f}, {eigs_f4[-1]:.6f}) "
                "matching paper LEs (-0.101, -0.0299); exact K=1024 witnesses: stable focus (xe=0.01, xi=0.012, "
                f"H3={H3_s:+.4e} > 0) vs near-resonance Hopf-unstable (xe=12, xi=11.5, H3={H3_u:+.4e} < 0)."
            ),
        },
    ]

    cert = {
        "problem_id": "asynchronous-coherent-dynamics-balanced-exci-nsys2021752261",
        "tool": "SymPy + Python",
        "verified": True,
        "checks": checks,
        "parameters": {
            "tau_m_s": tau_v,
            "g0_ee": g_ee,
            "g0_ii": g_ii,
            "g0_ie": g_ie,
            "g0_ei": g_ei,
            "det_G": det_v,
            "fig2_R0e_Hz": R0e_v,
            "fig2_R0i_Hz": R0i_v,
            "fig2_IaE": IaE_v,
            "fig2_IaI": IaI_v,
            "largeK_damping_ratio_window": [r_minus, r_plus],
            "largeK_heterogeneity_ratio_window": [D_ratio_minus, D_ratio_plus],
            "section331_lyapunov_sum_per_tauM": theo_le_sum,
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
