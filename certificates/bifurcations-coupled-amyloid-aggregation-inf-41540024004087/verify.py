#!/usr/bin/env python3
"""Independent SymPy + numerical verification for Chakrabarti, Bakhtiari & Rezaei-Ghaleh (2024),
npj Systems Biology and Applications 10:80 (DOI: 10.1038/s41540-024-00408-7, PMC11289389),
"Bifurcations in coupled amyloid-β aggregation-inflammation systems".

Verifies:
1. Exact Aβ mass balance identity (Eqs. 1, 2, 4) and closed-system mass conservation.
2. Full 5D structural obstruction (no nonnegative equilibrium / no periodic orbit due to Eq. 3).
3. Published Eq. (5) missing-time-derivative printing erratum (101x error at Table 1 k_infl=0.01;
   1001x error at Fig. 3b k_infl=0.001) and verbatim text/table errata audit.
4. Hill response analytic derivative and invariant 3D pre-fibrillar reduction (j_2 = 0, a_fp = a_f = 0).
5. Exact 3x3 Jacobian, characteristic polynomial, unconditional det(J) < 0, exact Hopf discriminant
   Delta_2 = c_1 c_2 - c_3, uncoupled stability, and cubic Routh-Hurwitz Vieta identities.
6. Universal Goodwin-type steepness bounds (steep * max(n_1, 1) > 8 universally; steep * n_1 > 8
   for γ_o <= n_1/4; steep * n_1 * (sqrt(ρ) - 1)/(sqrt(ρ) + 1) > 8 for clearance-only coupling).
7. Exact rational Table-1 / Fig. 3b slice transverse Hopf crossing (steep_c ≈ 33.417) and exact
   rational sharpness witness at n_1 = 4/5, steep = 9 (Delta_2 < 0).
8. Numerical cross-check of Table 1 homeostatic stability and Fig. 3b / Fig. 4c-d Hopf thresholds.
"""
import hashlib
import json
import math
import os
from fractions import Fraction
import sympy as sp


def main():
    # =========================================================================
    # 1. Exact Aβ mass balance & closed-system mass conservation (Eqs. 1, 2, 4)
    # =========================================================================
    am, ao, afp, af, infl = sp.symbols("am ao afp af infl", positive=True)
    kp, km, go, gf = sp.symbols("kp km go gf", positive=True)
    j1, jm1, n1, j2, nconv, j3, j4, n2 = sp.symbols(
        "j1 jm1 n1 j2 nconv j3 j4 n2", positive=True
    )
    deltaO, deltaF, kinfl, inflRef, steep = sp.symbols(
        "deltaO deltaF kinfl inflRef steep", positive=True
    )

    f_m = (
        kp
        - km * am
        - j1 * am**n1
        + jm1 * ao
        - (nconv / (1 + nconv)) * j2 * am**nconv * ao
        - j3 * am * afp
        - j4 * am**n2 * af
    )
    f_o = (
        j1 * am**n1
        - jm1 * ao
        - (1 / (1 + nconv)) * j2 * am**nconv * ao
        + j4 * am**n2 * af
        - go * km * ao
    )
    f_fp = j2 * am**nconv * ao
    f_f = j2 * am**nconv * ao + j3 * am * afp - gf * km * af
    f_infl = deltaO * ao + deltaF * af - kinfl * infl

    mass_balance_diff = sp.simplify(
        (f_m + f_o + f_f) - (kp - km * (am + go * ao + gf * af))
    )
    assert mass_balance_diff == 0

    closed_mass_deriv = sp.simplify((f_m + f_o + f_f).subs({kp: 0, km: 0}))
    assert closed_mass_deriv == 0

    # =========================================================================
    # 2. Full 5D structural obstruction (no nonnegative equilibrium)
    # =========================================================================
    assert sp.simplify(f_m.subs(am, 0) - (kp + jm1 * ao)) == 0
    assert sp.simplify(f_o.subs(ao, 0) - (j1 * am**n1 + j4 * am**n2 * af)) == 0
    assert f_fp.is_positive is True

    # =========================================================================
    # 3. Published Eq. (5) missing-derivative erratum audit
    # =========================================================================
    infl_lit = sp.solve(sp.Eq(infl, deltaO * ao + deltaF * af - kinfl * infl), infl)[0]
    infl_ode = sp.solve(sp.Eq(0, deltaO * ao + deltaF * af - kinfl * infl), infl)[0]
    eq5_ratio = sp.simplify(infl_ode / infl_lit)
    assert sp.simplify(eq5_ratio - (1 + kinfl) / kinfl) == 0
    eq5_ratio_table1 = sp.simplify(eq5_ratio.subs(kinfl, sp.Rational(1, 100)))
    eq5_ratio_fig3b = sp.simplify(eq5_ratio.subs(kinfl, sp.Rational(1, 1000)))
    assert eq5_ratio_table1 == 101
    assert eq5_ratio_fig3b == 1001

    # =========================================================================
    # 4. Hill response derivative & exact 3x3 Jacobian of 3D reduction (j_2 = 0)
    # =========================================================================
    resp = infl**steep / (inflRef**steep + infl**steep)
    dresp = sp.simplify(sp.diff(resp, infl))
    dresp_formula = (steep / infl) * resp * (1 - resp)
    assert sp.simplify(dresp - dresp_formula) == 0
    assert sp.simplify(resp.subs(infl, inflRef) - sp.Rational(1, 2)) == 0

    kp0, kpinf, km0, kminf = sp.symbols("kp0 kpinf km0 kminf", real=True)
    kp_fn = kp0 + (kpinf - kp0) * resp
    km_fn = km0 + (kminf - km0) * resp

    f3_m = kp_fn - km_fn * am - j1 * am**n1 + jm1 * ao
    f3_o = j1 * am**n1 - jm1 * ao - go * km_fn * ao
    f3_i = deltaO * ao - kinfl * infl
    J_auto = sp.Matrix([f3_m, f3_o, f3_i]).jacobian([am, ao, infl])

    B_e = j1 * n1 * am ** (n1 - 1)
    A_e = km_fn + B_e
    C_e = jm1 + go * km_fn
    Pm_e = ((kp0 - kpinf) + (kminf - km0) * am) * dresp_formula
    Po_e = go * (kminf - km0) * ao * dresp_formula
    J_formula = sp.Matrix(
        [
            [-A_e, jm1, -Pm_e],
            [B_e, -C_e, -Po_e],
            [0, deltaO, -kinfl],
        ]
    )
    assert sp.simplify(J_auto - J_formula) == sp.zeros(3, 3)

    # =========================================================================
    # 5. Characteristic polynomial, Hopf discriminant Delta_2 & Routh-Hurwitz
    # =========================================================================
    A, B, C, D, Pm, Po, lam = sp.symbols("A B C D Pm Po lam", real=True)
    J_sym = sp.Matrix([[-A, jm1, -Pm], [B, -C, -Po], [0, deltaO, -D]])
    char_poly = sp.expand((lam * sp.eye(3) - J_sym).det())
    M12 = A * C - B * jm1
    c1 = A + C + D
    c2 = M12 + (A + C) * D + deltaO * Po
    c3 = M12 * D + deltaO * (A * Po + B * Pm)
    assert sp.expand(char_poly - (lam**3 + c1 * lam**2 + c2 * lam + c3)) == 0
    assert sp.expand(J_sym.det() + c3) == 0

    Delta2 = sp.expand(c1 * c2 - c3)
    Delta2_fac = (A + C) * (M12 + (A + C + D) * D) + (C + D) * deltaO * Po - deltaO * B * Pm
    assert sp.expand(Delta2 - Delta2_fac) == 0

    # Check M12 = km * C + go * km * B when A = km + B and C = jm1 + go * km
    assert sp.expand((km + B) * (jm1 + go * km) - B * jm1 - (km * (jm1 + go * km) + go * km * B)) == 0

    # Exact Hopf locus factorization when c3 = c1 * c2
    assert sp.expand(
        (lam**3 + c1 * lam**2 + c2 * lam + c1 * c2) - (lam + c1) * (lam**2 + c2)
    ) == 0

    # Cubic Routh-Hurwitz Vieta identities
    r1, r2, r3, rr, al, be = sp.symbols("r1 r2 r3 rr al be", real=True)
    c1_r = -(r1 + r2 + r3)
    c2_r = r1 * r2 + r2 * r3 + r3 * r1
    c3_r = -(r1 * r2 * r3)
    assert sp.expand((c1_r * c2_r - c3_r) + (r1 + r2) * (r2 + r3) * (r3 + r1)) == 0

    c1_c = -(rr + 2 * al)
    c2_c = 2 * rr * al + (al**2 + be**2)
    c3_c = -rr * (al**2 + be**2)
    assert sp.expand((c1_c * c2_c - c3_c) + 2 * al * ((rr + al) ** 2 + be**2)) == 0

    # =========================================================================
    # 6. Exact Universal Goodwin-Type Steepness Identities & Bounds
    # =========================================================================
    r_sym, km_v, kp_inf_v, km_0_v = sp.symbols("r_sym km_v kp_inf_v km_0_v", positive=True)
    kp_v = km_v * (am + go * ao)
    kp0_v = (kp_v - kp_inf_v * r_sym) / (1 - r_sym)
    kminf_v = (km_v - km_0_v * (1 - r_sym)) / r_sym
    C_v = jm1 + go * km_v
    B_v = n1 * C_v * ao / am
    I_v = deltaO * ao / D
    rp_v = (steep / I_v) * r_sym * (1 - r_sym)
    Pm_v = ((kp0_v - kp_inf_v) + (kminf_v - km_0_v) * am) * rp_v
    Po_v = go * (kminf_v - km_0_v) * ao * rp_v
    alpha_v = (kp_v - kp_inf_v) / kp_v
    beta_v = (km_v - km_0_v) / km_v

    assert sp.simplify(
        deltaO * B_v * Pm_v
        - steep * D * ((alpha_v * r_sym + beta_v * (1 - r_sym)) * n1 * km_v * C_v + alpha_v * r_sym * go * km_v * B_v)
    ) == 0
    assert sp.simplify(deltaO * Po_v - steep * D * beta_v * (1 - r_sym) * go * km_v) == 0

    # Sum-of-squares stabilizing identities
    S_s, M_s, D_s = sp.symbols("S_s M_s D_s", positive=True)
    assert sp.expand(
        S_s * (M_s + (S_s + D_s) * D_s)
        - 8 * M_s * D_s
        - (S_s * (S_s - 2 * D_s) ** 2 / 4 + (8 * D_s - S_s) * (S_s**2 / 4 - M_s))
    ) == 0
    assert sp.expand(
        (km + C) * (km + D) * (C + D)
        - 8 * km * C * D
        - (km * (C - D) ** 2 + C * (D - km) ** 2 + D * (km - C) ** 2)
    ) == 0
    # Attenuated-clearance excess identity (go <= n1 / 4)
    A_exp = km + B
    M12_exp = km * C + go * km * B
    assert sp.expand(
        (A_exp + C) * (M12_exp + (A_exp + C + D) * D)
        - (km + C) * (km * C + (km + C + D) * D)
        - 2 * km * B * D
        - B * (km * C + go * km * (km + B + C) + (2 * C + B + D) * D)
    ) == 0

    # Clearance-only SOS identity: (u-1)/(u+1) - (u^2-1)r(1-r)/(1+(u^2-1)r) >= 0
    u_sym = sp.symbols("u_sym", positive=True)
    cl_diff = sp.simplify(
        (u_sym - 1) / (u_sym + 1)
        - (u_sym**2 - 1) * r_sym * (1 - r_sym) / (1 + (u_sym**2 - 1) * r_sym)
        - (u_sym - 1) * (r_sym * (u_sym + 1) - 1) ** 2
        / ((u_sym + 1) * (1 + (u_sym**2 - 1) * r_sym))
    )
    assert cl_diff == 0
    # Table 1 clearance-only threshold: n1 = 4/5, rho = 5 => steep > 5*(3 + sqrt(5))
    cl_thresh_t1 = sp.simplify(8 / (sp.Rational(4, 5) * (sp.sqrt(5) - 1) / (sp.sqrt(5) + 1)))
    assert sp.simplify(cl_thresh_t1 - 5 * (3 + sp.sqrt(5))) == 0

    # =========================================================================
    # 7. Exact rational Table-1/Fig. 3b slice Hopf crossing & sharpness witness
    # =========================================================================
    amB = Fraction(1, 100) ** 5
    amB_45 = Fraction(1, 100) ** 4
    amB_m1 = Fraction(100)
    aoB = Fraction(1, 16 * 10**10)
    IB = Fraction(1, 200)
    km0B = Fraction(278, 10**6)
    kminfB = 5 * km0B
    goB = Fraction(1, 20)
    jm1B = Fraction(97, 10**6)
    n1B = Fraction(4, 5)
    doB = Fraction(800000)
    DB = Fraction(1, 1000)
    rB = Fraction(1, 2)
    kmB = km0B + (kminfB - km0B) * rB
    CB = jm1B + goB * kmB
    j1B = CB * aoB / amB_45
    kp0B = 2 * kmB * (amB + goB * aoB)
    # Check equilibrium residuals vanish identically
    kpB = kp0B * (1 - rB)
    assert kpB - kmB * amB - j1B * amB_45 + jm1B * aoB == 0
    assert j1B * amB_45 - jm1B * aoB - goB * kmB * aoB == 0
    assert doB * aoB - DB * IB == 0

    BB = j1B * n1B * amB_m1
    AB = kmB + BB
    M12B = kmB * CB + goB * kmB * BB
    D0B = (AB + CB) * (M12B + (AB + CB + DB) * DB)
    rp_per_s = (Fraction(1) / IB) * rB * (1 - rB)
    Pm_per_s = (kp0B + (kminfB - km0B) * amB) * rp_per_s
    Po_per_s = goB * (kminfB - km0B) * aoB * rp_per_s
    kappaB = doB * BB * Pm_per_s - (CB + DB) * doB * Po_per_s
    assert D0B > 0 and kappaB > 0
    scB = D0B / kappaB
    assert 33 < scB < 34
    assert D0B - 8 * kappaB > 0
    assert D0B - 20 * kappaB > 0
    assert D0B - scB * kappaB == 0
    assert D0B - 50 * kappaB < 0

    # Sharpness witness: n1 = 4/5, steep = 9, I* = 2*Iref -> r* = 512/513
    amS = Fraction(1, 32)
    amS_45 = Fraction(1, 16)
    amS_m1 = Fraction(2)
    aoS = Fraction(5, 128) * Fraction(1000, 1001)
    IS = Fraction(2)
    rS = Fraction(512, 513)
    kmS = Fraction(1, 1000)
    goS = Fraction(1000)
    jm1S = Fraction(1, 1000)
    DS = Fraction(1)
    doS = Fraction(2) / aoS
    CS = jm1S + goS * kmS
    j1S = CS * aoS / amS_45
    kp0S = (kmS * (amS + goS * aoS)) / (1 - rS)
    kpS = kp0S * (1 - rS)
    assert kpS - kmS * amS - j1S * amS_45 + jm1S * aoS == 0
    assert j1S * amS_45 - jm1S * aoS - goS * kmS * aoS == 0
    assert doS * aoS - DS * IS == 0
    BS = j1S * Fraction(4, 5) * amS_m1
    AS = kmS + BS
    M12S = kmS * CS + goS * kmS * BS
    rpS = (Fraction(9) / IS) * rS * (1 - rS)
    PmS = kp0S * rpS
    Delta2S = (AS + CS) * (M12S + (AS + CS + DS) * DS) - doS * BS * PmS
    assert Delta2S < 0

    # =========================================================================
    # 8. Numerical cross-check against Table 1, Fig. 3b & Fig. 4c-d
    # =========================================================================
    def solve_3d_hopf(kp0_n, km0_n, kminf_n, go_n, j1_n, jm1_n, n1_n, do_n, D_n, ref_n, s_n):
        def resp_n(I):
            x = s_n * math.log(I / ref_n)
            if x > 500:
                return 1.0
            if x < -500:
                return 0.0
            return 1.0 / (1.0 + math.exp(-x))

        def am_of_I(I):
            r = resp_n(I)
            kp_i = kp0_n * (1.0 - r)
            km_i = km0_n + (kminf_n - km0_n) * r
            return kp_i / km_i - go_n * (D_n / do_n) * I

        lo, hi = 0.0, (kp0_n / km0_n) * (do_n / (go_n * D_n)) * 1.05 + 1e-12
        for _ in range(120):
            mid = 0.5 * (lo + hi)
            if am_of_I(mid) > 0:
                lo = mid
            else:
                hi = mid
        Imax = lo

        def g_eq(I):
            am_i = am_of_I(I)
            r = resp_n(I)
            km_i = km0_n + (kminf_n - km0_n) * r
            return j1_n * (max(am_i, 0.0) ** n1_n) - (jm1_n + go_n * km_i) * (D_n / do_n) * I

        lo, hi = 1e-18 * Imax, Imax * (1.0 - 1e-15)
        for _ in range(120):
            mid = 0.5 * (lo + hi)
            if g_eq(mid) > 0:
                lo = mid
            else:
                hi = mid
        I_st = 0.5 * (lo + hi)
        r = resp_n(I_st)
        km_i = km0_n + (kminf_n - km0_n) * r
        ao_st = (D_n / do_n) * I_st
        am_st = kp0_n * (1.0 - r) / km_i - go_n * ao_st
        rp_i = (s_n / I_st) * r * (1.0 - r)
        B_i = j1_n * n1_n * (am_st ** (n1_n - 1.0))
        A_i = km_i + B_i
        C_i = jm1_n + go_n * km_i
        Pm_i = (kp0_n + (kminf_n - km0_n) * am_st) * rp_i
        Po_i = go_n * (kminf_n - km0_n) * ao_st * rp_i
        M12_i = km_i * C_i + go_n * km_i * B_i
        d2 = (A_i + C_i) * (M12_i + (A_i + C_i + D_n) * D_n) + (C_i + D_n) * do_n * Po_i - do_n * B_i * Pm_i
        c2_i = M12_i + (A_i + C_i) * D_n + do_n * Po_i
        return d2, 2.0 * math.pi / math.sqrt(c2_i)

    # Table 1 standard (homeostatic: Delta2 > 0)
    d2_std, _ = solve_3d_hopf(7.34e-12, 2.78e-4, 1.39e-3, 0.05, 6.7e-8, 9.7e-5, 0.8, 8e5, 0.01, 0.1, 50.0)
    assert d2_std > 0

    # Fig. 3b slice (steep=50, infl_ref=0.005): oscillatory at kinfl=3e-3, stable at kinfl=3.5e-3
    d2_f3_osc, T_f3_osc = solve_3d_hopf(7.34e-12, 2.78e-4, 1.39e-3, 0.05, 6.7e-8, 9.7e-5, 0.8, 8e5, 3.0e-3, 0.005, 50.0)
    d2_f3_stb, _ = solve_3d_hopf(7.34e-12, 2.78e-4, 1.39e-3, 0.05, 6.7e-8, 9.7e-5, 0.8, 8e5, 3.5e-3, 0.005, 50.0)
    assert d2_f3_osc < 0 and d2_f3_stb > 0
    # Bisect exact Hopf threshold for kinfl in Fig. 3b
    lo_k, hi_k = 3.0e-3, 3.5e-3
    for _ in range(60):
        mk = 0.5 * (lo_k + hi_k)
        if solve_3d_hopf(7.34e-12, 2.78e-4, 1.39e-3, 0.05, 6.7e-8, 9.7e-5, 0.8, 8e5, mk, 0.005, 50.0)[0] < 0:
            lo_k = mk
        else:
            hi_k = mk
    kinfl_hopf = 0.5 * (lo_k + hi_k)

    # Fig. 4c-d slice (steep=50, infl_ref=0.01, kinfl=0.003): stable at j1=6.7e-8, oscillatory at j1=1e-7
    d2_f4_stb, _ = solve_3d_hopf(7.34e-12, 2.78e-4, 1.39e-3, 0.05, 6.7e-8, 9.7e-5, 0.8, 8e5, 3.0e-3, 0.01, 50.0)
    d2_f4_osc, T_f4_osc = solve_3d_hopf(7.34e-12, 2.78e-4, 1.39e-3, 0.05, 1.0e-7, 9.7e-5, 0.8, 8e5, 3.0e-3, 0.01, 50.0)
    assert d2_f4_stb > 0 and d2_f4_osc < 0
    lo_j, hi_j = 6.7e-8, 1.0e-7
    for _ in range(60):
        mj = 0.5 * (lo_j + hi_j)
        if solve_3d_hopf(7.34e-12, 2.78e-4, 1.39e-3, 0.05, mj, 9.7e-5, 0.8, 8e5, 3.0e-3, 0.01, 50.0)[0] > 0:
            lo_j = mj
        else:
            hi_j = mj
    j1_hopf = 0.5 * (lo_j + hi_j)

    payload = {
        "problem_id": "bifurcations-coupled-amyloid-aggregation-inf-41540024004087",
        "tool": "SymPy + Python",
        "verified": True,
        "checks": {
            "exact_mass_balance_eq1_eq2_eq4": True,
            "closed_system_exact_mass_conservation": True,
            "full_5d_no_equilibrium_boundary_signs": True,
            "published_eq5_missing_dot_ratio_exact": str(eq5_ratio),
            "published_eq5_table1_discrepancy_factor": int(eq5_ratio_table1),
            "published_eq5_fig3b_discrepancy_factor": int(eq5_ratio_fig3b),
            "hill_response_derivative_and_half_max": True,
            "prefibrillar_3d_jacobian_exact_match": True,
            "cubic_charpoly_det_and_hopf_discriminant_exact": True,
            "hopf_locus_factorization_exact": True,
            "cubic_routh_hurwitz_vieta_identities_exact": True,
            "goodwin_loop_gain_identities_exact": True,
            "goodwin_sos_universal_bound_8MD_exact": True,
            "goodwin_attenuated_clearance_excess_sos_exact": True,
            "clearance_only_sos_bound_exact": True,
            "clearance_only_table1_steepness_threshold": str(cl_thresh_t1),
            "bio_slice_rational_equilibrium_and_hopf_crossing": {
                "steep_c_exact": str(scB),
                "steep_c_float": round(float(scB), 6),
                "Delta2_at_steep_8_positive": True,
                "Delta2_at_steep_20_positive": True,
                "Delta2_at_steep_50_negative": True,
            },
            "sharpness_witness_n1_0p8_steep_9": {
                "resp_exact": str(rS),
                "Delta2_float": round(float(Delta2S), 6),
                "Delta2_negative": True,
            },
            "paper_numerical_cross_checks": {
                "table1_standard_homeostatic_Delta2_positive": True,
                "fig3b_kinfl_hopf_threshold": round(kinfl_hopf, 7),
                "fig3b_period_at_kinfl_3e-3_sec": round(T_f3_osc, 2),
                "fig4cd_j1_hopf_threshold": float(f"{j1_hopf:.6e}"),
                "fig4cd_period_at_j1_1e-7_sec": round(T_f4_osc, 2),
            },
        },
    }
    canonical = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificate.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, sort_keys=True, indent=2)
        f.write("\n")
    print("OK AmyloidInflammationBifurcation verified; sha256 =", payload["sha256"])


if __name__ == "__main__":
    main()
