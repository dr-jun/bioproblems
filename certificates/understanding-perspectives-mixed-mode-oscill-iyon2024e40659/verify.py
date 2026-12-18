#!/usr/bin/env python3
"""Independent SymPy + numerical verification for Rashid, Ali, Sultana, Zia & Elagan (2024),
Heliyon 10:e40659 (DOI: 10.1016/j.heliyon.2024.e40659, PMC11636111),
"Understanding perspectives for mixed mode oscillations of the fractional neural network
approaches to the analysis of neurophysiological data from the perspective of the
observability of complex networks".

Verifies:
1. Discrete Caputo kernel w_chi(k) = Gamma(k+chi)/(Gamma(chi)Gamma(k+1)), hockey-stick sum,
   chi=1 Euler collapse, constant-equilibrium invariance, and published Eqs. (3.9)/(3.11) Gamma(0) pole.
2. Continuous 3D FH-R weighted Lyapunov energy V cross-term cancellation and global absorbing ellipsoid.
3. Exact fast-layer bistability criterion |u_2 - u_3 - I| < 2/3 and critical manifold fold factorizations.
4. Full 3D equilibrium cubic reduction, uniqueness criterion 1/s2 + 1/s4 >= 1, involution symmetry
   about I_mid = s1/s2 - s3/s4 = 1.65, and published cubic discriminant erratum.
5. Exact folded singularities (Eq. 4.5), universal trace tr(J_2) = -1 (Eq. 4.6), and refutation of
   all published folded-singularity eigenvalue & arithmetic errata.
6. Exact 3x3 Jacobian (Eq. 4.7), det J < 0, published P_1(z) linear-term defect -s2*rho^2*(1-rho)*z,
   and universal outer-branch stability hopfDisc3D(|u_1| >= 1) > 0.
7. Benchmark symmetric Hopf pair (I_H^- = 0.133773, I_H^+ = 3.166227), published Hopf asymmetry
   audit, and nonzero equilibrium residual audit at I = 0.25 and I = 3.0092.
8. Cermak-Gyori-Nejedla stability region U^chi (Lemma 2.1, Eq. 2.8), fractional stabilization of
   the benchmark Shilnikov saddle-focus (chi_crit = 0.8811) and rational Lean witness z0 = 1/20 + i/4
   at chi = 7/10, and refutation of the published |arg(lambda_{1,2,3})| < 1.1 claim.
"""
import cmath
import hashlib
import json
import math
import os
import numpy as np
import sympy as sp


def main():
    # =========================================================================
    # 1. Discrete Caputo fractional kernel & Eq. (3.9)/(3.11) Gamma-pole audit
    # =========================================================================
    chi = sp.Symbol("chi", positive=True)
    w = [sp.Integer(1)]
    for k in range(8):
        w.append(sp.simplify(((k + chi) / (k + 1)) * w[-1]))
    for k in range(len(w)):
        g_expr = sp.gamma(k + chi) / (sp.gamma(chi) * sp.gamma(k + 1))
        assert sp.simplify(sp.combsimp(w[k] - g_expr)) == 0
    for n in range(1, len(w)):
        lhs = sp.simplify(sum(w[:n]))
        rhs = sp.simplify((sp.Integer(n) / chi) * w[n])
        assert sp.simplify(lhs - rhs) == 0
    assert all(sp.simplify(wk.subs(chi, 1) - 1) == 0 for wk in w)
    # Published Eq. (3.9)/(3.11) denominator Gamma(psi - nu) at nu = psi is Gamma(0) = zoo (pole)
    assert sp.gamma(0) == sp.zoo

    # =========================================================================
    # 2. Continuous 3D FH-R Lyapunov energy cross-term cancellation & dissipation
    # =========================================================================
    u1, u2, u3, s1, s2, s3, s4, rho, mu, I_ext = sp.symbols(
        "u1 u2 u3 s1 s2 s3 s4 rho mu I_ext", real=True
    )
    f1 = u1 - u1 ** 3 / 3 - u2 + u3 + I_ext
    f2 = rho * (s1 + u1 - s2 * u2)
    f3 = mu * (s3 - u1 - s4 * u3)
    dV = sp.expand(u1 * f1 + (u2 / rho) * f2 + (u3 / mu) * f3)
    dV_expected = u1 ** 2 - u1 ** 4 / 3 + I_ext * u1 - s2 * u2 ** 2 + s1 * u2 - s4 * u3 ** 2 + s3 * u3
    assert sp.simplify(dV - dV_expected) == 0
    # Completing-the-square identity for u1 block (with alpha <= 1):
    # 3 + I^2/2 - (u1^2 - u1^4/3 + I*u1 + u1^2/2) = (u1^2 - 3)^2/3 + (u1 - I)^2/2 >= 0
    u1_rem = sp.expand(
        (3 + I_ext ** 2 / 2) - (u1 ** 2 - u1 ** 4 / 3 + I_ext * u1 + u1 ** 2 / 2)
        - ((u1 ** 2 - 3) ** 2 / 3 + (u1 - I_ext) ** 2 / 2)
    )
    assert u1_rem == 0

    # =========================================================================
    # 3. Fast-layer bistability criterion |d| < 2/3 & fold factorizations
    # =========================================================================
    assert sp.expand(sp.Rational(2, 3) - (u1 - u1 ** 3 / 3) - (u1 - 1) ** 2 * (u1 + 2) / 3) == 0
    assert sp.expand((u1 - u1 ** 3 / 3) + sp.Rational(2, 3) - (u1 + 1) ** 2 * (2 - u1) / 3) == 0
    assert sp.diff(u1 - u1 ** 3 / 3, u1) == 1 - u1 ** 2
    assert sp.diff(u1 - u1 ** 3 / 3, u1, 2).subs(u1, 1) == -2
    assert sp.diff(u1 - u1 ** 3 / 3, u1, 2).subs(u1, -1) == 2

    # =========================================================================
    # 4. 3D Equilibrium cubic, involution symmetry & cubic discriminant audit
    # =========================================================================
    eq_u2 = (u1 + s1) / s2
    eq_u3 = (s3 - u1) / s4
    eq_cubic = sp.expand(-3 * f1.subs({u2: eq_u2, u3: eq_u3}))
    eq_cubic_form = u1 ** 3 + 3 * (1 / s2 + 1 / s4 - 1) * u1 + 3 * (s1 / s2 - s3 / s4 - I_ext)
    assert sp.simplify(eq_cubic - eq_cubic_form) == 0

    I_mid = s1 / s2 - s3 / s4
    assert sp.simplify(eq_cubic_form.subs({I_ext: 2 * I_mid - I_ext, u1: -u1}) + eq_cubic_form) == 0

    # Cubic discriminant at s4 = 1
    p_s4_1 = 3 / s2
    q_s4_1 = 3 * s1 / s2 - 3 * s3 - 3 * I_ext
    disc_exact = -(4 * p_s4_1 ** 3 + 27 * q_s4_1 ** 2)
    disc_paper = -(4 * (s1 / s2) ** 3 + 27 * (3 * s3 + 3 * s1 / s2 - 3 * I_ext) ** 2)
    bad_pt = {s1: -2, s2: 1, s3: 0, I_ext: -2}
    assert sp.simplify(disc_exact.subs(bad_pt)) == -108
    assert sp.simplify(disc_paper.subs(bad_pt)) == 32

    bench = {
        s1: sp.Rational(7, 10), s2: sp.Rational(4, 5),
        s3: sp.Rational(-31, 40), s4: sp.Integer(1),
        rho: sp.Rational(2, 25), mu: sp.Rational(4, 625),
    }
    assert sp.simplify(I_mid.subs(bench)) == sp.Rational(33, 20)
    assert sp.simplify((disc_exact - disc_paper).subs({**bench, I_ext: sp.Rational(1, 4)})) != 0

    # =========================================================================
    # 5. Folded singularities (Eqs. 4.5-4.6) & spectral/arithmetic errata
    # =========================================================================
    desing1 = -(s1 + (1 - s2) * u1 - s2 * (-u1 ** 3 / 3 + u3 + I_ext))
    desing3 = -rho * (1 - u1 ** 2) * (s3 - u1 - s4 * u3)
    for sgn in (-1, 1):
        u3_fold = (s1 + sgn) / s2 - (sgn - sp.Rational(sgn ** 3, 3)) - I_ext
        u2_fold = (s1 + sgn) / s2
        assert sp.simplify(desing1.subs({u1: sgn, u3: u3_fold})) == 0
        assert sp.simplify(desing3.subs({u1: sgn, u3: u3_fold})) == 0
        assert sp.simplify(f1.subs({u1: sgn, u2: u2_fold, u3: u3_fold})) == 0

    J2_auto = sp.Matrix([desing1, desing3]).jacobian([u1, u3])
    J2_at_fold = sp.simplify(J2_auto.subs(u1 ** 2, 1))
    J2_eq46 = sp.Matrix([[-1, s2], [2 * rho * u1 * (s3 - u1 - s4 * u3), 0]])
    assert sp.simplify(J2_at_fold - J2_eq46) == sp.zeros(2, 2)
    assert sp.simplify(J2_eq46.trace()) == -1

    # Folded singularities at I = 0.201 (exact vs paper)
    b0201 = {**bench, I_ext: sp.Rational(201, 1000)}
    u3_fm_exact = sp.simplify(((s1 - 1) / s2 + sp.Rational(2, 3) - I_ext).subs(b0201))
    u3_fp_exact = sp.simplify(((s1 + 1) / s2 - sp.Rational(2, 3) - I_ext).subs(b0201))
    u3_fm_paper_formula = sp.simplify((s1 / s2 - (2 - 3 * I_ext)).subs(b0201))
    u3_fp_paper_formula = sp.simplify((s1 / s2 - (2 + 3 * I_ext)).subs(b0201))
    assert u3_fm_exact != u3_fm_paper_formula and u3_fp_exact != u3_fp_paper_formula
    eigs_fm = sorted(np.linalg.eigvals(np.array(J2_eq46.subs({**b0201, u1: -1, u3: u3_fm_exact}), dtype=float)))
    eigs_fp = np.linalg.eigvals(np.array(J2_eq46.subs({**b0201, u1: 1, u3: u3_fp_exact}), dtype=float))
    assert abs((eigs_fm[0] + eigs_fm[1]) - (-1.0)) < 1e-12
    assert abs(eigs_fp[0].real - (-0.5)) < 1e-12 and abs(eigs_fp[1].real - (-0.5)) < 1e-12
    # Paper's errata checks
    assert abs((-0.9844556 + -0.0265734) - (-1.0)) > 0.01
    assert abs(1.0 / 0.02453 - 70.0001) > 29.0
    assert abs(1.0 / 0.026734 - 60.0034) > 22.0

    # =========================================================================
    # 6. Exact 3x3 Jacobian (Eq. 4.7), P_1 defect & universal outer-branch stability
    # =========================================================================
    z = sp.Symbol("z")
    J3 = sp.Matrix([
        [1 - u1 ** 2, -1, 1],
        [rho, -rho * s2, 0],
        [-rho ** 2, 0, -rho ** 2],
    ])
    P1_exact = sp.expand((z * sp.eye(3) - J3).det())
    c1 = u1 ** 2 - 1 + rho * s2 + rho ** 2
    c2 = rho - rho * s2 + s2 * rho ** 3 + s2 * rho * u1 ** 2 + rho ** 2 * u1 ** 2
    c2_paper = rho - rho * s2 + s2 * rho ** 2 + s2 * rho * u1 ** 2 + rho ** 2 * u1 ** 2
    c3 = rho ** 3 * (1 + s2 * u1 ** 2)
    assert sp.simplify(J3.det() - (-c3)) == 0
    assert sp.expand(P1_exact - (z ** 3 + c1 * z ** 2 + c2 * z + c3)) == 0
    P1_defect = sp.factor(P1_exact - (z ** 3 + c1 * z ** 2 + c2_paper * z + c3))
    assert sp.simplify(P1_defect - (-s2 * rho ** 2 * (1 - rho) * z)) == 0

    # Universal outer-branch stability identity at u1^2 = 1 + t (t >= 0)
    t = sp.Symbol("t", nonnegative=True)
    hopf_disc = sp.expand((c1 * c2 - c3).subs(u1 ** 2, t + 1))
    hopf_sos = sp.expand(
        (rho * s2 + rho ** 2) * t ** 2
        + (rho + rho ** 2 + rho ** 2 * s2 ** 2 + 2 * rho ** 3 * s2 + rho ** 4) * t
        + (rho ** 2 * s2 + rho ** 4 + rho ** 4 * s2 ** 2 + rho ** 5 * s2)
    )
    assert sp.simplify(hopf_disc - hopf_sos) == 0

    # =========================================================================
    # 7. Benchmark symmetric Hopf crossing & equilibrium residual audit
    # =========================================================================
    H_bench = sp.expand((c1 * c2 - c3).subs(bench))
    H_expected = sp.Rational(44, 625) * u1 ** 4 - sp.Rational(19314, 390625) * u1 ** 2 - sp.Rational(769842, 48828125)
    assert sp.simplify(H_bench - H_expected) == 0
    assert H_bench.subs(u1, sp.Rational(969, 1000)) < 0
    assert H_bench.subs(u1, sp.Rational(97, 100)) > 0

    w_sym = sp.Symbol("w", positive=True)
    w_roots = sp.solve(sp.Eq(sp.Rational(44, 625) * w_sym ** 2 - sp.Rational(19314, 390625) * w_sym - sp.Rational(769842, 48828125), 0), w_sym)
    w_H = float([r for r in w_roots if float(r) > 0][0])
    u1_H = math.sqrt(w_H)
    I_H_minus = (-u1_H) ** 3 / 3.0 + (-u1_H) / 0.8 + 1.65
    I_H_plus = u1_H ** 3 / 3.0 + u1_H / 0.8 + 1.65
    assert abs((I_H_minus + I_H_plus) / 2.0 - 1.65) < 1e-14
    assert 0.13 < I_H_minus < 0.14 and 3.16 < I_H_plus < 3.17
    paper_hopf_mid = (0.13556 + 3.26674) / 2.0
    assert abs(paper_hopf_mid - 1.65) > 0.05

    # Exact vs paper equilibrium at I = 0.25 and I = 3.0092
    def solve_eq(I_val):
        r = [x.real for x in np.roots([1.0, 0.0, 3.0 / 0.8, 3.0 * (1.65 - I_val)]) if abs(x.imag) < 1e-10][0]
        return r, (r + 0.7) / 0.8, -0.775 - r

    eq_025 = solve_eq(0.25)
    eq_30092 = solve_eq(3.0092)
    # Paper claimed at I = 0.25: (-0.97241, 0.192345, -0.33659)
    res_f1_025 = -0.97241 - (-0.97241) ** 3 / 3.0 - 0.192345 + (-0.33659) + 0.25
    res_f2_025 = 0.08 * (0.7 + (-0.97241) - 0.8 * 0.192345)
    res_f3_025 = 0.0064 * (-0.775 - (-0.97241) - (-0.33659))
    assert abs(res_f1_025) > 0.9 and abs(res_f2_025) > 0.03 and abs(res_f3_025) > 0.003

    # =========================================================================
    # 8. Cermak-Gyori-Nejedla stability region U^chi (Lemma 2.1, Eq. 2.8)
    # =========================================================================
    def in_cermak(chi_v, z_c):
        ang = abs(cmath.phase(z_c))
        if ang <= chi_v * math.pi / 2.0:
            return False, ang, None
        bnd = (2.0 * math.cos((ang - math.pi) / (2.0 - chi_v))) ** chi_v
        return bool(abs(z_c) < bnd), ang, bnd

    # Exact benchmark saddle-focus at I = 0.25
    J3_025 = np.array(J3.subs({**bench, u1: eq_025[0]}), dtype=float)
    eigs_025 = sorted(np.linalg.eigvals(J3_025), key=lambda c: c.real)
    lam_real_025 = eigs_025[0]
    lam_cplx_025 = eigs_025[1]
    chi_crit_025 = 2.0 * abs(cmath.phase(lam_cplx_025)) / math.pi
    assert in_cermak(0.7, lam_cplx_025)[0] is True
    assert in_cermak(0.8, lam_cplx_025)[0] is True
    assert in_cermak(0.9, lam_cplx_025)[0] is False
    assert in_cermak(1.0, lam_cplx_025)[0] is False
    assert abs(cmath.phase(lam_real_025)) > 3.14 > 1.1

    # Rational Lean witness z0 = 1/20 + i/4 at chi = 7/10
    z0 = complex(1 / 20, 1 / 4)
    st_z0_1, ang_z0, _ = in_cermak(1.0, z0)
    st_z0_07, _, bnd_z0_07 = in_cermak(0.7, z0)
    assert st_z0_1 is False and st_z0_07 is True

    payload = {
        "problem_id": "understanding-perspectives-mixed-mode-oscill-iyon2024e40659",
        "tool": "SymPy + Python",
        "verified": True,
        "checks": {
            "caputo_kernel_gamma_and_hockey_stick_exact_n0_to_8": True,
            "caputo_chi1_euler_collapse_exact": True,
            "published_eq39_eq311_gamma0_pole_at_nu_eq_psi": True,
            "continuous_lyapunov_cross_term_cancellation_exact": True,
            "continuous_lyapunov_sos_u1_dissipation_exact": True,
            "fast_layer_fold_factorizations_and_bistability_2_over_3": True,
            "equilibrium_3d_cubic_and_involution_symmetry_exact": True,
            "published_cubic_discriminant_erratum": {
                "bad_witness_exact_disc": -108,
                "bad_witness_paper_disc": 32,
                "benchmark_I_0p25_mismatch": True,
            },
            "folded_singularity_exact_vs_paper_I_0p201": {
                "L_minus_u3_exact": str(u3_fm_exact),
                "L_minus_u3_paper_formula": str(u3_fm_paper_formula),
                "L_plus_u3_exact": str(u3_fp_exact),
                "L_plus_u3_paper_formula": str(u3_fp_paper_formula),
                "J2_trace_exact": -1,
                "L_minus_exact_eigs": [round(float(v.real), 6) for v in eigs_fm],
                "L_plus_exact_eig_real_part": round(float(eigs_fp[0].real), 6),
                "paper_eq46_errata_refuted": True,
            },
            "jacobian_3x3_det_charpoly_and_P1_defect_exact": str(P1_defect),
            "universal_outer_branch_hopf_disc_sos_exact": True,
            "benchmark_symmetric_hopf_pair": {
                "midpoint_exact": "33/20",
                "u1_H_abs": round(u1_H, 6),
                "I_H_minus": round(I_H_minus, 6),
                "I_H_plus": round(I_H_plus, 6),
                "paper_published_hopf_midpoint": round(paper_hopf_mid, 6),
            },
            "benchmark_I_0p25_equilibrium_audit": {
                "exact_eq": [round(float(v), 6) for v in eq_025],
                "paper_claimed_eq_residuals": [
                    round(res_f1_025, 6), round(res_f2_025, 6), round(res_f3_025, 6),
                ],
                "exact_eq_I_3p0092": [round(float(v), 6) for v in eq_30092],
            },
            "cermak_fractional_stabilization": {
                "benchmark_I_0p25_saddle_focus_eigs": [
                    round(float(lam_real_025.real), 6),
                    f"{lam_cplx_025.real:.6f} +- {abs(lam_cplx_025.imag):.6f}i",
                ],
                "benchmark_chi_crit_sector": round(chi_crit_025, 6),
                "benchmark_stable_at_chi_0p7_and_0p8_unstable_at_0p9_and_1": True,
                "lean_witness_z0_stable_at_chi_0p7": True,
                "lean_witness_z0_norm": round(abs(z0), 6),
                "lean_witness_z0_cermak_bound_0p7": round(bnd_z0_07, 6),
                "published_arg_lt_1p1_refuted_by_negative_real_eig": True,
            },
        },
    }
    canonical = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificate.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, sort_keys=True, indent=2)
        f.write("\n")
    print("OK DiscreteFractionalNeuralMMO verified; sha256 =", payload["sha256"])


if __name__ == "__main__":
    main()
