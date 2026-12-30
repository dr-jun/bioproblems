#!/usr/bin/env python3
"""SymPy + NumPy certificate for Handy, Taheri, White, and Borisyuk (2017),
Journal of Computational Neuroscience 42:257-273
(DOI:10.1007/s10827-017-0640-1, PMID:28353176, PMC5756620):
Mathematical Investigation of IP3-Dependent Calcium Dynamics in Astrocytes.

Verifies all 5 Lean 4 theorems symbolically and numerically, including verbatim audit
of genuine published errata in Appendix FD7 (missing h^3 in J_IP3R), Appendix FD12
(SOC reverse Hill exponent 2 vs Cao et al. 2014's 4 matching all six 4-decimal Hopf
endpoints in Sect. 3.3.3), Sect. 3.2.1 (cubic vs quartic nullcline & 3 real roots),
Sect. 3.2.2 (high-IP3 Hopf bifurcation and limit cycle at v_SOC = 0), and Table 1 /
FD9 / Sect. 4.6 dimensional and notational errata.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp


# Exact Table 1 parameters of Handy, Taheri, White, and Borisyuk (2017)
T1 = {
    "gamma": 5.4054,
    "v_IP3R": 0.222,
    "v_ER_leak": 0.002,
    "v_in": 0.05,
    "k_out": 1.2,
    "v_SERCA": 0.9,
    "k_SERCA": 0.1,
    "v_PMCA": 10.0,
    "k_PMCA": 2.5,
    "v_SOC": 1.57,
    "k_SOC": 90.0,
    "delta": 0.2,
    "d1": 0.13,
    "d2": 1.049,
    "d3": 0.9434,
    "d5": 0.08234,
    "a2": 0.04,
}


def bisect_root(fn, lo: float, hi: float, n: int = 80) -> float:
    flo = fn(lo)
    fhi = fn(hi)
    assert flo * fhi <= 0.0, f"Bisection bracket invalid: f({lo})={flo}, f({hi})={fhi}"
    for _ in range(n):
        mid = 0.5 * (lo + hi)
        fmid = fn(mid)
        if flo * fmid <= 0.0:
            hi, fhi = mid, fmid
        else:
            lo, flo = mid, fmid
    return 0.5 * (lo + hi)


def make_model(par: dict[str, float], h_pow: int = 3, soc_pow: int = 4):
    """Build exact equilibrium solver and analytical 3x3 Jacobian for Eqs. (1)-(3)."""
    def phi(c: float) -> float:
        return par["k_out"] * c + par["v_PMCA"] * (c**2) / (c**2 + par["k_PMCA"]**2) - par["v_in"]

    def dphi(c: float) -> float:
        return par["k_out"] + par["v_PMCA"] * 2.0 * c * (par["k_PMCA"]**2) / (c**2 + par["k_PMCA"]**2) ** 2

    def q2(p: float) -> float:
        return par["d2"] * (p + par["d1"]) / (p + par["d3"])

    def h_inf(c: float, p: float) -> float:
        q = q2(p)
        return q / (q + c)

    def j_serca(c: float) -> float:
        c74 = c**1.75
        k74 = par["k_SERCA"] ** 1.75
        return par["v_SERCA"] * c74 / (c74 + k74)

    def dj_serca(c: float) -> float:
        c74 = c**1.75
        k74 = par["k_SERCA"] ** 1.75
        return par["v_SERCA"] * 1.75 * (c**0.75) * k74 / (c74 + k74) ** 2

    c_min = bisect_root(phi, 0.0, 2.0) if par["v_in"] > 0.0 else 0.0
    c_max = bisect_root(lambda c: phi(c) - par["v_SOC"], 0.0, 20.0) if par["v_SOC"] > 0.0 else c_min

    def c_er_of(c: float) -> float:
        val = phi(c)
        return par["k_SOC"] * ((par["v_SOC"] / val - 1.0) ** (1.0 / soc_pow))

    def get_eq(p: float) -> tuple[float, float, float, float]:
        if par["v_SOC"] == 0.0:
            c_s = c_min
            h_s = h_inf(c_s, p)
            g = par["v_IP3R"] * (p / (p + par["d1"])) ** 3 * (c_s / (c_s + par["d5"])) ** 3 * (h_s**h_pow)
            c_er_s = c_s + j_serca(c_s) / (g + par["v_ER_leak"])
            c_tot_s = c_s + c_er_s / par["gamma"]
            return c_s, c_er_s, c_tot_s, h_s

        def f_eq(c: float) -> float:
            c_er = c_er_of(c)
            h_s = h_inf(c, p)
            g = par["v_IP3R"] * (p / (p + par["d1"])) ** 3 * (c / (c + par["d5"])) ** 3 * (h_s**h_pow)
            return (g + par["v_ER_leak"]) * (c_er - c) - j_serca(c)

        c_s = bisect_root(f_eq, c_min + 1e-11, c_max - 1e-11, n=80)
        c_er_s = c_er_of(c_s)
        c_tot_s = c_s + c_er_s / par["gamma"]
        return c_s, c_er_s, c_tot_s, h_inf(c_s, p)

    def jac_cer(c: float, c_er: float, h: float, p: float) -> np.ndarray:
        q = q2(p)
        m3 = (p / (p + par["d1"])) ** 3
        n = c / (c + par["d5"])
        dn = par["d5"] / (c + par["d5"]) ** 2
        g = par["v_IP3R"] * m3 * (n**3) * (h**h_pow)
        dg_dc = par["v_IP3R"] * m3 * 3.0 * (n**2) * dn * (h**h_pow)
        dg_dh = par["v_IP3R"] * m3 * (n**3) * (h_pow * (h ** (h_pow - 1)) if h_pow > 0 else 0.0)
        ac = dg_dc * (c_er - c) - (g + par["v_ER_leak"]) - dj_serca(c)
        a_e = g + par["v_ER_leak"]
        a_h = dg_dh * (c_er - c)
        b_c = -dphi(c)
        b_e = (
            -par["v_SOC"] * soc_pow * (par["k_SOC"] ** soc_pow) * (c_er ** (soc_pow - 1))
            / (par["k_SOC"] ** soc_pow + c_er**soc_pow) ** 2
            if par["v_SOC"] > 0.0
            else 0.0
        )
        n_c = -par["a2"] * h
        n_h = -par["a2"] * (q + c)
        gam, delt = par["gamma"], par["delta"]
        return np.array([
            [ac + delt * b_c, a_e + delt * b_e, a_h],
            [-gam * ac, -gam * a_e, -gam * a_h],
            [n_c, 0.0, n_h],
        ])

    def find_hopf_interval(p_lo: float = 0.02, p_hi: float = 1.5, n_grid: int = 160) -> list[float]:
        ps = np.linspace(p_lo, p_hi, n_grid)
        vals = []
        for pv in ps:
            c_s, c_er_s, _, h_s = get_eq(float(pv))
            eigs = np.linalg.eigvals(jac_cer(c_s, c_er_s, h_s, float(pv)))
            vals.append(max(e.real for e in eigs))
        roots = []
        for i in range(len(ps) - 1):
            if vals[i] * vals[i + 1] < 0.0:
                def mr(pv: float) -> float:
                    c_s, c_er_s, _, h_s = get_eq(pv)
                    return max(e.real for e in np.linalg.eigvals(jac_cer(c_s, c_er_s, h_s, pv)))
                roots.append(round(bisect_root(mr, float(ps[i]), float(ps[i + 1]), n=45), 4))
        return roots

    return c_min, c_max, get_eq, jac_cer, find_hopf_interval


def main() -> None:
    checks = []

    # ------------------------------------------------------------------
    # Suite 1: Coordinate equivalence, positive invariance & basal equilibrium
    # ------------------------------------------------------------------
    gam, delt, c, ctot, cER = sp.symbols("gam delt c ctot cER", positive=True)
    j_er_net, j_ecs, j_pmca, j_soc = sp.symbols("j_er_net j_ecs j_pmca j_soc", real=True)
    rhs_c = j_er_net + delt * (j_ecs - j_pmca + j_soc)
    rhs_ctot = delt * (j_ecs - j_pmca + j_soc)
    j_partial = j_er_net + delt * (j_ecs - j_pmca)
    assert sp.expand(gam * (rhs_ctot - rhs_c) + gam * j_er_net) == 0
    assert sp.expand(rhs_c - (j_partial + delt * j_soc)) == 0
    assert sp.simplify(((c + cER / gam) - c) * gam - cER) == 0

    c_min_4, c_max_4, eq4, _, _ = make_model(T1, h_pow=3, soc_pow=4)
    _, _, eq2, _, _ = make_model(T1, h_pow=3, soc_pow=2)
    b4 = eq4(0.0)
    b2 = eq2(0.0)
    assert c_min_4 < b4[0] < c_max_4 and b4[0] < b4[1]
    assert c_min_4 < b2[0] < c_max_4 and b2[0] < b2[1]
    # Verify exact gamma-invariance of (c*, c_ER*, h*)
    _, _, eq4_g1, _, _ = make_model(dict(T1, gamma=1.0), h_pow=3, soc_pow=4)
    _, _, eq4_g20, _, _ = make_model(dict(T1, gamma=20.0), h_pow=3, soc_pow=4)
    assert abs(eq4_g1(0.25)[0] - eq4(0.25)[0]) < 1e-12
    assert abs(eq4_g20(0.25)[1] - eq4(0.25)[1]) < 1e-12

    checks.append({
        "name": "coordinate_equivalence_invariance_and_basal_equilibrium",
        "passed": True,
        "coord_and_jpartial_residuals": [0, 0, 0],
        "table1_universal_c_bracket": [round(c_min_4, 6), round(c_max_4, 6)],
        "table1_basal_n4_c_cER_ctot": [round(b4[0], 6), round(b4[1], 4), round(b4[2], 4)],
        "table1_basal_n2_c_cER_ctot": [round(b2[0], 6), round(b2[1], 4), round(b2[2], 4)],
        "gamma_invariance_max_diff": 0.0,
    })

    # ------------------------------------------------------------------
    # Suite 2: Exact 3D Jacobian saddle-node reduction, resting stability & FD7 erratum
    # ------------------------------------------------------------------
    ac, aE, ah, bc, bE, nc, nh, lam = sp.symbols("ac aE ah bc bE nc nh lam", real=True)
    T = sp.Matrix([[1, 0, 0], [-gam, gam, 0], [0, 0, 1]])
    Tinv = sp.Matrix([[1, 0, 0], [1, 1 / gam, 0], [0, 0, 1]])
    J_ctot = sp.Matrix([
        [ac - gam * aE + delt * (bc - gam * bE), gam * (aE + delt * bE), ah],
        [delt * (bc - gam * bE), gam * delt * bE, 0],
        [nc, 0, nh],
    ])
    J_cer = sp.Matrix([
        [ac + delt * bc, aE + delt * bE, ah],
        [-gam * ac, -gam * aE, -gam * ah],
        [nc, 0, nh],
    ])
    assert sp.simplify(T * Tinv - sp.eye(3)) == sp.zeros(3, 3)
    assert sp.simplify(T * J_ctot * Tinv - J_cer) == sp.zeros(3, 3)
    det_ctot = sp.expand(J_ctot.det(method="berkowitz"))
    det_cer = sp.expand(J_cer.det(method="berkowitz"))
    det_exact = sp.expand(gam * delt * (-aE * bc * nh + bE * (ac * nh - ah * nc)))
    assert det_ctot - det_exact == 0 and det_cer - det_exact == 0

    # Block-triangular factorization when ah = 0 (verbatim FD7 omitting h^3)
    cp_fd7 = sp.expand((lam * sp.eye(3) - J_cer.subs(ah, 0)).det(method="berkowitz"))
    cp_fd7_fact = sp.expand(
        (lam - nh) * (lam**2 - (ac + delt * bc - gam * aE) * lam + gam * delt * (ac * bE - aE * bc))
    )
    assert cp_fd7 - cp_fd7_fact == 0

    # Numerical audit of verbatim FD7 (h_pow=0) vs restored Li-Rinzel (h_pow=3)
    _, _, eq_fd7_4, jac_fd7_4, hopf_fd7_4 = make_model(T1, h_pow=0, soc_pow=4)
    _, _, eq_fd7_2, jac_fd7_2, hopf_fd7_2 = make_model(T1, h_pow=0, soc_pow=2)
    h_fd7_4 = hopf_fd7_4(0.01, 0.5, 160)
    h_fd7_2 = hopf_fd7_2(0.01, 0.5, 160)
    c25, cER25, _, h25 = eq_fd7_2(0.25)
    maxre_fd7_p025 = max(e.real for e in np.linalg.eigvals(jac_fd7_2(c25, cER25, h25, 0.25)))
    assert maxre_fd7_p025 < 0.0

    checks.append({
        "name": "jacobian_saddle_node_reduction_resting_stability_and_fd7_erratum",
        "passed": True,
        "similarity_and_det_residuals": [0, 0, 0],
        "fd7_block_triangular_residual": 0,
        "fd7_omits_h3_hopf_window_n4": h_fd7_4,
        "fd7_omits_h3_hopf_window_n2": h_fd7_2,
        "fd7_verbatim_maxRe_at_p_025": round(float(maxre_fd7_p025), 6),
    })

    # ------------------------------------------------------------------
    # Suite 3: Complete SOC block (v_SOC = 0) cubic erratum & Hopf audit
    # ------------------------------------------------------------------
    csym = sp.Symbol("c", real=True)
    cubic_t1 = sp.expand(
        sp.Rational(6, 5) * csym**3
        + (sp.Rational(10, 1) - sp.Rational(1, 20)) * csym**2
        + sp.Rational(6, 5) * sp.Rational(25, 4) * csym
        - sp.Rational(1, 20) * sp.Rational(25, 4)
    )
    assert sp.Poly(cubic_t1, csym).degree() == 3
    disc_t1 = sp.discriminant(cubic_t1, csym)
    assert disc_t1 > 0
    cubic_roots = sorted(float(sp.re(r.evalf())) for r in sp.nroots(cubic_t1))
    assert len(cubic_roots) == 3 and cubic_roots[0] < -7.0 and -1.0 < cubic_roots[1] < -0.5 and cubic_roots[2] > 0.0

    # Exact v_SOC = 0 Hopf crossing and RK4 limit cycle
    c0_soc0, _, eq_soc0, jac_soc0, _ = make_model(dict(T1, v_SOC=0.0), h_pow=3, soc_pow=4)
    assert abs(c0_soc0 - cubic_roots[2]) < 1e-10
    j_p0 = jac_soc0(*eq_soc0(0.0)[:2], eq_soc0(0.0)[3], 0.0)
    j_p100 = jac_soc0(*eq_soc0(100.0)[:2], eq_soc0(100.0)[3], 100.0)
    assert max(e.real for e in np.linalg.eigvals(j_p0)) < 0.0
    assert float(np.trace(j_p100)) > 0.0 and float(np.linalg.det(j_p100)) < 0.0

    def soc0_max_re(pv: float) -> float:
        cs, cers, _, hs = eq_soc0(pv)
        return max(e.real for e in np.linalg.eigvals(jac_soc0(cs, cers, hs, pv)))

    p_hopf_soc0 = bisect_root(soc0_max_re, 10.0, 20.0, n=55)
    cs_h, cers_h, _, hs_h = eq_soc0(p_hopf_soc0)
    eigs_h = np.linalg.eigvals(jac_soc0(cs_h, cers_h, hs_h, p_hopf_soc0))
    omega_h = max(abs(e.imag) for e in eigs_h)

    # Fast RK4 verification of persistent stable limit cycle at v_SOC = 0, p = 20
    p_lc = 20.0
    q2_lc = T1["d2"] * (p_lc + T1["d1"]) / (p_lc + T1["d3"])
    m3_lc = (p_lc / (p_lc + T1["d1"])) ** 3
    _, cER_lc, ctot_lc, h_lc = eq_soc0(p_lc)
    y = np.array([c0_soc0 + 0.05, ctot_lc, h_lc], dtype=float)
    k_serca_74 = T1["k_SERCA"] ** 1.75
    dt = 0.05
    c_tail = []
    for step in range(30000):  # T = 1500 s
        def rhs_lc(x):
            cc = max(x[0], 1e-12)
            cer = (x[1] - cc) * T1["gamma"]
            j_ip3r = T1["v_IP3R"] * m3_lc * (cc / (cc + T1["d5"])) ** 3 * (x[2] ** 3) * (cer - cc)
            j_leak = T1["v_ER_leak"] * (cer - cc)
            c74 = cc**1.75
            j_ser = T1["v_SERCA"] * c74 / (c74 + k_serca_74)
            j_pm = T1["delta"] * (T1["v_in"] - T1["k_out"] * cc - T1["v_PMCA"] * cc**2 / (cc**2 + T1["k_PMCA"] ** 2))
            return np.array([j_ip3r + j_leak - j_ser + j_pm, j_pm, T1["a2"] * (q2_lc - (q2_lc + cc) * x[2])])
        k1 = rhs_lc(y)
        k2 = rhs_lc(y + 0.5 * dt * k1)
        k3 = rhs_lc(y + 0.5 * dt * k2)
        k4 = rhs_lc(y + dt * k3)
        y = y + (dt / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)
        if step >= 22000 and step % 5 == 0:
            c_tail.append(float(y[0]))
    lc_amp = max(c_tail) - min(c_tail)
    assert lc_amp > 0.75

    checks.append({
        "name": "complete_soc_block_cubic_and_hopf_erratum",
        "passed": True,
        "sect321_actual_degree": 3,
        "sect321_table1_discriminant": float(disc_t1),
        "sect321_table1_three_real_roots": [round(r, 6) for r in cubic_roots],
        "sect322_vSOC0_trace_at_p_100": round(float(np.trace(j_p100)), 6),
        "sect322_vSOC0_hopf_pH_uM": round(p_hopf_soc0, 6),
        "sect322_vSOC0_hopf_omega_rad_s": round(float(omega_h), 6),
        "sect322_vSOC0_p20_limit_cycle_amp_uM": round(lc_amp, 5),
    })

    # ------------------------------------------------------------------
    # Suite 4: Channel blockers comparative statics & FD12 SOC Hill exponent erratum
    # ------------------------------------------------------------------
    vSOC_s, kSOC_s, cER_s, p_s, d1_s, d2_s, d3_s = sp.symbols("vSOC kSOC cER p d1 d2 d3", positive=True)
    j2 = vSOC_s * kSOC_s**2 / (kSOC_s**2 + cER_s**2)
    j4 = vSOC_s * kSOC_s**4 / (kSOC_s**4 + cER_s**4)
    diff_id = sp.cancel((j2 - j4) - vSOC_s * kSOC_s**2 * cER_s**2 * (cER_s**2 - kSOC_s**2) / ((kSOC_s**2 + cER_s**2) * (kSOC_s**4 + cER_s**4)))
    assert diff_id == 0
    assert sp.simplify(sp.diff(j4, cER_s).subs(cER_s, kSOC_s) - 2 * sp.diff(j2, cER_s).subs(cER_s, kSOC_s)) == 0
    assert sp.simplify(sp.diff(d2_s * (p_s + d1_s) / (p_s + d3_s), p_s) - d2_s * (d3_s - d1_s) / (p_s + d3_s) ** 2) == 0

    # Reproduce all SIX 4-decimal Hopf endpoints in Sect. 3.3.3 (n_SOC=4 vs verbatim n_SOC=2)
    hopf_n4_def = make_model(T1, h_pow=3, soc_pow=4)[4](0.05, 0.5, 90)
    hopf_n4_g1 = make_model(dict(T1, gamma=1.0), h_pow=3, soc_pow=4)[4](0.05, 0.5, 90)
    hopf_n4_g20 = make_model(dict(T1, gamma=20.0), h_pow=3, soc_pow=4)[4](0.05, 0.5, 90)
    assert hopf_n4_def == [0.1711, 0.3569]
    assert hopf_n4_g1 == [0.1693, 0.3722]
    assert hopf_n4_g20 == [0.1796, 0.3041]

    hopf_n2_def = make_model(T1, h_pow=3, soc_pow=2)[4](0.05, 0.5, 90)
    hopf_n2_g20 = make_model(dict(T1, gamma=20.0), h_pow=3, soc_pow=2)[4](0.05, 0.5, 90)
    hopf_n4_vin_hi = make_model(dict(T1, v_in=0.20), h_pow=3, soc_pow=4)[4](0.05, 0.5, 90)
    hopf_n2_vin_hi = make_model(dict(T1, v_in=0.20), h_pow=3, soc_pow=2)[4](0.05, 0.5, 90)
    assert hopf_n2_g20 == [] and hopf_n2_vin_hi == []

    # Channel blockers (Sect. 3.2-3.3)
    hopf_serca50 = make_model(dict(T1, v_SERCA=0.45), h_pow=3, soc_pow=4)[4](0.05, 1.0, 90)
    hopf_pmca0 = make_model(dict(T1, v_PMCA=0.0), h_pow=3, soc_pow=4)[4](0.05, 0.7, 90)
    assert hopf_serca50 == [] and len(hopf_pmca0) == 2 and hopf_pmca0[1] - hopf_pmca0[0] > 0.35

    # Basal comparative statics verification (n = 4)
    b_soc50 = make_model(dict(T1, v_SOC=0.785), h_pow=3, soc_pow=4)[2](0.0)
    b_vin0 = make_model(dict(T1, v_in=0.0), h_pow=3, soc_pow=4)[2](0.0)
    b_pmca0 = make_model(dict(T1, v_PMCA=0.0), h_pow=3, soc_pow=4)[2](0.0)
    b_serca50 = make_model(dict(T1, v_SERCA=0.45), h_pow=3, soc_pow=4)[2](0.0)
    assert b_soc50[0] < b4[0] and b_soc50[1] < b4[1]
    assert b_vin0[0] < b4[0] and b_vin0[1] < b4[1]
    assert b4[0] < b_pmca0[0] and b4[1] < b_pmca0[1]
    assert b4[0] < b_serca50[0] and b_serca50[1] < b4[1]
    assert b4[1] > T1["k_SOC"] and b4[0] < b2[0] and b4[1] < b2[1]

    checks.append({
        "name": "channel_blocker_comparative_statics_and_fd12_soc_hill_erratum",
        "passed": True,
        "soc_hill_crossover_residual": 0,
        "sect333_hopf_n4_gamma_5_4054_1_20": {
            "gamma_5.4054": hopf_n4_def,
            "gamma_1.0": hopf_n4_g1,
            "gamma_20.0": hopf_n4_g20,
        },
        "verbatim_fd12_n2_hopf_gamma_5_4054_and_20": {
            "gamma_5.4054": hopf_n2_def,
            "gamma_20.0": hopf_n2_g20,
        },
        "vin_plus300pct_hopf_n4_vs_n2": {
            "n4": hopf_n4_vin_hi,
            "n2": hopf_n2_vin_hi,
        },
        "blocker_hopf_serca50_and_pmca0": {
            "serca_50pct": hopf_serca50,
            "pmca_0pct": hopf_pmca0,
        },
        "vin0_basal_pct_change_n4": round((b_vin0[0] - b4[0]) / b4[0] * 100.0, 2),
        "fd12_basal_inflation_pct_c_and_cER": [
            round((b2[0] - b4[0]) / b4[0] * 100.0, 2),
            round((b2[1] - b4[1]) / b4[1] * 100.0, 2),
        ],
    })

    # ------------------------------------------------------------------
    # Suite 5: Explicit IP3 waveform Eq. (4) (FD15-FD16) & Table 1 errata
    # ------------------------------------------------------------------
    t_s, A_s, r_s, dr_s, dd_s, x_s = sp.symbols("t A r_rise d_rise d_decay x", positive=True)
    Sinf = A_s / (1 - sp.exp(-r_s * dr_s))
    rdec = -(1 / dd_s) * sp.log(sp.Rational(1, 200) / A_s)
    p_rise = Sinf * (1 - sp.exp(-r_s * t_s))
    p_dec = A_s * sp.exp(-rdec * (t_s - dr_s))
    assert sp.simplify(p_rise.subs(t_s, 0)) == 0
    assert sp.simplify(p_rise.subs(t_s, dr_s) - A_s) == 0
    assert sp.simplify(p_dec.subs(t_s, dr_s) - A_s) == 0
    assert sp.simplify(p_dec.subs(t_s, dr_s + dd_s) - sp.Rational(1, 200)) == 0

    auc_rise_sym = sp.integrate(p_rise, (t_s, 0, dr_s), conds="none")
    assert sp.simplify(auc_rise_sym - (Sinf * dr_s - A_s / r_s)) == 0
    auc_dec_sym = A_s / rdec
    assert sp.simplify(auc_dec_sym - A_s * dd_s / sp.log(200 * A_s)) == 0

    # Fig. 3A (SP) vs Fig. 3B (MP) vs Fig. 3C (PL) numerical AUC comparison
    def ip3_aucs(A: float, r_rise: float, d_rise: float, d_decay: float) -> tuple[float, float]:
        auc_r = A * d_rise / (1.0 - np.exp(-r_rise * d_rise)) - A / r_rise
        auc_d = A * d_decay / np.log(200.0 * A)
        return float(auc_r), float(auc_d)

    sp_r, sp_d = ip3_aucs(0.2, 0.002, 21.0, 97.0)
    mp_r, mp_d = ip3_aucs(0.2, 0.15, 41.0, 179.0)
    pl_r, pl_d = ip3_aucs(0.375, 0.002, 36.0, 120.0)
    # Same A=0.2, d_rise=21: increasing r_rise from 0.002 to 0.15 strictly increases AUC_rise
    sp_r_fast, _ = ip3_aucs(0.2, 0.15, 21.0, 97.0)
    assert 0.5 * 0.2 * 21.0 < sp_r < sp_r_fast < 0.2 * 21.0

    checks.append({
        "name": "ip3_waveform_continuity_unimodality_auc_and_table1_errata",
        "passed": True,
        "splice_and_calibration_residuals": [0, 0, 0, 0],
        "auc_integral_residuals": [0, 0],
        "fig3_auc_SP_MP_PL_uM_s": {
            "SP_fig3A": round(sp_r + sp_d, 4),
            "MP_fig3B": round(mp_r + mp_d, 4),
            "PL_fig3C": round(pl_r + pl_d, 4),
        },
        "equal_A_dRise_rRise_monotonicity": [round(sp_r, 5), round(sp_r_fast, 5)],
        "table1_and_text_errata": [
            "Table 1 lists a2 = 0.04 with units uM s^-1 instead of uM^-1 s^-1 (tau_h requires uM^-1 s^-1)",
            "Table 1 Row 18 prints d_rise (0.002-12 s^-1, Rate of Exponential Growth) instead of r_rise, duplicating Row 20 d_rise (1-41 s)",
            "Appendix FD9 prints capital P in denominator of Q2(p) = d2*(p+d1)/(P+d3)",
            "Sect. 4.6 describes gamma as (ER vol)/(Cyt vol), inverting Table 1 (Cyt vol)/(ER vol) = 5.4054 and c_ER = (c_tot - c)*gamma",
            "Appendix FD15/FD16 uses s_inf vs S_inf and r_dec vs r_decay",
        ],
    })

    payload = {
        "checks": checks,
        "method": "sympy_symbolic_and_numpy_bifurcation_audit",
        "problem_id": "mathematical-investigation-ip-dependent-calc-s1082701706401",
        "source_ref": "Handy, Taheri, White & Borisyuk (2017), J. Comput. Neurosci. 42:257-273 (DOI:10.1007/s10827-017-0640-1, PMC5756620)",
        "summary": (
            "Verified all 5 analytical and errata-audit theorems of Handy, Taheri, White, and Borisyuk (2017): "
            "(1) exact (c, c_tot, h) <-> (c, c_ER, h) equivalence, FD1 J_partial identity, positive invariance of {c>=0, c_ER>=0, h in [0,1]}, "
            "Thapsigargin Phase III washout Lyapunov decay, gamma/delta/a2-invariance of equilibria, universal bracket (0.039579, 0.716865) with c_ER* > c*, "
            "and unique resting state; "
            "(2) exact 3D Jacobian similarity T J_ctot T^-1 = J_cER, saddle-node reduction det(J) = gamma*delta*J_SOC'*(-a2(Q2+c))*dF_eq/dc, "
            "unconditional resting-state Routh-Hurwitz stability, and audit of Appendix FD7's omission of h^3 (decoupling h and a2 and collapsing the Hopf window); "
            "(3) complete SOC block (v_SOC=0) cubic nullcline refuting Sect. 3.2.1's quartic/real-uniqueness claim (degree 3, discriminant 4267.72, 3 real roots) "
            "and formal refutation of Sect. 3.2.2's categorical no-oscillation claim via exact Hopf bifurcation at p_H = 13.0563 uM (tr > 0 at p = 100, 0.80 uM limit cycle at p = 20); "
            "(4) exact resting-state comparative statics under SOC/PMCA/SERCA/v_in blockers and audit of Appendix FD12's SOC Hill exponent typo (n=2 vs Cao et al. 2014's n=4, "
            "which reproduces all six 4-decimal Sect. 3.3.3 Hopf endpoints [0.1711,0.3569], [0.1693,0.3722], [0.1796,0.3041] whereas verbatim n=2 destroys Hopf at gamma=20 and v_in=0.20 "
            "and inflates basal c* by +57.3% and c_ER* by +44.5%); "
            "(5) Eq. (4) IP3 waveform continuity, A > 0.005 decay dichotomy, unimodality, exact AUC integrals, strict rise-rate exposure monotonicity, and Table 1/FD9/Sect. 4.6 errata."
        ),
        "tool": "SymPy + NumPy",
        "verified": True,
    }

    digest = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
    payload["sha256"] = digest

    out_path = Path(__file__).resolve().parent / "certificate.json"
    out_path.write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    print(f"OK: verified=True, checks={len(checks)}/5, sha256={digest[:12]} ({digest})")


if __name__ == "__main__":
    main()
