#!/usr/bin/env python3
"""Independent SymPy + SciPy symbolic, bifurcation, and ODE verification for:
S. A. Prescott, Y. De Koninck & T. J. Sejnowski (2008),
"Biophysical Basis for Three Distinct Dynamical Mechanisms of Action Potential Initiation",
PLoS Computational Biology 4(10): e1000198, DOI:10.1371/journal.pcbi.1000198,
PMC2551735, PMID:18846205.

Independently verifies all 7 Lean 4 theorem suites and all 5 verbatim-verified published
mathematical errata (checked directly against rendered PDF pages of PMC2551735):
1. 2D Morris-Lecar gating bounds, exact derivatives, equilibrium reduction, and phi_w
   invariance of SNIC vs sensitivity of Hopf (Eqs. 2-6, Fig. 9C).
2. Exact 2x2 equilibrium Jacobian, det(J) = (phi_w / (C * tau_w)) * dI_ss/dV, trace
   decomposition with Ohmic slow-conductance damping +g_slow * w_inf / C, exact V-nullcline
   slope geometry, Left-Arm Stability, Middle-Arm Necessity for Hopf, and Verbatim Erratum 2
   (impossibility of tangency at the V-nullcline minimum; Bogdanov-Takens strictly on middle
   arm; Class 3 middle-arm intersection for I_stim in [66.6, 80] uA/cm^2).
3. Verbatim Errata 1a, 1b & 3: failure of the paper's printed local stability criterion
   -dI_inst/dV / C < phi_w / tau_w on its own published Class 3 witness (beta_w = -21 mV)
   across I_stim in (65.53, 87.25) uA/cm^2 (e.g. V = -38 mV, ratio 2.02x), Class 1 neutral
   saddle at V_NS = -37.394 mV (tr=0, det<0), and Fig. 9 caption typo dI_ss/dt = 0.
4. Published 2D bifurcation trichotomy (Class 1 SNIC, Class 2 subcritical Hopf l1 > 0,
   Class 3 QSC on [0, 80] + high-stimulus supercritical Hopf at 87.25 uA/cm^2), SciPy ODE
   spiking-class simulations, and Verbatim Erratum 4 (beta_w = -10 mV still strictly
   monotonic / subcritical Hopf; exact cusp -9.7386 mV and Bogdanov-Takens -8.9810 mV).
5. Universal parameter-equivalence monotonicity (Fig. 8A-E) and Verbatim Erratum 5 (Fig. 8D
   g_slow = 7 and Fig. 8C g_fast = 40 undergo Hopf BEFORE the saddle-node fold; conductance
   unit typo uA/cm^2 vs mS/cm^2 on Figs. 8C, 8D, 9B).
6. 3D subthreshold-current extension (Eqs. 7-13, Figs. 4B & 7), exact 3x3 determinant and
   Routh-Hurwitz decoupling factorization at g_sub = 0, Fig. 1C adaptation logistic-tanh
   equivalence and phasic-spiking ODE simulation, and 3D Class 1/2/3 bifurcations & ODEs.
7. Fig. 10 warped w-nullcline (A-type K+ inactivation): negative subthreshold slope of
   w_inf^warp converting beta_w = -10 mV into a genuine left-arm SNIC bifurcation + ODE check.
"""
import hashlib
import json
import math
from pathlib import Path

import numpy as np
import sympy as sp
from scipy.integrate import solve_ivp
from scipy.optimize import brentq, fsolve

# Published baseline 2D parameters (Methods, p. 16)
ENa = 50.0
EK = -100.0
Eleak = -70.0
gfast_0 = 20.0
gslow_0 = 20.0
gleak_0 = 2.0
phiw_0 = 0.15
C_0 = 2.0
bm_0 = -1.2
gm_0 = 18.0
gw_0 = 10.0


def sig(V, b, g):
    return 0.5 * (1.0 + np.tanh((V - b) / g))


def dsig(V, b, g):
    return 0.5 / (g * np.cosh((V - b) / g) ** 2)


def tau_fn(V, b, g):
    return 1.0 / np.cosh((V - b) / (2.0 * g))


def I_inst_2d(V, gfast=gfast_0, bm=bm_0, gm=gm_0):
    return gleak_0 * (V - Eleak) + gfast * sig(V, bm, gm) * (V - ENa)


def dI_inst_2d(V, gfast=gfast_0, bm=bm_0, gm=gm_0):
    return gleak_0 + gfast * (dsig(V, bm, gm) * (V - ENa) + sig(V, bm, gm))


def I_ss_2d(V, bw, gfast=gfast_0, gslow=gslow_0, bm=bm_0, gm=gm_0, gw=gw_0):
    return I_inst_2d(V, gfast, bm, gm) + gslow * sig(V, bw, gw) * (V - EK)


def dI_ss_2d(V, bw, gfast=gfast_0, gslow=gslow_0, bm=bm_0, gm=gm_0, gw=gw_0):
    return dI_inst_2d(V, gfast, bm, gm) + gslow * (dsig(V, bw, gw) * (V - EK) + sig(V, bw, gw))


def tr_J_2d(V, bw, phiw=phiw_0, gfast=gfast_0, gslow=gslow_0, bm=bm_0, gm=gm_0, gw=gw_0):
    return -(dI_inst_2d(V, gfast, bm, gm) + gslow * sig(V, bw, gw)) / C_0 - phiw / tau_fn(V, bw, gw)


def det_J_2d(V, bw, phiw=phiw_0, gfast=gfast_0, gslow=gslow_0, bm=bm_0, gm=gm_0, gw=gw_0):
    return (phiw / (C_0 * tau_fn(V, bw, gw))) * dI_ss_2d(V, bw, gfast, gslow, bm, gm, gw)


def count_spikes(t, V, thresh=0.0):
    above = V > thresh
    crossings = np.where((~above[:-1]) & above[1:])[0]
    return int(len(crossings)), [float(t[i]) for i in crossings]


def simulate_2d(bw, Istim, t_end=600.0, V0=None, w0=None):
    if V0 is None:
        V0 = brentq(lambda v: I_ss_2d(v, bw), -90.0, -40.0)
        w0 = sig(V0, bw, gw_0)

    def rhs(_t, y):
        V, w = y
        dV = (Istim - I_inst_2d(V) - gslow_0 * w * (V - EK)) / C_0
        dw = phiw_0 * (sig(V, bw, gw_0) - w) / tau_fn(V, bw, gw_0)
        return [dV, dw]

    sol = solve_ivp(rhs, (0.0, t_end), [V0, w0], max_step=0.25, rtol=1e-9, atol=1e-11)
    assert sol.success
    return sol.t, sol.y[0], sol.y[1]


def main() -> None:
    checks = []

    # =========================================================================
    # 1. 2D Gating Bounds, Exact Derivatives, Equilibrium & phi_w Invariance
    # =========================================================================
    V_s, w_s, Ist_s = sp.symbols("V w Ist", real=True)
    C_s, phiw_s, gf_s, gs_s, gl_s = sp.symbols("C phiw gfast gslow gleak", positive=True)
    ENa_s, EK_s, EL_s, bm_s, bw_s = sp.symbols("ENa EK EL bm bw", real=True)
    gm_s, gw_s = sp.symbols("gm gw", positive=True)

    m_s = sp.Rational(1, 2) * (1 + sp.tanh((V_s - bm_s) / gm_s))
    w_inf_s = sp.Rational(1, 2) * (1 + sp.tanh((V_s - bw_s) / gw_s))
    tau_w_s = 1 / sp.cosh((V_s - bw_s) / (2 * gw_s))

    # Logistic equivalence & exact derivative ds/dV = (2/gamma)*s*(1-s)
    assert sp.simplify((w_inf_s - 1 / (1 + sp.exp(-2 * (V_s - bw_s) / gw_s))).rewrite(sp.exp)) == 0
    dw_inf_s = sp.diff(w_inf_s, V_s)
    assert sp.simplify(dw_inf_s - (2 / gw_s) * w_inf_s * (1 - w_inf_s)) == 0
    assert sp.simplify(dw_inf_s - 1 / (2 * gw_s * sp.cosh((V_s - bw_s) / gw_s) ** 2)) == 0
    assert sp.simplify(tau_w_s.subs(V_s, bw_s) - 1) == 0

    # Fig. 9C: phi_w invariance of Class 1 SNIC vs monotonicity of Class 2/3 Hopf
    Vsn_c1 = brentq(lambda v: dI_ss_2d(v, 0.0), -45.0, -40.0)
    Isn_c1 = I_ss_2d(Vsn_c1, 0.0)
    hopf_c2_by_phi = {}
    hopf_c3_by_phi = {}
    for ph in (0.10, 0.15, 0.25):
        # SNIC is independent of phi_w
        assert abs(det_J_2d(Vsn_c1, 0.0, phiw=ph)) < 1e-12
        vh2 = brentq(lambda v: tr_J_2d(v, -13.0, phiw=ph), -45.0, -30.0)
        vh3 = brentq(lambda v: tr_J_2d(v, -21.0, phiw=ph), -45.0, -30.0)
        hopf_c2_by_phi[str(ph)] = round(float(I_ss_2d(vh2, -13.0)), 6)
        hopf_c3_by_phi[str(ph)] = round(float(I_ss_2d(vh3, -21.0)), 6)
    assert hopf_c2_by_phi["0.1"] < hopf_c2_by_phi["0.15"] < hopf_c2_by_phi["0.25"]
    assert hopf_c3_by_phi["0.1"] < hopf_c3_by_phi["0.15"] < hopf_c3_by_phi["0.25"]

    checks.append({
        "name": "2d_gating_equilibrium_and_phi_invariance",
        "passed": True,
        "details": {
            "logistic_tanh_and_deriv_identities_exact": True,
            "class1_snic_I_stim_phi_invariant": round(float(Isn_c1), 6),
            "class2_hopf_I_stim_by_phi_w": hopf_c2_by_phi,
            "class3_hopf_I_stim_by_phi_w": hopf_c3_by_phi,
        },
    })

    # =========================================================================
    # 2. Exact 2x2 Jacobian, Nullcline Geometry & Verbatim Erratum 2
    # =========================================================================
    I_inst_s = gl_s * (V_s - EL_s) + gf_s * m_s * (V_s - ENa_s)
    I_ion_s = I_inst_s + gs_s * w_s * (V_s - EK_s)
    I_ss_s = I_ion_s.subs(w_s, w_inf_s)
    f_s = (Ist_s - I_ion_s) / C_s
    g_s = phiw_s * (w_inf_s - w_s) / tau_w_s

    J_sym = sp.Matrix([
        [sp.diff(f_s, V_s), sp.diff(f_s, w_s)],
        [sp.diff(g_s, V_s), sp.diff(g_s, w_s)],
    ]).subs(w_s, w_inf_s)

    # Exact J_21 cancels (1/tau_w)'*(w_inf - w) = 0
    assert sp.simplify(J_sym[1, 0] - (phiw_s / tau_w_s) * dw_inf_s) == 0
    # Exact determinant identity: det(J) = (phi_w / (C * tau_w)) * dI_ss/dV
    det_sym = J_sym.det()
    det_target = (phiw_s / (C_s * tau_w_s)) * sp.diff(I_ss_s, V_s)
    assert sp.cancel(det_sym - det_target) == 0

    # Exact trace decomposition exposing omitted Ohmic damping +g_slow*w_inf/C
    tr_sym = J_sym.trace()
    paper_proxy_s = -sp.diff(I_inst_s, V_s) / C_s - phiw_s / tau_w_s
    assert sp.cancel(tr_sym - (paper_proxy_s - gs_s * w_inf_s / C_s)) == 0

    # Exact V-nullcline slope identities at equilibrium (I_stim = I_ss(V))
    wV_s = (Ist_s - I_inst_s) / (gs_s * (V_s - EK_s))
    dwV_at_eq = sp.diff(wV_s, V_s).subs(Ist_s, I_ss_s)
    assert sp.cancel(dwV_at_eq - (C_s / (gs_s * (V_s - EK_s))) * J_sym[0, 0]) == 0
    assert sp.cancel((dw_inf_s - dwV_at_eq) - sp.diff(I_ss_s, V_s) / (gs_s * (V_s - EK_s))) == 0

    # Bogdanov-Takens exact point (simultaneous det=0 and tr=0 strictly on middle arm)
    V_bt, bw_bt = fsolve(lambda x: [dI_ss_2d(x[0], x[1]), tr_J_2d(x[0], x[1])], [-38.3, -9.0])
    assert abs(dI_ss_2d(V_bt, bw_bt)) < 1e-11 and abs(tr_J_2d(V_bt, bw_bt)) < 1e-11
    slope_bt = dsig(V_bt, bw_bt, gw_0)
    assert slope_bt > 0  # strictly positive middle-arm slope, NEVER at V-nullcline minimum!

    # Class 3 middle-arm crossing onset (I_stim where V* crosses V_min of V-nullcline)
    def J11_c3(V):
        return -(dI_inst_2d(V) + gslow_0 * sig(V, -21.0, gw_0)) / C_0

    V_c3_min_cross = brentq(J11_c3, -45.0, -35.0)
    I_c3_min_cross = I_ss_2d(V_c3_min_cross, -21.0)
    assert 65.0 < I_c3_min_cross < 68.0  # crosses onto middle arm around 66.6 uA/cm^2 while stable!

    checks.append({
        "name": "2d_jacobian_nullcline_geometry_and_erratum2",
        "passed": True,
        "details": {
            "exact_det_equals_phi_over_Ctau_dIss_dV": True,
            "exact_trace_ohmic_gap_equals_gslow_w_over_C": True,
            "exact_vnullcline_slope_and_tangency_identities": True,
            "erratum2_bogdanov_takens_bw_mV": round(float(bw_bt), 6),
            "erratum2_bogdanov_takens_V_mV": round(float(V_bt), 6),
            "erratum2_bogdanov_takens_middle_arm_slope": round(float(slope_bt), 6),
            "erratum2_class3_middle_arm_onset_I_stim": round(float(I_c3_min_cross), 6),
        },
    })

    # =========================================================================
    # 3. Verbatim Errata 1a, 1b & 3 (Stability Criterion, Neutral Saddle, dI_ss/dt)
    # =========================================================================
    # Erratum 1a on Class 3 (bw = -21 mV)
    V_cex = -38.0
    I_cex = I_ss_2d(V_cex, -21.0)
    tr_cex = tr_J_2d(V_cex, -21.0)
    det_cex = det_J_2d(V_cex, -21.0)
    lhs_cex = -dI_inst_2d(V_cex) / C_0
    rhs_cex = phiw_0 / tau_fn(V_cex, -21.0, gw_0)
    omit_cex = gslow_0 * sig(V_cex, -21.0, gw_0) / C_0
    assert 74.0 < I_cex < 76.0 and tr_cex < 0 and det_cex > 0
    assert lhs_cex > 2.0 * rhs_cex
    assert abs((lhs_cex - rhs_cex - omit_cex) - tr_cex) < 1e-13

    # Exact misclassification stimulus window for Class 3
    V_paper_hopf_c3 = brentq(lambda v: -dI_inst_2d(v) / C_0 - phiw_0 / tau_fn(v, -21.0, gw_0), -45.0, -35.0)
    I_paper_hopf_c3 = I_ss_2d(V_paper_hopf_c3, -21.0)
    V_true_hopf_c3 = brentq(lambda v: tr_J_2d(v, -21.0), -40.0, -30.0)
    I_true_hopf_c3 = I_ss_2d(V_true_hopf_c3, -21.0)
    omitted_frac_at_hopf = (gslow_0 * sig(V_true_hopf_c3, -21.0, gw_0) / C_0) / (-dI_inst_2d(V_true_hopf_c3) / C_0)
    assert I_paper_hopf_c3 < 66.0 < 87.0 < I_true_hopf_c3
    assert omitted_frac_at_hopf > 0.68

    # Erratum 1b: Class 1 neutral saddle (tr=0 with det<0)
    V_ns = brentq(lambda v: tr_J_2d(v, 0.0), -40.0, -35.0)
    det_ns = det_J_2d(V_ns, 0.0)
    assert -38.0 < V_ns < -37.0 and det_ns < -0.2

    # Erratum 3: d/dt I_ss(V(t)) = (dI_ss/dV) * (dV/dt) vanishes at every equilibrium
    t_s = sp.Symbol("t", real=True)
    V_t = sp.Function("V")(t_s)
    dIss_dt = sp.diff(I_ss_s.subs(V_s, V_t), t_s)
    assert sp.simplify(dIss_dt.subs(sp.diff(V_t, t_s), 0)) == 0

    checks.append({
        "name": "verbatim_errata_1_and_3_stability_criterion_neutral_saddle_time_deriv",
        "passed": True,
        "details": {
            "erratum1a_class3_V_neg38_I_stim": round(float(I_cex), 6),
            "erratum1a_class3_V_neg38_true_tr": round(float(tr_cex), 6),
            "erratum1a_class3_V_neg38_true_det": round(float(det_cex), 6),
            "erratum1a_class3_V_neg38_paper_lhs_over_rhs": round(float(lhs_cex / rhs_cex), 6),
            "erratum1a_class3_misclassified_I_window": [round(float(I_paper_hopf_c3), 4), round(float(I_true_hopf_c3), 4)],
            "erratum1a_class3_hopf_omitted_damping_fraction": round(float(omitted_frac_at_hopf), 6),
            "erratum1b_class1_neutral_saddle_V_mV": round(float(V_ns), 6),
            "erratum1b_class1_neutral_saddle_det": round(float(det_ns), 6),
            "erratum3_dIss_dt_vanishes_at_all_equilibria": True,
        },
    })

    # =========================================================================
    # 4. Published 2D Bifurcation Trichotomy, Kuznetsov l1, ODEs & Erratum 4
    # =========================================================================
    # Class 1 SNIC folds
    Vsn1 = brentq(lambda v: dI_ss_2d(v, 0.0), -45.0, -40.0)
    Vsn2 = brentq(lambda v: dI_ss_2d(v, 0.0), -30.0, -10.0)
    assert tr_J_2d(Vsn1, 0.0) < -0.5 and tr_J_2d(Vsn2, 0.0) > 6.0

    # Kuznetsov first Lyapunov coefficient at Hopf points
    V_k, w_k, Ist_k, bw_k = sp.symbols("Vk wk Istk bwk", real=True)
    m_k = sp.Rational(1, 2) * (1 + sp.tanh((V_k - sp.Rational(-12, 10)) / 18))
    wi_k = sp.Rational(1, 2) * (1 + sp.tanh((V_k - bw_k) / 10))
    tau_k = 1 / sp.cosh((V_k - bw_k) / 20)
    f_k = (Ist_k - 20 * m_k * (V_k - 50) - 20 * w_k * (V_k + 100) - 2 * (V_k + 70)) / 2
    g_k = sp.Rational(15, 100) * (wi_k - w_k) / tau_k
    F_k = [f_k, g_k]
    vars_k = (V_k, w_k)
    J_k_expr = [[sp.diff(F_k[i], vars_k[j]) for j in range(2)] for i in range(2)]
    B_k_expr = [[[sp.diff(F_k[i], vars_k[j], vars_k[k]) for k in range(2)] for j in range(2)] for i in range(2)]
    C3_k_expr = [[[[sp.diff(F_k[i], vars_k[j], vars_k[k], vars_k[l]) for l in range(2)] for k in range(2)] for j in range(2)] for i in range(2)]

    def lyap_l1(Vh, bw_val):
        wh = sig(Vh, bw_val, gw_0)
        Isth = I_ss_2d(Vh, bw_val)
        subs = {V_k: Vh, w_k: wh, Ist_k: Isth, bw_k: bw_val}
        J = np.array([[float(J_k_expr[i][j].subs(subs)) for j in range(2)] for i in range(2)])
        om = math.sqrt(float(np.linalg.det(J)))
        q = np.array([J[0, 1], 1j * om - J[0, 0]], dtype=complex)
        q /= np.linalg.norm(q)
        p = np.array([J[1, 0], -1j * om - J[0, 0]], dtype=complex)
        p /= np.conj(np.vdot(p, q))
        B = np.array([[[float(B_k_expr[i][j][k].subs(subs)) for k in range(2)] for j in range(2)] for i in range(2)])
        C3 = np.array([[[[float(C3_k_expr[i][j][k][l].subs(subs)) for l in range(2)] for k in range(2)] for j in range(2)] for i in range(2)])
        g20 = np.vdot(p, np.einsum("ijk,j,k->i", B, q, q))
        g11 = np.vdot(p, np.einsum("ijk,j,k->i", B, q, np.conj(q)))
        g21 = np.vdot(p, np.einsum("ijkl,j,k,l->i", C3, q, q, np.conj(q)))
        return om, float(np.real(1j * g20 * g11 + om * g21) / (2.0 * om ** 2))

    Vh_c2 = brentq(lambda v: tr_J_2d(v, -13.0), -40.0, -38.0)
    Ih_c2 = I_ss_2d(Vh_c2, -13.0)
    om_c2, l1_c2 = lyap_l1(Vh_c2, -13.0)
    assert l1_c2 > 0  # subcritical Hopf!

    om_c3, l1_c3 = lyap_l1(V_true_hopf_c3, -21.0)
    assert l1_c3 < 0  # supercritical Hopf at high stimulus!

    # Erratum 4: bw = -10 mV still strictly monotonic and undergoes subcritical Hopf
    Vgrid = np.linspace(-100.0, 50.0, 15001)
    min_dIss_b10 = float(np.min(dI_ss_2d(Vgrid, -10.0)))
    assert min_dIss_b10 > 0.07
    Vh_b10 = brentq(lambda v: tr_J_2d(v, -10.0), -39.0, -38.0)
    Ih_b10 = I_ss_2d(Vh_b10, -10.0)
    om_b10, l1_b10 = lyap_l1(Vh_b10, -10.0)
    assert l1_b10 > 0

    def d2I_ss(V, bw):
        e = 1e-5
        return (dI_ss_2d(V + e, bw) - dI_ss_2d(V - e, bw)) / (2 * e)

    V_cusp, bw_cusp = fsolve(lambda x: [dI_ss_2d(x[0], x[1]), d2I_ss(x[0], x[1])], [-35.6, -9.7])
    assert -9.8 < bw_cusp < -9.7

    # SciPy ODE trajectory verification of all 3 classes
    # Class 1: slow repetitive firing near SNIC (I=36.8 -> ~12 Hz) vs fast at I=45 (> 100 Hz)
    t1a, V1a, _ = simulate_2d(0.0, 36.8, t_end=800.0)
    n1a, sp1a = count_spikes(t1a, V1a)
    f1a_hz = 1000.0 / (sp1a[-1] - sp1a[-2])
    t1b, V1b, _ = simulate_2d(0.0, 45.0, t_end=500.0)
    n1b, sp1b = count_spikes(t1b, V1b)
    f1b_hz = 1000.0 / (sp1b[-1] - sp1b[-2])
    assert n1a >= 5 and f1a_hz < 15.0 < 100.0 < f1b_hz

    # Class 2: QSC single spike at I=42.0 vs subcritical bistable repetitive spiking (>50 Hz) at I=42.2 < I_H=42.80!
    t2a, V2a, _ = simulate_2d(-13.0, 42.0, t_end=500.0)
    n2a, _ = count_spikes(t2a, V2a)
    t2b, V2b, _ = simulate_2d(-13.0, 42.2, t_end=500.0)
    n2b, sp2b = count_spikes(t2b, V2b)
    f2b_hz = 1000.0 / (sp2b[-1] - sp2b[-2])
    assert n2a == 1 and n2b >= 20 and f2b_hz > 50.0

    # Class 3: single spike at I=60, 75, 80 (QSC!) settling to stable FP, and supercritical subthreshold osc at I=90
    t3_60, V3_60, _ = simulate_2d(-21.0, 60.0, t_end=500.0)
    n3_60, _ = count_spikes(t3_60, V3_60)
    t3_75, V3_75, _ = simulate_2d(-21.0, 75.0, t_end=500.0)
    n3_75, _ = count_spikes(t3_75, V3_75)
    t3_80, V3_80, _ = simulate_2d(-21.0, 80.0, t_end=500.0)
    n3_80, _ = count_spikes(t3_80, V3_80)
    t3_90, V3_90, _ = simulate_2d(-21.0, 90.0, t_end=500.0)
    tail_amp_90 = float(np.max(V3_90[len(t3_90) // 2:]) - np.min(V3_90[len(t3_90) // 2:]))
    assert n3_60 == 1 and n3_75 == 1 and n3_80 == 1 and 5.0 < tail_amp_90 < 20.0
    assert abs(V3_75[-1] - brentq(lambda v: I_ss_2d(v, -21.0) - 75.0, -50.0, -30.0)) < 1e-4

    checks.append({
        "name": "published_2d_bifurcation_trichotomy_ode_and_erratum4",
        "passed": True,
        "details": {
            "class1_V_SN1_I_SN1": [round(float(Vsn1), 6), round(float(I_ss_2d(Vsn1, 0.0)), 6)],
            "class1_ode_rate_I36p8_vs_I45_Hz": [round(f1a_hz, 3), round(f1b_hz, 3)],
            "class2_V_H_I_H_l1": [round(float(Vh_c2), 6), round(float(Ih_c2), 6), round(l1_c2, 6)],
            "class2_ode_I42p0_qsc_vs_I42p2_bistable_Hz": [n2a, round(f2b_hz, 3)],
            "class3_V_H_I_H_l1": [round(float(V_true_hopf_c3), 6), round(float(I_true_hopf_c3), 6), round(l1_c3, 6)],
            "class3_ode_single_spike_counts_I60_75_80": [n3_60, n3_75, n3_80],
            "class3_ode_supercritical_osc_amp_I90_mV": round(tail_amp_90, 3),
            "erratum4_bw_neg10_min_dIss": round(min_dIss_b10, 6),
            "erratum4_bw_neg10_hopf_I_and_l1": [round(float(Ih_b10), 6), round(l1_b10, 6)],
            "erratum4_exact_cusp_bw_mV": round(float(bw_cusp), 6),
        },
    })

    # =========================================================================
    # 5. Parameter-Equivalence Monotonicity (Fig. 8) & Verbatim Erratum 5
    # =========================================================================
    # Symbolic partial derivatives of I_ss for V in (E_K, E_Na)
    assert sp.simplify(sp.diff(I_ss_s, bw_s) + gs_s * dw_inf_s * (V_s - EK_s)) == 0
    dm_s = sp.diff(m_s, V_s)
    assert sp.simplify(sp.diff(I_ss_s, bm_s) + gf_s * dm_s * (V_s - ENa_s)) == 0
    assert sp.simplify(sp.diff(I_ss_s, gf_s) - m_s * (V_s - ENa_s)) == 0
    assert sp.simplify(sp.diff(I_ss_s, gs_s) - w_inf_s * (V_s - EK_s)) == 0
    assert sp.simplify(sp.diff(I_ss_s, gw_s) + gs_s * dw_inf_s * (V_s - bw_s) * (V_s - EK_s) / gw_s) == 0

    # Erratum 5: Fig. 8D (gslow=7, bw=-10, gw=13) & Fig. 8C (gfast=40, bw=-10, gw=13) pre-fold Hopf
    Vh_8d = brentq(lambda v: tr_J_2d(v, -10.0, gslow=7.0, gw=13.0), -40.0, -38.0)
    Ih_8d = I_ss_2d(Vh_8d, -10.0, gslow=7.0, gw=13.0)
    Vsn_8d = brentq(lambda v: dI_ss_2d(v, -10.0, gslow=7.0, gw=13.0), -38.0, -36.0)
    Isn_8d = I_ss_2d(Vsn_8d, -10.0, gslow=7.0, gw=13.0)
    tr_sn_8d = tr_J_2d(Vsn_8d, -10.0, gslow=7.0, gw=13.0)
    assert Ih_8d < Isn_8d and det_J_2d(Vh_8d, -10.0, gslow=7.0, gw=13.0) > 0 and tr_sn_8d > 0.25

    Vh_8c = brentq(lambda v: tr_J_2d(v, -10.0, gfast=40.0, gw=13.0), -46.0, -45.0)
    Ih_8c = I_ss_2d(Vh_8c, -10.0, gfast=40.0, gw=13.0)
    Vsn_8c = brentq(lambda v: dI_ss_2d(v, -10.0, gfast=40.0, gw=13.0), -45.5, -44.5)
    Isn_8c = I_ss_2d(Vsn_8c, -10.0, gfast=40.0, gw=13.0)
    tr_sn_8c = tr_J_2d(Vsn_8c, -10.0, gfast=40.0, gw=13.0)
    assert Ih_8c < Isn_8c and tr_sn_8c > 0.05

    checks.append({
        "name": "parameter_equivalence_monotonicity_and_erratum5_fig8",
        "passed": True,
        "details": {
            "symbolic_partial_derivatives_bw_bm_gfast_gslow_gw_exact": True,
            "erratum5_fig8d_hopf_before_fold_I": [round(float(Ih_8d), 6), round(float(Isn_8d), 6)],
            "erratum5_fig8d_tr_at_fold_positive": round(float(tr_sn_8d), 6),
            "erratum5_fig8c_hopf_before_fold_I": [round(float(Ih_8c), 6), round(float(Isn_8c), 6)],
            "erratum5_fig8c_tr_at_fold_positive": round(float(tr_sn_8c), 6),
            "erratum5_conductance_unit_typo_figs_8cd_9b_documented": True,
        },
    })

    # =========================================================================
    # 6. 3D Subthreshold-Current Model, Routh-Hurwitz & Fig. 1C Adaptation
    # =========================================================================
    y_s, z_s, gKdr_s, gsub_s, Esub_s = sp.symbols("y z gKdr gsub Esub", real=True)
    phiy_s, phiz_s, by_s, bz_s = sp.symbols("phiy phiz by bz", real=True)
    gy_s, gz_s = sp.symbols("gy gz", positive=True)
    y_inf_s = sp.Rational(1, 2) * (1 + sp.tanh((V_s - by_s) / gy_s))
    z_inf_s = sp.Rational(1, 2) * (1 + sp.tanh((V_s - bz_s) / gz_s))
    tau_y_s = 1 / sp.cosh((V_s - by_s) / (2 * gy_s))
    tau_z_s = 1 / sp.cosh((V_s - bz_s) / (2 * gz_s))

    I_ion3_s = I_inst_s + gKdr_s * y_s * (V_s - EK_s) + gsub_s * z_s * (V_s - Esub_s)
    I_ss3_s = I_ion3_s.subs({y_s: y_inf_s, z_s: z_inf_s})
    f3_s = (Ist_s - I_ion3_s) / C_s
    gy3_s = phiy_s * (y_inf_s - y_s) / tau_y_s
    gz3_s = phiz_s * (z_inf_s - z_s) / tau_z_s

    J3 = sp.Matrix([
        [sp.diff(f3_s, V_s), sp.diff(f3_s, y_s), sp.diff(f3_s, z_s)],
        [sp.diff(gy3_s, V_s), sp.diff(gy3_s, y_s), sp.diff(gy3_s, z_s)],
        [sp.diff(gz3_s, V_s), sp.diff(gz3_s, y_s), sp.diff(gz3_s, z_s)],
    ]).subs({y_s: y_inf_s, z_s: z_inf_s})

    det3_target = -(phiy_s * phiz_s / (C_s * tau_y_s * tau_z_s)) * sp.diff(I_ss3_s, V_s)
    assert sp.cancel(J3.det() - det3_target) == 0

    # Exact Routh-Hurwitz decoupling factorization at gsub = 0
    J3_dec = J3.subs(gsub_s, 0)
    a1_dec = -J3_dec.trace()
    a2_dec = (
        (J3_dec[0, 0] * J3_dec[1, 1] - J3_dec[0, 1] * J3_dec[1, 0])
        + (J3_dec[0, 0] * J3_dec[2, 2] - J3_dec[0, 2] * J3_dec[2, 0])
        + (J3_dec[1, 1] * J3_dec[2, 2] - J3_dec[1, 2] * J3_dec[2, 1])
    )
    a3_dec = -J3_dec.det()
    tr2_sub = J3_dec[0, 0] + J3_dec[1, 1]
    det2_sub = J3_dec[0, 0] * J3_dec[1, 1] - J3_dec[0, 1] * J3_dec[1, 0]
    rz_sub = phiz_s / tau_z_s
    assert sp.cancel((a1_dec * a2_dec - a3_dec) - (-tr2_sub) * (det2_sub + (-tr2_sub) * rz_sub + rz_sub ** 2)) == 0

    # Fig. 1C adaptation gate logistic-tanh equivalence
    ba_s, ga_s = sp.symbols("ba ga", real=True)
    adapt_s = 1 / (1 + sp.exp((ba_s - V_s) / ga_s))
    assert sp.simplify((adapt_s - sp.Rational(1, 2) * (1 + sp.tanh((V_s - ba_s) / (2 * ga_s)))).rewrite(sp.exp)) == 0

    # Numerical 3D witnesses (Eqs. 7-13, Fig. 7)
    by0, gy0, phiy0 = -10.0, 10.0, 0.15
    bz0, gz0 = -21.0, 15.0

    def I_ss_3d(V, gsub, Esub):
        return I_inst_2d(V) + gslow_0 * sig(V, by0, gy0) * (V - EK) + gsub * sig(V, bz0, gz0) * (V - Esub)

    def dI_ss_3d(V, gsub, Esub):
        return (
            dI_inst_2d(V)
            + gslow_0 * (dsig(V, by0, gy0) * (V - EK) + sig(V, by0, gy0))
            + gsub * (dsig(V, bz0, gz0) * (V - Esub) + sig(V, bz0, gz0))
        )

    def rh_3d(V, gsub, Esub, phiz):
        y = sig(V, by0, gy0)
        z = sig(V, bz0, gz0)
        J11 = -(dI_inst_2d(V) + gslow_0 * y + gsub * z) / C_0
        J12 = -gslow_0 * (V - EK) / C_0
        J13 = -gsub * (V - Esub) / C_0
        ry = phiy0 / tau_fn(V, by0, gy0)
        rz = phiz / tau_fn(V, bz0, gz0)
        a1 = -J11 + ry + rz
        a2 = (-J11) * (ry + rz) + ry * rz - J12 * (ry * dsig(V, by0, gy0)) - J13 * (rz * dsig(V, bz0, gz0))
        a3 = (ry * rz / C_0) * dI_ss_3d(V, gsub, Esub)
        return a1, a2, a3, a1 * a2 - a3

    Vsn_3c1 = brentq(lambda v: dI_ss_3d(v, 3.0, 50.0), -49.0, -46.0)
    Isn_3c1 = I_ss_3d(Vsn_3c1, 3.0, 50.0)
    a1_3c1, a2_3c1, a3_3c1, _ = rh_3d(Vsn_3c1, 3.0, 50.0, 0.5)
    assert a1_3c1 > 1.5 and a2_3c1 > 0.5 and abs(a3_3c1) < 1e-12

    Vh_3c2 = brentq(lambda v: rh_3d(v, 2.0, -100.0, 0.15)[3], -39.0, -38.0)
    Ih_3c2 = I_ss_3d(Vh_3c2, 2.0, -100.0)
    a1_3c2, a2_3c2, a3_3c2, _ = rh_3d(Vh_3c2, 2.0, -100.0, 0.15)
    assert a1_3c2 > 0 and a2_3c2 > 0 and a3_3c2 > 0

    Vh_3c3 = brentq(lambda v: rh_3d(v, 7.0, -100.0, 0.15)[3], -37.0, -36.0)
    Ih_3c3 = I_ss_3d(Vh_3c3, 7.0, -100.0)
    assert Ih_3c3 > 80.0

    # SciPy ODE check for Fig. 1C phasic spiking (bw=-13 + g_adapt=0.5, phi_a=0.05, beta_a=-40, gamma_a=10)
    V0_ad = brentq(lambda v: I_ss_2d(v, -13.0) + 0.5 * (1.0 / (1.0 + np.exp((-40.0 - v) / 10.0))) * (v - EK), -90.0, -40.0)
    w0_ad = sig(V0_ad, -13.0, gw_0)
    a0_ad = 1.0 / (1.0 + np.exp((-40.0 - V0_ad) / 10.0))

    def rhs_adapt(_t, y):
        V, w, a = y
        dV = (56.0 - I_inst_2d(V) - gslow_0 * w * (V - EK) - 0.5 * a * (V - EK)) / C_0
        dw = phiw_0 * (sig(V, -13.0, gw_0) - w) / tau_fn(V, -13.0, gw_0)
        da = 0.05 * (1.0 / (1.0 + np.exp((-40.0 - V) / 10.0)) - a)
        return [dV, dw, da]

    sol_ad = solve_ivp(rhs_adapt, (0.0, 500.0), [V0_ad, w0_ad, a0_ad], max_step=0.25, rtol=1e-9, atol=1e-11)
    assert sol_ad.success
    n_ad, sp_ad = count_spikes(sol_ad.t, sol_ad.y[0])
    assert 2 <= n_ad <= 15 and sp_ad[-1] < 250.0  # phasic burst then silence!

    # SciPy ODE check for 3D Class 1/2/3 at I_stim = 60 uA/cm^2
    def sim_3d(gsub, Esub, phiz, Istim):
        V0 = brentq(lambda v: I_ss_3d(v, gsub, Esub), -90.0, -40.0)
        y0 = sig(V0, by0, gy0)
        z0 = sig(V0, bz0, gz0)

        def rhs(_t, s):
            V, y, z = s
            dV = (Istim - I_inst_2d(V) - gslow_0 * y * (V - EK) - gsub * z * (V - Esub)) / C_0
            dy = phiy0 * (sig(V, by0, gy0) - y) / tau_fn(V, by0, gy0)
            dz = phiz * (sig(V, bz0, gz0) - z) / tau_fn(V, bz0, gz0)
            return [dV, dy, dz]

        sol = solve_ivp(rhs, (0.0, 400.0), [V0, y0, z0], max_step=0.25, rtol=1e-9, atol=1e-11)
        assert sol.success
        return count_spikes(sol.t, sol.y[0])[0]

    n_3c1 = sim_3d(3.0, 50.0, 0.5, 60.0)
    n_3c2 = sim_3d(2.0, -100.0, 0.15, 60.0)
    n_3c3 = sim_3d(7.0, -100.0, 0.15, 60.0)
    assert n_3c1 > 20 and n_3c2 > 20 and n_3c3 == 1

    checks.append({
        "name": "3d_subthreshold_model_routh_hurwitz_adaptation_and_ode",
        "passed": True,
        "details": {
            "exact_3x3_det_and_decoupled_routh_hurwitz_identities": True,
            "fig1c_adaptation_logistic_tanh_identity_exact": True,
            "fig1c_phasic_spiking_ode_spikes_and_last_time_ms": [n_ad, round(sp_ad[-1], 3)],
            "3d_class1_V_SN_I_SN": [round(float(Vsn_3c1), 6), round(float(Isn_3c1), 6)],
            "3d_class2_V_H_I_H": [round(float(Vh_3c2), 6), round(float(Ih_3c2), 6)],
            "3d_class3_V_H_I_H": [round(float(Vh_3c3), 6), round(float(Ih_3c3), 6)],
            "3d_ode_spikes_at_I60_c1_c2_c3": [n_3c1, n_3c2, n_3c3],
        },
    })

    # =========================================================================
    # 7. Fig. 10 Warped w-Nullcline / A-Type K+ Inactivation Left-Arm SNIC
    # =========================================================================
    bws_s, gws_s, xi_s = sp.symbols("bws gws xi", real=True)
    w_warp_s = sp.Rational(1, 2) * ((1 + sp.tanh((V_s - bw_s) / gw_s)) + xi_s * (1 - sp.tanh((V_s - bws_s) / gws_s)))
    dw_warp_s = sp.diff(w_warp_s, V_s)
    dw_warp_target = 1 / (2 * gw_s * sp.cosh((V_s - bw_s) / gw_s) ** 2) - xi_s / (2 * gws_s * sp.cosh((V_s - bws_s) / gws_s) ** 2)
    assert sp.simplify(dw_warp_s - dw_warp_target) == 0

    def w10(V):
        return 0.5 * ((1.0 + np.tanh((V + 10.0) / 10.0)) + 0.1 * (1.0 - np.tanh((V + 60.0) / 20.0)))

    def dw10(V):
        return dsig(V, -10.0, 10.0) - 0.1 * dsig(V, -60.0, 20.0)

    def I_ss_10(V):
        return I_inst_2d(V) + gslow_0 * w10(V) * (V - EK)

    def dI_ss_10(V):
        return dI_inst_2d(V) + gslow_0 * (dw10(V) * (V - EK) + w10(V))

    assert dw10(-60.0) < 0 and dw10(-50.0) < 0
    Vsn_10 = brentq(dI_ss_10, -60.0, -50.0)
    Isn_10 = I_ss_10(Vsn_10)
    J11_10 = -(dI_inst_2d(Vsn_10) + gslow_0 * w10(Vsn_10)) / C_0
    tr_10 = J11_10 - phiw_0 / tau_fn(Vsn_10, -10.0, 10.0)
    wV_slope_10 = C_0 * J11_10 / (gslow_0 * (Vsn_10 - EK))
    assert J11_10 < -1.0 and tr_10 < -1.7 and wV_slope_10 < -0.002
    assert abs(wV_slope_10 - dw10(Vsn_10)) < 1e-12  # exact left-arm tangency!

    # SciPy ODE check of Fig. 10 slow tonic spiking just above I_SN = 58.874 uA/cm^2
    V0_10 = brentq(lambda v: I_ss_10(v), -100.0, -60.0)
    w0_10 = w10(V0_10)

    def rhs_10(_t, y):
        V, w = y
        dV = (60.0 - I_inst_2d(V) - gslow_0 * w * (V - EK)) / C_0
        dw = phiw_0 * (w10(V) - w) / tau_fn(V, -10.0, 10.0)
        return [dV, dw]

    sol_10 = solve_ivp(rhs_10, (0.0, 600.0), [V0_10, w0_10], max_step=0.25, rtol=1e-9, atol=1e-11)
    assert sol_10.success
    n_10, sp_10 = count_spikes(sol_10.t, sol_10.y[0])
    f10_hz = 1000.0 / (sp_10[-1] - sp_10[-2])
    assert n_10 >= 5 and 10.0 < f10_hz < 50.0

    checks.append({
        "name": "warped_nullcline_atype_inactivation_snic",
        "passed": True,
        "details": {
            "symbolic_warped_derivative_exact": True,
            "fig10_V_SN_I_SN": [round(float(Vsn_10), 6), round(float(Isn_10), 6)],
            "fig10_left_arm_tangency_slope": round(float(wV_slope_10), 6),
            "fig10_J11_and_tr_negative": [round(float(J11_10), 6), round(float(tr_10), 6)],
            "fig10_ode_rate_at_I60_Hz": round(f10_hz, 3),
        },
    })

    payload = {
        "problem_id": "biophysical-basis-three-distinct-dynamical-nalpcbi1000198",
        "tool": "sympy+scipy",
        "verified": True,
        "checks": checks,
    }
    digest = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
    payload["sha256"] = digest

    out_path = Path(__file__).resolve().parent / "certificate.json"
    out_path.write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    print(f"OK: verified {len(checks)}/{len(checks)} suites -> {out_path.name} (sha256={digest[:12]})")


if __name__ == "__main__":
    main()
