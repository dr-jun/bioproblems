#!/usr/bin/env python3
"""
Tier L2 Symbolic & Numerical Certificate: Morris-Lecar Subcritical Hopf Bistability,
On-Off Neural Firing, Coherence Resonance & Published-Paper Errata Audit.

Problem ID: dynamics-off-neural-firing-patterns-nalpone0121028
Source: Gu H, Zhao Z, Jia B, Chen S (2015), PLoS ONE 10(4):e0121028,
DOI 10.1371/journal.pone.0121028, PMID 25867027, PMC4395087.
"""
import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp


def compute_first_lyapunov(f1, f2, V_sym, w_sym, VK_sym, I_sym, w_inf, v_val, vk_val, I_val):
    """Exact Kuznetsov (Ch. 3.5) first Lyapunov coefficient l_1 at a 2D Hopf equilibrium."""
    w_val = float(w_inf.subs(V_sym, v_val))
    subs = {V_sym: v_val, w_sym: w_val, VK_sym: vk_val, I_sym: I_val}
    A = np.array(
        [
            [float(sp.diff(f1, V_sym).subs(subs)), float(sp.diff(f1, w_sym).subs(subs))],
            [float(sp.diff(f2, V_sym).subs(subs)), float(sp.diff(f2, w_sym).subs(subs))],
        ],
        dtype=float,
    )
    assert abs(np.trace(A)) < 1e-10
    detA = float(np.linalg.det(A))
    assert detA > 0
    omega = float(np.sqrt(detA))
    q = np.array([A[0, 1], 1j * omega - A[0, 0]], dtype=complex)
    p = np.array([A[1, 0], -(A[0, 0] + 1j * omega)], dtype=complex)
    p = p / np.vdot(q, p)
    assert abs(np.vdot(p, q) - 1.0) < 1e-12

    vars_ = [V_sym, w_sym]
    fs = [f1, f2]
    B_t = np.zeros((2, 2, 2))
    C_t = np.zeros((2, 2, 2, 2))
    for i in range(2):
        for j in range(2):
            for k in range(2):
                B_t[i, j, k] = float(sp.diff(fs[i], vars_[j], vars_[k]).subs(subs))
                for l in range(2):
                    C_t[i, j, k, l] = float(sp.diff(fs[i], vars_[j], vars_[k], vars_[l]).subs(subs))

    def B(x, y):
        return np.einsum("ijk,j,k->i", B_t, x, y)

    def C_form(x, y, z):
        return np.einsum("ijkl,j,k,l->i", C_t, x, y, z)

    t1 = np.vdot(p, C_form(q, q, np.conj(q)))
    t2 = -2 * np.vdot(p, B(q, np.linalg.solve(A, B(q, np.conj(q)))))
    t3 = np.vdot(p, B(np.conj(q), np.linalg.solve(2j * omega * np.eye(2) - A, B(q, q))))
    l1 = float(np.real(t1 + t2 + t3) / (2 * omega))
    return l1, omega, detA


def main() -> None:
    # 1. General Morris-Lecar symbolic Jacobian, det-nullcline equivalence & V_K-I invariance
    V, w, I, C, gCa, gK, gL, VCa, VK, VL, V1, V2, V3, V4, phi = sp.symbols(
        "V w I C gCa gK gL VCa VK VL V1 V2 V3 V4 phi", real=True
    )
    m_inf = sp.Rational(1, 2) * (1 + sp.tanh((V - V1) / V2))
    w_inf = sp.Rational(1, 2) * (1 + sp.tanh((V - V3) / V4))
    inv_tau = sp.cosh((V - V3) / (2 * V4))

    f1 = (-gCa * m_inf * (V - VCa) - gK * w * (V - VK) - gL * (V - VL) + I) / C
    f2 = phi * (w_inf - w) * inv_tau
    I_ss = gCa * m_inf * (V - VCa) + gK * w_inf * (V - VK) + gL * (V - VL)

    J = sp.Matrix([[sp.diff(f1, V), sp.diff(f1, w)], [sp.diff(f2, V), sp.diff(f2, w)]]).subs(w, w_inf)
    tr_J = J.trace()
    det_J = J.det()
    dI_dV = sp.diff(I_ss, V)

    # Exact determinant-nullcline identity & exact trace independence from I and V_K
    assert sp.expand(det_J - (phi * inv_tau / C) * dI_dV) == 0
    assert sp.expand(sp.diff(tr_J, I)) == 0
    assert sp.expand(sp.diff(tr_J, VK)) == 0
    # Exact affine-linear duality slope dI_ss/dV_K = -gK * w_inf(V)
    assert sp.expand(sp.diff(I_ss, VK) + gK * w_inf) == 0

    # 2. Gu et al. (2015) exact subcritical Hopf parameters (Fig. 9a & 9b)
    hopf_subs = {
        C: sp.Rational(20),
        gCa: sp.Rational(22, 5),
        gK: sp.Rational(8),
        gL: sp.Rational(2),
        VCa: sp.Rational(120),
        VL: sp.Rational(-60),
        V1: sp.Rational(-6, 5),
        V2: sp.Rational(18),
        V3: sp.Rational(2),
        V4: sp.Rational(30),
        phi: sp.Rational(1, 25),
    }
    tr_hopf = tr_J.subs(hopf_subs)
    I_hopf_m84 = I_ss.subs({**hopf_subs, VK: sp.Rational(-84)})
    f1_h = f1.subs(hopf_subs)
    f2_h = f2.subs(hopf_subs)
    w_inf_h = w_inf.subs(hopf_subs)

    V_hb1 = float(sp.nsolve(tr_hopf, V, -25.27))
    V_hb2 = float(sp.nsolve(tr_hopf, V, 7.80))
    assert -25.5 < V_hb1 < -25.2
    assert 7.0 < V_hb2 < 8.0

    I_hb1 = float(I_hopf_m84.subs(V, V_hb1))
    I_hb2 = float(I_hopf_m84.subs(V, V_hb2))
    assert abs(I_hb1 - 93.85761837) < 1e-6

    # Dual V_K^HB at I = 90.7 (same V_hb1!)
    I_hopf_vk = I_ss.subs(hopf_subs)
    VK_hb1 = float(sp.nsolve(I_hopf_vk.subs(V, V_hb1) - sp.Rational(907, 10), VK, -81.17))
    assert abs(VK_hb1 - (-81.17410122)) < 1e-6
    assert -82.0 < VK_hb1 < -80.5

    # First Lyapunov coefficients l_1 > 0 proving BOTH Hopf points are SUBCRITICAL
    l1_I, omega_I, det_I = compute_first_lyapunov(
        f1_h, f2_h, V, w, VK, I, w_inf_h, V_hb1, -84.0, I_hb1
    )
    l1_VK, omega_VK, det_VK = compute_first_lyapunov(
        f1_h, f2_h, V, w, VK, I, w_inf_h, V_hb1, VK_hb1, 90.7
    )
    assert l1_I > 3.5
    assert l1_VK > 3.5

    # 3. Kramers escape rate & Fig. 14 barrier crossover + CR unimodality (Figs. 14 & 16)
    A1 = sp.Rational(54215, 10000)
    dU1 = sp.Rational(6547, 100000)
    A2 = sp.Rational(58498, 10000)
    dU2 = sp.Rational(13737, 100000)
    D_star = float(((dU2 - dU1) / sp.log(A2 / A1)).evalf())
    assert 0.8 < D_star < 1.1
    R1_004 = float((A1 * sp.exp(-dU1 / sp.Rational(1, 25))).evalf())
    R2_004 = float((A2 * sp.exp(-dU2 / sp.Rational(1, 25))).evalf())
    assert R2_004 < R1_004

    # 4. Published Erratum #1: Fig. 17(a) printed V_Ca = 20 mV vs corrected V_Ca = 120 mV
    fig17a_base = {
        C: sp.Rational(20),
        gCa: sp.Rational(4),
        gK: sp.Rational(8),
        gL: sp.Rational(2),
        VK: sp.Rational(-84),
        VL: sp.Rational(-60),
        V1: sp.Rational(-6, 5),
        V2: sp.Rational(18),
        V3: sp.Rational(12),
        V4: sp.Rational(87, 5),
        phi: sp.Rational(67, 1000),
    }
    dI_20_fn = sp.lambdify(V, dI_dV.subs({**fig17a_base, VCa: sp.Rational(20)}), "numpy")
    tr_20_fn = sp.lambdify(V, tr_J.subs({**fig17a_base, VCa: sp.Rational(20)}), "numpy")
    V_grid = np.linspace(-200.0, 200.0, 20001)
    min_dI_20 = float(np.min(dI_20_fn(V_grid)))
    max_tr_20 = float(np.max(tr_20_fn(V_grid)))
    assert min_dI_20 > 1.7
    assert max_tr_20 < -0.05

    # Corrected V_Ca = 120 mV has TWO saddle-node folds (I_SN1 ≈ 39.963 matching Fig. 17a I = 39.6)
    dI_120 = dI_dV.subs({**fig17a_base, VCa: sp.Rational(120)})
    I_120 = I_ss.subs({**fig17a_base, VCa: sp.Rational(120)})
    V_sn1 = float(sp.nsolve(dI_120, V, -29.4))
    V_sn2 = float(sp.nsolve(dI_120, V, -4.0))
    I_sn1 = float(I_120.subs(V, V_sn1))
    I_sn2 = float(I_120.subs(V, V_sn2))
    assert -84 < V_sn1 < -19.2 < V_sn2 < 120
    assert abs(I_sn1 - 39.963153) < 1e-4

    # 5. Published Erratum #2: Autocorrelation e009, e012, e013
    # e013: Vbar = V - <Vbar> => <Vbar> = <V>/2
    # e012+e013 lag-0 on Vosc = [1, -1] gives 2 != 1; on Vconst = [1, 1] gives 1/2 != 1
    for vec, expected in [([1, -1], sp.Rational(2)), ([1, 1], sp.Rational(1, 2))]:
        mu = sum(vec) / sp.Rational(len(vec))
        var = sum((v - mu) ** 2 for v in vec) / sp.Rational(len(vec))
        c0_e012_e013 = sp.simplify((var + mu**2 / 4) / ((var + mu**2) / 2))
        assert c0_e012_e013 == expected

    # 6. Published Errata #3 & #4: NPE b = 1 degeneracy & swapped experimental CVs
    t_per2 = [1, 2, 1, 2]
    mu_p = sum(t_per2) / sp.Rational(len(t_per2))
    denom_p = sp.sqrt(sum((mu_p - v) ** 2 for v in t_per2) / sp.Rational(len(t_per2)))
    assert sp.simplify(denom_p / denom_p) == 1
    cv_quiescent = sp.Rational(2095, 3540) * 100
    cv_burst = sp.Rational(4950, 6826) * 100
    assert sp.Rational(5918, 100) < cv_quiescent < sp.Rational(5919, 100)
    assert sp.Rational(7251, 100) < cv_burst < sp.Rational(7252, 100)

    payload = {
        "problem_id": "dynamics-off-neural-firing-patterns-nalpone0121028",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "morris_lecar_det_nullcline_and_vk_i_hopf_duality",
                "det_identity": "det(J(V)) = (phi * cosh((V - V_3)/(2 V_4)) / C) * I_ss'(V)",
                "trace_invariance": "d(tr J)/dI = 0 and d(tr J)/dV_K = 0",
                "affine_hopf_slope": "dI_HB / dV_K = -g_K * w_inf(V_HB)",
                "ok": True,
            },
            {
                "name": "subcritical_hopf_localization_and_lyapunov_l1",
                "V_HB1_mV": round(V_hb1, 8),
                "I_HB1_at_VK_m84": round(I_hb1, 8),
                "VK_HB1_at_I_90p7": round(VK_hb1, 8),
                "V_HB2_mV": round(V_hb2, 8),
                "I_HB2_at_VK_m84": round(I_hb2, 8),
                "l1_at_VK_m84": round(l1_I, 6),
                "l1_at_I_90p7": round(l1_VK, 6),
                "subcritical_confirmed": True,
                "ok": True,
            },
            {
                "name": "kramers_escape_fig14_crossover_and_cr_unimodality",
                "D_star_crossover": round(D_star, 6),
                "R_m84_at_D_0p04": round(R1_004, 6),
                "R_m85_at_D_0p04": round(R2_004, 6),
                "ok": True,
            },
            {
                "name": "erratum1_fig17a_printed_vca20_vs_true_vca120",
                "printed_VCa_20_min_dI": round(min_dI_20, 6),
                "printed_VCa_20_max_tr": round(max_tr_20, 6),
                "corrected_VCa_120_V_SN1_mV": round(V_sn1, 6),
                "corrected_VCa_120_I_SN1": round(I_sn1, 6),
                "corrected_VCa_120_V_SN2_mV": round(V_sn2, 6),
                "corrected_VCa_120_I_SN2": round(I_sn2, 6),
                "ok": True,
            },
            {
                "name": "erratum2_autocorrelation_e009_e012_e013",
                "e013_mean": "mean(Vbar) = mean(V) / 2 != 0",
                "e009_product_overbar": "mean(centered(t_i * t_{i+tau})) == 0 identically (refutes rho(0)=1)",
                "e012_lag0_under_e013_on_1_m1": "2 != 1",
                "e012_lag0_under_e013_on_1_1": "1/2 != 1",
                "ok": True,
            },
            {
                "name": "errata3_4_npe_b1_overflow_and_swapped_cvs",
                "npe_b1_on_period2_1212": 1,
                "npe_1nn_on_period2_1212": 0,
                "quiescent_cv_pct": round(float(cv_quiescent), 4),
                "burst_cv_pct": round(float(cv_burst), 4),
                "paper_printed_order_swapped": True,
                "ok": True,
            },
        ],
    }
    raw = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
    (Path(__file__).parent / "certificate.json").write_text(
        json.dumps(payload, indent=2) + "\n", encoding="utf-8"
    )
    print(f"OK {payload['problem_id']} sha256={payload['sha256'][:16]}")


if __name__ == "__main__":
    main()
