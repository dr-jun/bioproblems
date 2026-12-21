#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Vascularized Organoid-on-Chip Microfluidic Fluid Dynamics
Problem ID: microfluidic-platform-integrating-functional-41467024457104
Source: Quintard C et al. (2024), A microfluidic platform integrating functional vascularized
        organoids-on-chip, Nature Communications 15 (PMC10873332, DOI 10.1038/s41467-024-45710-4).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    Q, A, A1, A2 = sp.symbols("Q A A1 A2", positive=True)
    dP, mu, L, R, R1, R2, r = sp.symbols("dP mu L R R1 R2 r", positive=True)
    RA, RB, Qtot, qA = sp.symbols("RA RB Qtot qA", positive=True)

    # 1. Continuity equation Q = A * v_bar, inverse-area scaling & Poiseuille flux integration
    vbar = Q / A
    assert sp.simplify(A * vbar - Q) == 0
    assert sp.simplify((Q / A1) / (Q / A2) - A2 / A1) == 0
    dv_dA = sp.diff(vbar, A)
    assert sp.simplify(dv_dA + Q / A**2) == 0
    assert sp.simplify(A * dv_dA / vbar + 1) == 0

    v_r = dP / (4 * mu * L) * (R**2 - r**2)
    Q_int = sp.integrate(2 * sp.pi * r * v_r, (r, 0, R))
    R_hyd = 8 * mu * L / (sp.pi * R**4)
    assert sp.simplify(Q_int - dP / R_hyd) == 0
    vbar_poiseuille = sp.simplify(Q_int / (sp.pi * R**2))
    assert sp.simplify(v_r.subs(r, 0) / vbar_poiseuille - 2) == 0

    # Published COC square microchannels: 400x400 um^2 (mesenchymal) vs 800x800 um^2 (BVO)
    A_mes = sp.Integer(400) * sp.Integer(400)
    A_bvo = sp.Integer(800) * sp.Integer(800)
    channel_vel_ratio = sp.Rational(A_bvo, A_mes)
    assert channel_vel_ratio == 4
    # Published microbead perfusion flow rates Q+ = 10 uL/min vs Q- = 0.1 uL/min
    flow_ratio_qplus_qminus = sp.Rational(10, 1) / sp.Rational(1, 10)
    assert flow_ratio_qplus_qminus == 100

    # 2. Hagen-Poiseuille wall shear rate gamma_dot_w = 4*v_bar/R = 4*Q/(pi*R^3) & 25-2000 s^-1 regime
    gamma_from_v = 4 * vbar_poiseuille / R
    gamma_from_Q = 4 * Q_int / (sp.pi * R**3)
    gamma_from_grad = -sp.diff(v_r, r).subs(r, R)
    assert sp.simplify(gamma_from_v - gamma_from_Q) == 0
    assert sp.simplify(gamma_from_grad - gamma_from_Q) == 0
    tau_w = sp.simplify(mu * gamma_from_Q)
    assert sp.simplify(tau_w - dP * R / (2 * L)) == 0

    gamma_Q = 4 * Q / (sp.pi * R**3)
    dgamma_dR = sp.diff(gamma_Q, R)
    assert sp.simplify(R * dgamma_dR / gamma_Q + 3) == 0

    # Published velocity bounds [100, 7500] um/s at representative radius R = 15 um
    R_rep = sp.Integer(15)
    gamma_min_rep = sp.Rational(4 * 100, R_rep)
    gamma_max_rep = sp.Rational(4 * 7500, R_rep)
    gamma_qminus_mean = sp.Rational(4 * 502, R_rep)
    assert gamma_min_rep == sp.Rational(80, 3)
    assert sp.Integer(25) <= gamma_min_rep <= sp.Integer(2000)
    assert gamma_max_rep == sp.Integer(2000)
    assert round(float(gamma_min_rep)) == 27
    assert round(float(gamma_qminus_mean)) == 134

    # 3. Quartic hydraulic resistance R_hyd = 8*mu*L/(pi*R^4) & BVO (8 um) vs HUVEC (37 um) contrast
    dRhyd_dR = sp.diff(R_hyd, R)
    assert sp.simplify(R * dRhyd_dR / R_hyd + 4) == 0
    Rhyd_ratio_sym = sp.simplify(R_hyd.subs(R, R1) / R_hyd.subs(R, R2))
    assert sp.simplify(Rhyd_ratio_sym - (R2 / R1) ** 4) == 0

    R_bvo_cap = sp.Rational(8, 2)
    R_huvec = sp.Rational(37, 2)
    bvo_huvec_res_ratio = (R_huvec / R_bvo_cap) ** 4
    assert bvo_huvec_res_ratio == sp.Rational(1874161, 4096)
    bvo_parallel_flow_frac = sp.Rational(1, 1) / (1 + bvo_huvec_res_ratio)
    assert bvo_parallel_flow_frac == sp.Rational(4096, 1878257)

    # 4. Parallel two-path hydrodynamic trap flow-splitting Q_A / Q_B = R_B / R_A
    QA_sym, QB_sym = sp.symbols("QA_sym QB_sym", real=True)
    sol = sp.solve([QA_sym + QB_sym - Qtot, RA * QA_sym - RB * QB_sym], [QA_sym, QB_sym], dict=True)
    assert len(sol) == 1
    QA_sol = sp.simplify(sol[0][QA_sym])
    QB_sol = sp.simplify(sol[0][QB_sym])
    assert sp.simplify(QA_sol - RB * Qtot / (RA + RB)) == 0
    assert sp.simplify(QB_sol - RA * Qtot / (RA + RB)) == 0
    assert sp.simplify(QA_sol / QB_sol - RB / RA) == 0

    Req = RA * RB / (RA + RB)
    assert sp.simplify(1 / Req - (1 / RA + 1 / RB)) == 0
    assert sp.simplify(RA * QA_sol - Req * Qtot) == 0
    dQA_dRA = sp.diff(QA_sol, RA)
    assert sp.simplify(dQA_dRA + RB * Qtot / (RA + RB) ** 2) == 0

    # Concrete trapping witness: R_A = 1 < R_B = 3 at Q+ = 10 uL/min
    QA_ex = QA_sol.subs({RA: 1, RB: 3, Qtot: 10})
    QB_ex = QB_sol.subs({RA: 1, RB: 3, Qtot: 10})
    assert QA_ex == sp.Rational(15, 2)
    assert QB_ex == sp.Rational(5, 2)
    assert sp.simplify(QA_ex / QB_ex) == 3

    # 5. Helmholtz-Thomson minimum viscous power dissipation principle
    P_visc = RA * qA**2 + RB * (Qtot - qA) ** 2
    P_decomp = sp.expand(P_visc - (Req * Qtot**2 + (RA + RB) * (qA - QA_sol) ** 2))
    assert sp.simplify(P_decomp) == 0
    qA_crit = sp.solve(sp.diff(P_visc, qA), qA)
    assert len(qA_crit) == 1 and sp.simplify(qA_crit[0] - QA_sol) == 0
    assert sp.simplify(sp.diff(P_visc, qA, 2) - 2 * (RA + RB)) == 0

    # Extended audit
    u,v,q,x,y,f=sp.symbols('u v q x y f',positive=True)
    s=sp.cancel(u*v/(u+v))
    assert sp.cancel(sp.diff(s,u)-(v/(u+v))**2)==0
    assert sp.cancel(q*v/(u+v)*u-s*q)==0
    r=sp.symbols('r',positive=True)
    assert sp.simplify(sp.diff((r-f)**(-4),f)-4*(r-f)**(-5))==0
    assert sp.cancel((x*y/(x+y))*(1/x+1/y))==1
    assert sp.simplify(sp.diff(q**2*s,q)-2*q*s)==0

    payload = {
        "problem_id": "microfluidic-platform-integrating-functional-41467024457104",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {'name': 'Parallel stage and series sensitivity', 'ok': True},
            {'name': 'Fourth-power film response and power', 'ok': True},

            {
                "name": "continuity_inverse_area_and_poiseuille_flux",
                "area_elasticity": -1,
                "centerline_to_mean_ratio": 2,
                "coc_channel_velocity_ratio_400_vs_800": int(channel_vel_ratio),
                "qplus_to_qminus_ratio": int(flow_ratio_qplus_qminus),
                "ok": True,
            },
            {
                "name": "hagen_poiseuille_wall_shear_and_regime",
                "shear_radius_elasticity": -3,
                "rep_radius_um": int(R_rep),
                "gamma_min_s_inv": str(gamma_min_rep),
                "gamma_max_s_inv": int(gamma_max_rep),
                "gamma_qminus_mean_s_inv": str(gamma_qminus_mean),
                "ok": True,
            },
            {
                "name": "quartic_hydraulic_resistance_bvo_vs_huvec",
                "resistance_radius_elasticity": -4,
                "bvo_diameter_um": 8,
                "huvec_diameter_um": 37,
                "bvo_to_huvec_resistance_ratio": str(bvo_huvec_res_ratio),
                "bvo_parallel_flow_fraction": str(bvo_parallel_flow_frac),
                "ok": True,
            },
            {
                "name": "parallel_hydrodynamic_trap_flow_splitting",
                "split_ratio_identity": "Q_A / Q_B = R_B / R_A",
                "witness_QA_uL_per_min": str(QA_ex),
                "witness_QB_uL_per_min": str(QB_ex),
                "witness_split_ratio": 3,
                "ok": True,
            },
            {
                "name": "helmholtz_thomson_minimum_viscous_dissipation",
                "excess_dissipation_residual": 0,
                "second_derivative": "2*(RA + RB)",
                "unique_minimizer_matches_poiseuille_split": True,
                "ok": True,
            },
        ],
    }
    raw = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()

    out = Path(__file__).parent / "certificate.json"
    out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"OK {payload['problem_id']} sha256={payload['sha256'][:16]}")


if __name__ == "__main__":
    main()
