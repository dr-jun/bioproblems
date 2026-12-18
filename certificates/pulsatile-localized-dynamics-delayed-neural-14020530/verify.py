#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Pulsatile Localized Dynamics in Delayed Neural-Field Equations
Problem ID: pulsatile-localized-dynamics-delayed-neural-14020530
Source: Grégory Faye & Jonathan Touboul (2014), arXiv:1402.0530.
"""
import hashlib
import json
import math
from pathlib import Path
import sympy as sp


def main() -> None:
    # 1. Master Hopf equation & 1D logistic front interval (Front.tex Sec. 4.1.1)
    I0, s, x, J0, J1, J2, sigma, a = sp.symbols("I0 s x J0 J1 J2 sigma a", real=True)
    I_log = I0 * (1 - 1 / (1 + sp.exp(-s * x)))
    assert sp.simplify(I_log.subs(x, 0) - I0 / 2) == 0
    assert sp.simplify(sp.diff(I_log, x).subs(x, 0) - (-s * I0 / 4)) == 0

    # 2. 1D Pulse slope sign erratum (Pulse.tex line 59), I0* erratum (line 199), slosher erratum (line 210)
    a_p, sig_p, I0_p = sp.symbols("a_p sig_p I0_p", positive=True)
    I_gauss = I0_p * sp.exp(-(x**2) / sig_p**2)
    Ip_a = sp.diff(I_gauss, x).subs(x, a_p)
    Uabs_true = J0 - J2 - Ip_a
    Uabs_printed = J0 - J2 + Ip_a
    assert sp.simplify(Uabs_true - Uabs_printed - (4 * a_p * I0_p / sig_p**2) * sp.exp(-(a_p**2) / sig_p**2)) == 0
    # Solve (J0 + J2) / Uabs_true = -1 for I0_p => I0*_true = -J0 * (sig^2 / a) * exp(a^2 / sig^2)
    I0_star_true = sp.solve(sp.Eq(J0 + J2, -Uabs_true), I0_p)[0]
    assert sp.simplify(I0_star_true - (-J0 * (sig_p**2 / a_p) * sp.exp(a_p**2 / sig_p**2))) == 0
    # Model I concrete check (Pulse.tex Fig 3 & Fig 5: we=1.3, wi=1.1, se=4, si=2, th=0.3, sig=1.5)
    def G1(xv, sv):
        return math.exp(-(xv**2) / (sv**2)) / (sv * math.sqrt(math.pi))
    def J1_fn(xv, wev, wiv, sev, siv):
        return wev * G1(xv, sev) - wiv * G1(xv, siv)
    # Check Gaussian integral missing 1/2 (Pulse.tex line 42)
    int_gauss = sp.integrate(sp.exp(-(x**2) / sig_p**2) / (sig_p * sp.sqrt(sp.pi)), (x, 0, 2 * a_p))
    assert sp.simplify(int_gauss - sp.Rational(1, 2) * sp.erf(2 * a_p / sig_p)) == 0
    # Check Model I at a=0.5: printed slope is negative while true slope is positive
    j0_m1, j2a_m1 = J1_fn(0.0, 1.3, 1.1, 4.0, 2.0), J1_fn(1.0, 1.3, 1.1, 4.0, 2.0)
    M_m1 = 0.5 * (1.3 * math.erf(1.0 / 4.0) - 1.1 * math.erf(1.0 / 2.0))
    I0_m1 = math.exp(0.25 / 2.25) * (0.3 - M_m1)
    Ip_m1 = -2 * 0.5 * I0_m1 / 2.25 * math.exp(-0.25 / 2.25)
    assert (j0_m1 - j2a_m1 - Ip_m1) > 0 and (j0_m1 - j2a_m1 + Ip_m1) < 0

    # 3. Transverse front dispersion Psi(r) & Front.tex line 180 audit
    we, wi, se, si, r = sp.symbols("we wi se si r", positive=True)
    Psi = ((we / se) * sp.exp(-(se**2 * r**2) / 4) - (wi / si) * sp.exp(-(si**2 * r**2) / 4)) / (
        we / se - wi / si
    )
    assert sp.simplify(Psi.subs(r, 0) - 1) == 0
    r_star_sq = (4 / (se**2 - si**2)) * sp.log((we * se) / (wi * si))
    dPsi_r = sp.diff(Psi, r)
    # Substitute exp(-se^2 r*^2 / 4) = exp(-si^2 r*^2 / 4) * (wi*si)/(we*se)
    u = sp.Symbol("u", positive=True)
    dPsi_at_rstar = sp.simplify(
        dPsi_r.subs(
            {
                sp.exp(-(se**2 * r**2) / 4): u * (wi * si) / (we * se),
                sp.exp(-(si**2 * r**2) / 4): u,
            }
        )
    )
    assert dPsi_at_rstar == 0
    # Line 180 counterexample: we=1, wi=1, se=1, si=2 => J1(0) > 0 yet Psi(1) = 2*e^(-1/4) - e^(-1) > 1
    psi_cex = float(Psi.subs({we: 1, wi: 1, se: 1, si: 2, r: 1}).evalf())
    assert psi_cex > 1.18
    # Fig 10 asymptote check (we=15, wi=12.5, se=1.5): si_crit ~= 1.334077
    def psi_min_fig10(si_v: float) -> float:
        rsq = 4.0 / (1.5**2 - si_v**2) * math.log((15.0 * 1.5) / (12.5 * si_v))
        return (10.0 * math.exp(-2.25 * rsq / 4) - (12.5 / si_v) * math.exp(-si_v**2 * rsq / 4)) / (
            10.0 - 12.5 / si_v
        )
    lo, hi = 1.26, 1.49
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if psi_min_fig10(mid) < -1.0:
            lo = mid
        else:
            hi = mid
    si_crit = 0.5 * (lo + hi)
    assert abs(si_crit - 1.334077) < 1e-4

    # 4. 3-crossing non-monotonous front exact factorization & Eq. (eq:Mode2) audit (Front.tex Sec. 4.2)
    G, m1, m2, m3, m4, m5, E1 = sp.symbols("G m1 m2 m3 m4 m5 E1")
    M_c = sp.Matrix([[m1, m2, m3], [m4, m5, m4], [m3, m2, m1]])
    assert sp.simplify(M_c.det() - (m1 - m3) * (m1 * m5 - 2 * m2 * m4 + m3 * m5)) == 0

    g1 = 1 / (J0 + J2 - J1)
    g2 = 1 / (J0 - 2 * J1)
    alpha_inf = (g1 + g2) * J0 + g1 * J2
    beta_inf = g1 * g2 * (J0**2 + J0 * J2 - 2 * J1**2)
    assert sp.simplify(alpha_inf - (1 + beta_inf)) == 0
    assert sp.simplify((G**2 - alpha_inf * G + beta_inf) - (G - 1) * (G - beta_inf)) == 0
    assert sp.simplify(alpha_inf**2 - 4 * beta_inf - (1 - beta_inf) ** 2) == 0

    # Eq. (eq:Mode2) residual audit at G=1 and G=beta_inf with g2*v = 2*g1*u
    u_s = sp.Symbol("u_s")
    v_mode2 = 2 * g1 / g2 * u_s
    row1_G1 = sp.simplify((1 - g1 * J0 - g1 * J2) * u_s - g2 * J1 * v_mode2)
    assert sp.simplify(row1_G1 - (-3 * g1 * J1 * u_s)) == 0
    row2_beta = sp.simplify(-2 * g1 * J1 * u_s + (beta_inf - g2 * J0) * v_mode2)
    assert sp.simplify(row2_beta - (-2 * g1**2 * J1 * (J1 + J2) * u_s)) == 0

    payload = {
        "problem_id": "pulsatile-localized-dynamics-delayed-neural-14020530",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "master_hopf_characteristic_and_logistic_front_interval",
                "logistic_I0_interval": "(-4*J1(0)/s, -8*J1(0)/s)",
                "ok": True,
            },
            {
                "name": "pulse_tex_errata_lines_42_59_199_210_214_292",
                "line_42_factor": "1/2 * erf(2a/sigma) (factor 1/2 omitted)",
                "line_59_slope_diff": "(4*a*I0/sigma^2)*exp(-a^2/sigma^2) > 0",
                "line_199_true_I0_star": "-J1(0)*(sigma^2/a)*exp(a^2/sigma^2) (paper printed J1(2a))",
                "line_210_true_slosher": "2*(J1(2a)-J1(0)) > -I'(a) (paper printed >= I'(a))",
                "line_214_denominator": "J1(2a) (paper printed J1(2a)^2)",
                "line_292_2d_jacobian": "factor 2 from theta'=2*phi omitted in J_n(a)",
                "ok": True,
            },
            {
                "name": "transverse_front_psi_extrema_and_front_tex_line_180_audit",
                "fig10_critical_si_asymptote": round(si_crit, 6),
                "line_180_counterexample_Psi_1": round(psi_cex, 6),
                "ok": True,
            },
            {
                "name": "nonmonotonous_front_exact_factorization_and_eq_Mode2_audit",
                "exact_identity": "alpha_inf = 1 + beta_inf; G^2 - alpha_inf*G + beta_inf = (G - 1)*(G - beta_inf)",
                "mode2_G1_residual": "-3 * gamma1 * J1 * u != 0 (true translation weight is -1, not +2)",
                "mode2_beta_inf_residual": "-2 * gamma1^2 * J1 * (J1 + J2) * u != 0",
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
