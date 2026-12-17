#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Firing Rate Homeostasis & Linear Stability in Alzheimer's RNNs
Problem ID: firing-rate-homeostasis-counteracts-nalpcbi1007790
Source: Bachmann C, Tetzlaff T, Duarte R, Morrison A (2020),
        PLoS Computational Biology 16(8):e1007790, DOI 10.1371/journal.pcbi.1007790, PMC7505475.
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    # 1. Gaussian structural-plasticity growth curve Eq. (1)
    kappa, eta_lh, eps_lh, ca = sp.symbols("kappa eta_lh eps_lh ca", real=True)
    xi_lh = (eta_lh + eps_lh) / 2
    zeta_lh = (eps_lh - eta_lh) / (2 * sp.sqrt(sp.log(2)))
    zdot = kappa * (2 * sp.exp(-((ca - xi_lh) / zeta_lh) ** 2) - 1)
    assert sp.simplify(zdot.subs(ca, eta_lh)) == 0
    assert sp.simplify(zdot.subs(ca, eps_lh)) == 0
    assert sp.simplify(zdot.subs(ca, xi_lh) - kappa) == 0
    dz_dca = sp.diff(zdot, ca)
    assert sp.simplify(dz_dca.subs(ca, xi_lh)) == 0
    # Slope at target eps_lh is strictly negative (locally stable) for kappa > 0, eps_lh > eta_lh
    slope_eps = sp.simplify(dz_dca.subs(ca, eps_lh))
    assert sp.simplify(slope_eps - (-4 * kappa * sp.log(2) / (eps_lh - eta_lh))) == 0
    slope_eta = sp.simplify(dz_dca.subs(ca, eta_lh))
    assert sp.simplify(slope_eta - (4 * kappa * sp.log(2) / (eps_lh - eta_lh))) == 0

    # 2. Exact spectral radius decomposition (Eqs. 7, 15, 17-18) & TSCA synapse-loss amplification
    NE, NI, KEE, KEI, KIE, KII = sp.symbols("NE NI KEE KEI KIE KII", positive=True)
    JEE, JEI, JIE, JII = sp.symbols("JEE JEI JIE JII", real=True, nonzero=True)
    nu, taum, eta, sigX2 = sp.symbols("nu taum eta sigX2", positive=True)
    s = sp.symbols("s", positive=True)
    N = NE + NI
    sRecE = (KEE * JEE**2 + KEI * JEI**2) * nu * taum
    sRecI = (KIE * JIE**2 + KII * JII**2) * nu * taum
    rho2 = (1 / N) * (
        eta**2 * NE * (KEE * JEE**2 + KEI * JEI**2) / (sRecE + sigX2)
        + eta**2 * NI * (KIE * JIE**2 + KII * JII**2) / (sRecI + sigX2)
    )
    bound = eta**2 / (nu * taum)
    decomp = bound * ((NE / N) * (sRecE / (sRecE + sigX2)) + (NI / N) * (sRecI / (sRecI + sigX2)))
    assert sp.simplify(rho2 - decomp) == 0
    assert sp.simplify(rho2.subs(sigX2, 0) - bound) == 0

    # Under synapse loss K_EE -> s K_EE and TSCA-preserving J_EE -> J_EE / s (Eq. 2):
    rho2_loss = rho2.subs({KEE: s * KEE, JEE: JEE / s})
    drho2_ds = sp.factor(sp.diff(rho2_loss, s))
    # Numerator is strictly negative for s > 0, sigX2 > 0 -> synapse loss strictly increases rho^2
    expected_deriv = -eta**2 * JEE**2 * KEE * NE * sigX2 / (
        (NE + NI) * (JEE**2 * KEE * nu * taum + JEI**2 * KEI * nu * s * taum + s * sigX2) ** 2
    )
    assert sp.simplify(drho2_ds - expected_deriv) == 0

    # 3. Published Eq. (15) text erratum audit on v_E denominator
    wEE, wEI, wIE, wII = sp.symbols("wEE wEI wIE wII", real=True)
    rho2_eq15 = (1 / N) * (KEE * NE * wEE**2 + KIE * NI * wIE**2 + KEI * NE * wEI**2 + KII * NI * wII**2)
    vE_pub = wEE**2 * KEE * NE / (N * NE) + wIE**2 * KIE * NI / (N * NI)
    vE_corr = wEE**2 * KEE * NE / (N * NE) + wIE**2 * KIE * NI / (N * NE)
    vI_f = wEI**2 * KEI * NE / (N * NI) + wII**2 * KII * NI / (N * NI)
    assert sp.simplify(NE * vE_corr + NI * vI_f - rho2_eq15) == 0
    diff_pub = sp.factor(NE * vE_pub + NI * vI_f - rho2_eq15)
    assert sp.simplify(diff_pub - KIE * wIE**2 * (NE - NI) / (NE + NI)) == 0
    cortical_diff = diff_pub.subs({NE: 1000, NI: 250})
    assert sp.simplify(cortical_diff - sp.Rational(3, 5) * KIE * wIE**2) == 0

    payload = {
        "problem_id": "firing-rate-homeostasis-counteracts-nalpcbi1007790",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "structural_plasticity_gaussian_homeostasis_eq1",
                "equilibria": ["eta_lh (unstable)", "eps_lh (stable)"],
                "max_growth_at_midpoint": "kappa_lh",
                "ok": True,
            },
            {
                "name": "exact_spectral_radius_and_synapse_loss_amplification",
                "eq18_exact_iff": "sigX2 = 0",
                "drho2_ds_sign": "strictly negative for sigX2 > 0 (TSCA-preserving synapse loss amplifies rho^2)",
                "ok": True,
            },
            {
                "name": "published_eq15_vE_denominator_erratum_audit",
                "excess_formula": "K_IE * w_IE^2 * (N_E - N_I) / (N_E + N_I)",
                "cortical_NE1000_NI250_excess": "3/5 * K_IE * w_IE^2 (4x IE inflation in N_E v_E)",
                "ok": True,
            },
        ],
    }
    raw = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
    (Path(__file__).parent / "certificate.json").write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"OK {payload['problem_id']} sha256={payload['sha256'][:16]}")


if __name__ == "__main__":
    main()
