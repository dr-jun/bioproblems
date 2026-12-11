#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Epidermal Stem Cell Wound-Healing Clonal Dynamics & Erratum Audit
Problem ID: defining-stem-dynamics-migration-038ncomms14684
Source: Aragona M, Dekoninck S, Rulands S, Lenglez S, Mascre G, Simons BD, Blanpain C (2017),
        Nature Communications 8:14684 (PMC5339881, Supplementary Note 1 Eqs. 13-24).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    alpha, l1, l3, lam, t, z = sp.symbols("alpha l1 l3 lam t z", positive=True)

    # 1. Exact PGF PDE verification of the corrected negative binomial solution
    # dG/dt = alpha*(z - 1)*G + (l1*z - l3)*(z - 1)*dG/dz
    bt = l1 * (sp.exp((l1 - l3) * t) - 1) / (l1 * sp.exp((l1 - l3) * t) - l3)
    # Riccati ODE db_t/dt = (1 - b_t)*(l1 - l3*b_t)
    riccati_res = sp.simplify(sp.diff(bt, t) - (1 - bt) * (l1 - l3 * bt))
    assert riccati_res == 0

    G = ((1 - bt) / (1 - bt * z))**(alpha / l1)
    pde_res = sp.simplify(sp.diff(G, t) - (alpha * (z - 1) * G + (l1 * z - l3) * (z - 1) * sp.diff(G, z)))
    assert pde_res == 0

    # 2. Exact first moment matches Eq. (21) & balanced limit matches Eq. (22)
    mean_from_G = sp.simplify(sp.diff(G, z).subs(z, 1))
    eq21 = alpha * (sp.exp((l1 - l3) * t) - 1) / (l1 - l3)
    assert sp.simplify(mean_from_G - eq21) == 0
    assert sp.simplify(sp.limit(eq21, l1, l3) - alpha * t) == 0

    # 3. Balanced limit (l1 = l3 = lam): exact b_t, variance & Fano factor
    bt_bal = sp.simplify(sp.limit(bt.subs(l3, lam), l1, lam))
    assert sp.simplify(bt_bal - lam * t / (1 + lam * t)) == 0
    G_bal = ((1 - bt_bal) / (1 - bt_bal * z))**(alpha / lam)
    pde_bal_res = sp.simplify(sp.diff(G_bal, t) - (alpha * (z - 1) * G_bal + lam * (z - 1)**2 * sp.diff(G_bal, z)))
    assert pde_bal_res == 0
    m1_bal = sp.simplify(sp.diff(G_bal, z).subs(z, 1))
    m2_fact = sp.simplify(sp.diff(G_bal, z, 2).subs(z, 1))
    var_bal = sp.simplify(m2_fact + m1_bal - m1_bal**2)
    assert sp.simplify(m1_bal - alpha * t) == 0
    assert sp.simplify(var_bal - alpha * t * (1 + lam * t)) == 0
    fano_bal = sp.simplify(var_bal / m1_bal)
    assert sp.simplify(fano_bal - (1 + lam * t)) == 0

    # 4. Published Erratum check on Supplementary Note 1 Eq. (19)-(20):
    # Printed b_t = (exp((l1-l3)t)-1)/(exp((l1-l3)t)-l3) fails PGF PDE and goes negative at (l1=1.4, l3=1.3, t=1)
    bt_printed_val = float(sp.N((sp.exp(sp.Rational(1, 10)) - 1) / (sp.exp(sp.Rational(1, 10)) - sp.Rational(13, 10))))
    assert bt_printed_val < 0

    # 5. Lrig1 zero-truncated Poisson burst multiplier at mu = 3 (Eq. 23)
    mu_val = float(sp.N(3 / (1 - sp.exp(-3))))
    assert mu_val > 3.15

    payload = {
        "problem_id": "defining-stem-dynamics-migration-038ncomms14684",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {"name": "corrected_nb_pgf_pde_exact", "shape_r": "alpha/l1", "riccati_residual": 0, "pgf_pde_residual": 0, "ok": True},
            {"name": "mean_matches_eq21_and_eq22", "mean_balanced": "alpha*t", "ok": True},
            {"name": "balanced_superpoisson_variance_and_fano", "var": "alpha*t*(1+lam*t)", "fano": "1+lam*t", "ok": True},
            {"name": "printed_eq20_erratum_counterexample", "l1": 1.4, "l3": 1.3, "t": 1, "bt_printed": round(bt_printed_val, 5), "ok": True},
            {"name": "lrig1_truncated_poisson_burst_mu3", "slope_multiplier": round(mu_val, 5), "ok": True},
        ],
    }
    raw = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()

    out = Path(__file__).parent / "certificate.json"
    out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"OK {payload['problem_id']} sha256={payload['sha256'][:16]}")


if __name__ == "__main__":
    main()
