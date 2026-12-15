#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Stem Cell Licensing & Niche Competition in Spermatogenesis
Problem ID: licensing-niche-competition-spermatogenesis-01242dev202796
Source: García-Tejera R, Tian JY, Amoyel M, Grima R, Schumacher LJ (2025), Licensing and niche
        competition in spermatogenesis: mathematical models suggest complementary regulation of
        tissue maintenance, Development 152(2):dev202796 (PMC11829763, PMID:39745313).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    alpha, nS, nL, N, S, L = sp.symbols("alpha nS nL N S L", positive=True)

    # 1. SL model Eqs. (1)-(2) equilibrium & Jacobian
    k3 = (alpha - 1) * nS / nL
    k4 = nS / (2 * nL ** 2)
    f1 = (1 - alpha) * S + k3 * L
    f2 = alpha * S - k3 * L - 2 * k4 * L ** 2
    assert sp.simplify(f1.subs({S: nS, L: nL})) == 0
    assert sp.simplify(f2.subs({S: nS, L: nL})) == 0
    J = sp.Matrix([[sp.diff(f1, S), sp.diff(f1, L)], [sp.diff(f2, S), sp.diff(f2, L)]]).subs({S: nS, L: nL})
    assert sp.simplify(J.trace() + ((alpha - 1) * (nL + nS) + 2 * nS) / nL) == 0
    assert sp.simplify(J.det() - nS * (alpha - 1) / nL) == 0

    # 2. Exact LNA Lyapunov solution J Sigma + Sigma J^T + D = 0 & Eq. (5) erratum audit
    D = sp.Matrix([[2 * alpha * nS, -(2 * alpha - 1) * nS], [-(2 * alpha - 1) * nS, (2 * alpha + 1) * nS]])
    A = 2 * (alpha - 1) * ((alpha - 1) * (nL + nS) + 2 * nS)
    vS = (nS / A) * ((2 * nL + 3 * nS) * (alpha - 1) ** 2 + 2 * (nL + 6 * nS) * (alpha - 1) + 8 * nS)
    vL = (nL / A) * ((3 * nL + 2 * nS) * (alpha - 1) ** 2 + (3 * nS + 4 * nL) * (alpha - 1) + 2 * nL)
    cov = (nS * nL / A) * ((alpha - 1) ** 2 + 6 * (alpha - 1) + 4)
    Sig = sp.Matrix([[vS, cov], [cov, vL]])
    lyap_res = sp.simplify(J * Sig + Sig * J.T + D)
    assert lyap_res == sp.zeros(2, 2)

    vTot_exact = sp.simplify(vS + vL + 2 * cov)
    vTot_expected = (
        3 * (nL + nS) ** 2 * (alpha - 1) ** 2
        + (12 * nS ** 2 + 4 * nL ** 2 + 17 * nS * nL) * (alpha - 1)
        + 2 * (2 * nS + nL) ** 2
    ) / A
    assert sp.simplify(vTot_exact - vTot_expected) == 0

    vTot_printed = (
        3 * (nL + nS) ** 2 * (alpha - 1) ** 2
        + (12 * nS ** 2 + 4 * nL ** 2 + 17 * nS * nL) * (alpha - 1)
        + 8
    ) / A
    erratum_gap = sp.simplify(vTot_exact - vTot_printed)
    assert sp.simplify(erratum_gap - (2 * (2 * nS + nL) ** 2 - 8) / A) == 0

    # Asymptotic super-Poissonian limits as alpha -> oo
    lim_vS = sp.limit(vS, alpha, sp.oo)
    lim_vTot = sp.limit(vTot_exact, alpha, sp.oo)
    assert sp.simplify(lim_vS - nS * (2 * nL + 3 * nS) / (2 * (nL + nS))) == 0
    assert sp.simplify(lim_vTot - sp.Rational(3, 2) * (nS + nL)) == 0

    # Drosophila CySC witness: nS=18, nL=26, N=50, alpha=2
    w_subs = {nS: 18, nL: 26, N: 50, alpha: 2}
    w_gap_num = int((2 * (2 * nS + nL) ** 2 - 8).subs(w_subs))
    assert w_gap_num == 7680
    w_vTot_exact = float(vTot_exact.subs(w_subs))
    w_vTot_printed = float(vTot_printed.subs(w_subs))
    assert w_vTot_exact > w_vTot_printed + 40.0

    # 3. Niche-competition vSL model Eqs. (3)-(4) equilibrium & Jacobian
    g1 = (1 - alpha - S / N) * S + (nS / nL) * (alpha / (1 - nS / N) - 1) * L * (1 - S / N)
    g2 = alpha * S - (nS / nL) * (alpha / (1 - nS / N) - 1) * L * (1 - S / N) - (L / nL) ** 2 * nS * (1 - nS / N)
    assert sp.simplify(g1.subs({S: nS, L: nL})) == 0
    assert sp.simplify(g2.subs({S: nS, L: nL})) == 0
    Jv = sp.Matrix([[sp.diff(g1, S), sp.diff(g1, L)], [sp.diff(g2, S), sp.diff(g2, L)]]).subs({S: nS, L: nL})
    eps = nS / N
    s = 1 - eps
    expected_tr = -(nL * ((alpha - s) + eps * s) + nS * s * (alpha + s)) / (nL * s)
    expected_det = nS * ((alpha - s) + 2 * alpha * eps) / nL
    assert sp.simplify(Jv.trace() - expected_tr) == 0
    assert sp.simplify(Jv.det() - expected_det) == 0

    payload = {
        "problem_id": "licensing-niche-competition-spermatogenesis-01242dev202796",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "sl_model_jacobian_and_lna_lyapunov_exact",
                "lyapunov_residual": "0 (2x2 matrix)",
                "asymptotic_varS_limit": str(lim_vS),
                "asymptotic_varTotal_limit": str(lim_vTot),
                "ok": True,
            },
            {
                "name": "eq5_published_erratum_audit",
                "printed_constant_term": "8",
                "exact_constant_term": "2*(2*nS + nL)^2",
                "drosophila_witness_numerator_gap": w_gap_num,
                "witness_exact_varTotal": round(w_vTot_exact, 4),
                "witness_printed_varTotal": round(w_vTot_printed, 4),
                "ok": True,
            },
            {
                "name": "vsl_niche_competition_jacobian_stability",
                "vsl_trace_factored": str(expected_tr),
                "vsl_det_factored": str(expected_det),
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
