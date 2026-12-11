#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Global Bang-Bang Optimality in Intestinal Crypt Development
Problem ID: optimality-development-intestinal-crypts-jcell201112025
Source: Itzkovitz S, Blat IC, Jacks T, Clevers H, van Oudenaarden A (2012),
        Cell 148(3):608-619 (DOI: 10.1016/j.cell.2011.12.025, PMC3696183).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    t, T = sp.symbols("t T", positive=True)
    betaN, betaD, alpha = sp.symbols("betaN betaD alpha", positive=True)
    r = betaD - alpha
    n_f = sp.Function("n")(t)
    N_f = sp.Function("N")(t)
    p_f = sp.Function("p")(t)

    # 1. Exact control-independent discounted conservation identity for Eqs. (1)-(2)
    dn = betaN * p_f * n_f
    dN = betaN * (1 - p_f) * n_f + r * N_f
    g = sp.exp(-r * t) * (N_f + n_f)
    dg = sp.diff(g, t).subs({sp.diff(n_f, t): dn, sp.diff(N_f, t): dN})
    assert sp.simplify(dg - (betaN - r) * sp.exp(-r * t) * n_f) == 0

    # 2. Exact Pontryagin Hamiltonian & costate switching-function transversality
    n_s, N_s, psym, lamN, lamD = sp.symbols("n N p lamN lamD", real=True)
    H = 1 + lamN * (betaN * psym * n_s) + lamD * (betaN * (1 - psym) * n_s + r * N_s)
    dlamN = sp.simplify(-sp.diff(H, n_s))
    dlamD = sp.simplify(-sp.diff(H, N_s))
    dPhi = sp.simplify(dlamN - dlamD)
    assert sp.simplify(dPhi.subs(lamN, lamD) - (-(betaN - r) * lamD)) == 0

    # 3. Exact closed-form yield comparison: Symmetric-first vs Constant-p vs Asymmetric-first
    # Murine crypt test: n0=1, nT=16, N0=0, betaN=1, T=4 (ts = ln(16) ~ 2.7726 < 4)
    n0_v, nT_v, N0_v, bN_v, T_v = sp.Integer(1), sp.Integer(16), sp.Integer(0), sp.Integer(1), sp.Integer(4)
    ts_v = sp.log(nT_v / n0_v) / bN_v
    pbar_v = ts_v / T_v

    def eval_N(r_val):
        # Symmetric-first: n(t) = n0*e^(bN*t) on [0, ts], nT on [ts, T]
        I_sym = sp.integrate(sp.exp(-r_val * t) * n0_v * sp.exp(bN_v * t), (t, 0, ts_v)) + \
                sp.integrate(sp.exp(-r_val * t) * nT_v, (t, ts_v, T_v))
        # Constant-p: n(t) = n0*e^(bN*pbar*t) on [0, T]
        I_con = sp.integrate(sp.exp(-r_val * t) * n0_v * sp.exp(bN_v * pbar_v * t), (t, 0, T_v))
        # Asymmetric-first: n(t) = n0 on [0, T-ts], nT*e^(-bN*(T-t)) on [T-ts, T]
        I_asy = sp.integrate(sp.exp(-r_val * t) * n0_v, (t, 0, T_v - ts_v)) + \
                sp.integrate(sp.exp(-r_val * t) * nT_v * sp.exp(-bN_v * (T_v - t)), (t, T_v - ts_v, T_v))
        N_sym = float(sp.N(sp.exp(r_val * T_v) * (N0_v + n0_v + (bN_v - r_val) * I_sym) - nT_v))
        N_con = float(sp.N(sp.exp(r_val * T_v) * (N0_v + n0_v + (bN_v - r_val) * I_con) - nT_v))
        N_asy = float(sp.N(sp.exp(r_val * T_v) * (N0_v + n0_v + (bN_v - r_val) * I_asy) - nT_v))
        return N_sym, N_con, N_asy

    # Regime 1: betaN > r (r = 0.8 < 1): Sym-first > Const-p > Asym-first
    sym1, con1, asy1 = eval_N(sp.Rational(4, 5))
    assert sym1 > con1 > asy1

    # Regime 2: betaN < r (r = 1.2 > 1): Asym-first > Const-p > Sym-first
    sym2, con2, asy2 = eval_N(sp.Rational(6, 5))
    assert asy2 > con2 > sym2

    # Regime 3: betaN == r (r = 1): All three equal (N0+n0)*e^T - nT
    sym3, con3, asy3 = eval_N(sp.Integer(1))
    assert abs(sym3 - con3) < 1e-10 and abs(con3 - asy3) < 1e-10

    payload = {
        "problem_id": "optimality-development-intestinal-crypts-jcell201112025",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {"name": "control_independent_discounted_conservation", "ok": True},
            {"name": "pontryagin_switching_transversality", "dPhi_at_switch": "-(betaN - r)*lamD", "ok": True},
            {"name": "regime1_betaN_gt_r_sym_dominates", "N_sym": round(sym1, 3), "N_const": round(con1, 3), "N_asym": round(asy1, 3), "ok": True},
            {"name": "regime2_betaN_lt_r_asym_dominates", "N_asym": round(asy2, 3), "N_const": round(con2, 3), "N_sym": round(sym2, 3), "ok": True},
            {"name": "regime3_betaN_eq_r_invariance", "N_common": round(sym3, 3), "ok": True},
        ],
    }
    raw = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()

    out = Path(__file__).parent / "certificate.json"
    out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"OK {payload['problem_id']} sha256={payload['sha256'][:16]}")


if __name__ == "__main__":
    main()
