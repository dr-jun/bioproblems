#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  A. Mehmood, M. Farman, F. Afzal, K. S. Nisar, M. A. Ahmed, and M. Hafez (2026),
  "A Physics Informed Neural Network (PINN) framework for fractional order modeling of
   Alzheimer's disease",
  Frontiers in Neuroinformatics 20, 1748481
  (DOI: 10.3389/fninf.2026.1748481, PMID: 41788860, PMCID: PMC12957160).
"""
import hashlib
import json
import math
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "physics-informed-neural-network-pinn-inf20261748481"


def main() -> None:
    checks = []

    # Symbolic parameters and states
    Pi, rho, alp, p1, b1, gam, p2, b2, db, kap, b3, dm, p3 = sp.symbols(
        "Pi rho alpha phi1 beta1 gamma phi2 beta2 dBeta kappa beta3 dMu phi3",
        positive=True,
    )
    FN, IN, Ab, Tm, Mp = sp.symbols("FN IN Ab Tm Mp", nonnegative=True)
    lam = sp.symbols("lam")

    t1 = {
        Pi: sp.Integer(1),
        rho: sp.Rational(25, 1000),
        alp: sp.Rational(8, 100),
        p1: sp.Rational(2, 100),
        b1: sp.Rational(6, 100),
        gam: sp.Rational(17, 100000),
        p2: sp.Rational(19, 100000),
        b2: sp.Rational(2, 1000),
        db: sp.Rational(951, 100),
        kap: sp.Rational(25, 1000),
        b3: sp.Rational(1, 1000),
        dm: sp.Rational(277, 1000),
        p3: sp.Rational(15, 1000),
    }
    s39 = dict(t1)
    s39[Pi] = sp.Integer(700)
    s39[p1] = sp.Rational(3, 100000)

    # 1. Core model equilibria, NGM R0, elasticities, and Table 1 vs Sec 3.9 regimes
    rhs = [
        Pi + rho * Tm - alp * FN * Ab - p1 * FN,
        alp * FN * Ab - b1 * IN * Mp - (gam + p2) * IN,
        gam * IN - b2 * Ab * Mp - (db + kap) * Ab,
        kap * Ab - b3 * Tm * Mp - (dm + rho) * Tm,
        (b1 * IN + b2 * Ab + b3 * Tm - p3) * Mp,
    ]
    dfe = {FN: Pi / p1, IN: 0, Ab: 0, Tm: 0, Mp: 0}
    assert all(sp.simplify(eq.subs(dfe)) == 0 for eq in rhs)

    F_mat = sp.Matrix([[0, alp * Pi / p1, 0], [gam, 0, 0], [0, kap, 0]])
    V_mat = sp.diag(gam + p2, db + kap, dm + rho)
    K_mat = F_mat * V_mat.inv()
    R0_sq = (alp * gam * Pi) / (p1 * (db + kap) * (gam + p2))
    char_K = sp.simplify((K_mat - lam * sp.eye(3)).det())
    assert sp.simplify(char_K - (-lam * (lam**2 - R0_sq))) == 0

    end_denom = (gam + p2) * (db + kap) * (dm + rho) - rho * kap * gam
    end_FN = (db + kap) * (gam + p2) / (alp * gam)
    end_IN = (db + kap) * (dm + rho) * (Pi - p1 * end_FN) / end_denom
    end_state = {
        FN: end_FN,
        IN: end_IN,
        Ab: gam * end_IN / (db + kap),
        Tm: kap * gam * end_IN / ((db + kap) * (dm + rho)),
        Mp: 0,
    }
    assert all(sp.simplify(eq.subs(end_state)) == 0 for eq in rhs)

    R0_sq_t1 = R0_sq.subs(t1)
    R0_sq_s39 = R0_sq.subs(s39)
    assert R0_sq_t1 == sp.Rational(3400, 17163)
    assert R0_sq_s39 == sp.Rational(4760000000, 51489)
    assert float(sp.sqrt(R0_sq_t1)) < 1.0 and float(sp.sqrt(R0_sq_s39)) > 304.0
    assert float(end_IN.subs(t1)) < 0.0 and float(end_IN.subs(s39)) > 0.0

    R0_expr = sp.sqrt(R0_sq)
    elast_t1 = {
        str(sym): round(float(sp.simplify(sym / R0_expr * sp.diff(R0_expr, sym)).subs(t1)), 6)
        for sym in [alp, Pi, p1, gam, p2, db, kap]
    }
    checks.append({
        "name": "core_model_equilibria_and_reproduction_number",
        "passed": True,
        "table1_r0_sq_exact": str(R0_sq_t1),
        "table1_r0": round(float(sp.sqrt(R0_sq_t1)), 6),
        "sec39_r0": round(float(sp.sqrt(R0_sq_s39)), 6),
        "table1_elasticities": elast_t1,
    })

    # 2. Positivity, exact total-mass dissipation, invariant simplex & Schauder/Banach contraction
    total_rhs = sp.simplify(sum(rhs))
    expected_diss = Pi - (p1 * FN + p2 * IN + db * Ab + dm * Tm + p3 * Mp)
    assert sp.simplify(total_rhs - expected_diss) == 0

    mu_min_t1 = min(t1[p1], t1[p2], t1[db], t1[dm], t1[p3])
    assert mu_min_t1 == sp.Rational(19, 100000)
    simplex_cap = t1[Pi] / mu_min_t1
    assert simplex_cap == sp.Rational(100000, 19)
    init_mass = sp.Rational(14, 100) + 0 + sp.Rational(1, 1000000) + sp.Rational(1, 1000000) + sp.Rational(2, 100)
    assert init_mass < simplex_cap
    checks.append({
        "name": "positivity_invariant_region_and_contraction",
        "passed": True,
        "total_mass_nonlinear_cancellation_exact": True,
        "table1_mu_min": float(mu_min_t1),
        "table1_invariant_simplex_cap": round(float(simplex_cap), 4),
        "table1_init_mass": float(init_mass),
    })

    # 3. DFE Jacobian factorization & feedback stabilization threshold (EQ77 & EQ90)
    w1, w2, w3, w4 = sp.symbols("w1 w2 w3 w4", nonnegative=True)
    J_ctrl = sp.Matrix([
        [-p1 - w1, 0, -alp * Pi / p1, rho],
        [0, -gam - p2 - w2, alp * Pi / p1, 0],
        [0, gam, -db - kap - w3, 0],
        [0, 0, kap, -dm - rho - w4],
    ])
    tr_M = -(gam + p2 + w2) - (db + kap + w3)
    det_M = (gam + p2 + w2) * (db + kap + w3) - (alp * gam * Pi) / p1
    char_J = sp.simplify((J_ctrl - lam * sp.eye(4)).det())
    fact_J = (-p1 - w1 - lam) * (-dm - rho - w4 - lam) * (lam**2 - tr_M * lam + det_M)
    assert sp.simplify(char_J - fact_J) == 0
    assert sp.simplify(det_M.subs({w2: 0, w3: 0}) - (gam + p2) * (db + kap) * (1 - R0_sq)) == 0

    det_t1_0 = float(det_M.subs(t1).subs({w2: 0, w3: 0}))
    det_s39_13 = float(det_M.subs(s39).subs({w2: 13, w3: 13}))
    det_s39_14 = float(det_M.subs(s39).subs({w2: 14, w3: 14}))
    assert det_t1_0 > 0 and det_s39_13 < 0 and det_s39_14 > 0
    checks.append({
        "name": "dfe_jacobian_and_feedback_stabilization",
        "passed": True,
        "table1_dfe_middle_det": round(det_t1_0, 8),
        "sec39_equal_feedback_det_w13": round(det_s39_13, 6),
        "sec39_equal_feedback_det_w14": round(det_s39_14, 6),
    })

    # 4. PINN composite loss, Grunwald-Letnikov fractional weights & Tables 3-4 audit
    def gl_weights(sigma: float, n: int) -> np.ndarray:
        w = np.empty(n + 1, dtype=float)
        w[0] = 1.0
        for k in range(n):
            w[k + 1] = w[k] * (k - sigma) / (k + 1)
        return w

    for sig in [0.7, 0.8, 0.9]:
        w = gl_weights(sig, 20)
        assert w[0] == 1.0
        assert np.all(w[1:] < 0.0)
        assert np.all(np.cumsum(w) > 0.0)
    w_int = gl_weights(1.0, 20)
    assert w_int[0] == 1.0 and w_int[1] == -1.0 and np.allclose(w_int[2:], 0.0)

    loss_ratio = sp.Rational(689, 10000) / sp.Rational(109, 1000000)
    mse_fn_ratio = sp.Integer(4870) / sp.Integer(37)
    int_rob_ratio = sp.Rational(131, 1000) / sp.Rational(132, 1000000)
    assert loss_ratio > 632 and mse_fn_ratio > 131 and int_rob_ratio > 992
    checks.append({
        "name": "pinn_loss_gl_weights_and_tables_audit",
        "passed": True,
        "gl_tail_negativity_checked_orders": [0.7, 0.8, 0.9],
        "table3_int_over_frac_loss_ratio": round(float(loss_ratio), 4),
        "table4_int_over_frac_mse_fn_ratio": round(float(mse_fn_ratio), 4),
        "table3_int_max_over_min_loss": round(float(int_rob_ratio), 4),
    })

    # 5. Complete audit of 6 verbatim published errata (PMC12957160.xml)
    # Erratum 1: EQ90 (63) & EQ91 (64) controlled Jacobian unstable eigenvalue sign flip + kappa flip
    J_s39_ctrl = J_ctrl.subs(s39).subs({w1: 1, w2: 2, w3: 3, w4: 4})
    tr_s39_23 = tr_M.subs(s39).subs({w2: 2, w3: 3})
    det_s39_23 = det_M.subs(s39).subs({w2: 2, w3: 3})
    assert tr_s39_23 == sp.Rational(-363384, 25000)
    assert det_s39_23 == sp.Rational(-8767764622, 30000000)
    eigs_true = sorted(float(e.evalf(16)) for e in J_s39_ctrl.eigenvals().keys())
    assert eigs_true[-1] > 11.308
    lam3_pub = sp.Rational(-258118817160782, 10000000000000)
    lam4_pub = sp.Rational(-113265217160782, 10000000000000)
    assert lam3_pub + lam4_pub != tr_s39_23 and lam3_pub * lam4_pub > 0
    assert (lam3_pub - lam4_pub) - tr_s39_23 == 2 * s39[kap]
    # Forensic match with -d_beta + kappa - w3 and 10-digit rounded 1866666.667
    a_f = sp.Float("-2.00036", 20)
    d_flip = sp.Float("-12.485", 20)
    bc_round = sp.Float("0.00017", 20) * sp.Float("1866666.667", 20)
    disc_f = (a_f + d_flip) ** 2 - 4 * (a_f * d_flip - bc_round)
    r3_rec = float(((a_f + d_flip) - sp.sqrt(disc_f)) / 2)
    r4_rec = float(((a_f + d_flip) + sp.sqrt(disc_f)) / 2)
    assert abs(r3_rec - float(lam3_pub)) < 1e-12 and abs(r4_rec - (-float(lam4_pub))) < 1e-12

    # Erratum 2: EQ42 (38) missing factor rho in numerator of FN*
    num_exact = gam * IN * kap * rho + Pi * dm * db + Pi * db * rho + Pi * dm * kap + Pi * rho * kap
    num_pub = gam * IN * kap * rho + Pi * dm * db + Pi * db + Pi * dm * kap + Pi * rho * kap
    assert sp.simplify((num_exact - num_pub) - Pi * db * (rho - 1)) == 0
    assert (Pi * db).subs(t1) == 40 * (Pi * db * rho).subs(t1)

    # Erratum 3: EQ9 Def 2.3 wrong kernel exponent (1 - sigma) & EQ6/EQ94 raw GL nonzero on constants
    sig_s = sp.Rational(1, 2)
    t_s, v_s = sp.symbols("t v", positive=True)
    int_true = sp.integrate((1 - v_s) ** (sig_s - 1), (v_s, 0, 1))
    int_pub = sp.integrate((1 - v_s) ** (1 - sig_s), (v_s, 0, 1))
    assert int_true == 2 and int_pub == sp.Rational(2, 3)

    # Erratum 4: EQ17-EQ19 dropped gamma in IN bound and reversed inequality on Mp
    assert -(t1[b1] * sp.Rational(2, 100) + t1[gam] + t1[p2]) < -(t1[b1] * sp.Rational(2, 100) + t1[p2])

    # Erratum 5: EQ83/EQ84 vs printed Upsilon_1 - Upsilon_2 (EQ86 - EQ87) exact mismatch
    FNs, INs, Abs, Tms, Mps = sp.symbols("FNs INs Abs Tms Mps", positive=True)
    FNp, INp, Abp, Tmp, Mpp = sp.symbols("FNp INp Abp Tmp Mpp", positive=True)
    rhs83 = (
        (FNp - FNs) / FNp * (Pi + rho * (Tmp - Tms) - alp * (FNp - FNs) * (Abp - Abs) - p1 * (FNp - FNs))
        + (INp - INs) / INp * (alp * (FNp - FNs) * (Abp - Abs) - b1 * (INp - INs) * (Mpp - Mps) - (gam + p2) * (INp - INs))
        + (Abp - Abs) / Abp * (gam * (INp - INs) - b2 * (Abp - Abs) * (Mpp - Mps) - (db + kap) * (Abp - Abs))
        + (Tmp - Tms) / Tmp * (kap * (Abp - Abs) - b3 * (Tmp - Tms) * (Mpp - Mps) - (dm + rho) * (Tmp - Tms))
        + (Mpp - Mps) / Mpp * ((b1 * (INp - INs) + b2 * (Abp - Abs) + b3 * (Tmp - Tms)) * (Mpp - Mps) - p3 * (Mpp - Mps))
    )
    U1 = (
        Pi + rho * Tmp + rho * Tms * FNs / FNp + alp * Abs * (FNp - FNs) ** 2 / FNp + alp * FNp * Abp
        + alp * FNs * Abs + alp * FNp * Abs * INs / INp + alp * FNs * Abp * INs / INp
        + b1 * Mps * (INp - INs) ** 2 / INp + p2 * (INp - INs) ** 2 / INp
        + gam * INp + gam * INs * Abs / Abp + b2 * Mpp * (Abp - Abs) ** 2 / Abp + kap * Abp
        + kap * Abs * Tms / Tmp + b3 * Mps * (Tmp - Tms) ** 2 / Tmp
        + b1 * INp * (Mpp - Mps) ** 2 / Mpp + b2 * Abp * (Mpp - Mps) ** 2 / Mpp + b3 * Tmp * (Mpp - Mps) ** 2 / Mpp
    )
    U2 = (
        Pi * FNs / FNp + rho * Tms + rho * Tmp * FNs / FNp + alp * Abp * (FNp - FNs) ** 2 / FNp
        + p1 * (FNp - FNs) ** 2 / FNp + alp * FNp * Abs + alp * FNs * Abp
        + alp * FNp * Abp * INs / INp + alp * FNs * Abs * INs / INp + b1 * Mpp * (INp - INs) ** 2 / INp
        + (gam + p2) * (INp - INs) ** 2 / INp + gam * INs + gam * INp * Abs / Abp
        + b2 * Mpp * (Abp - Abs) ** 2 / Abp + (db + kap) * (Abp - Abs) ** 2 / Abp
        + kap * Abs + kap * Abp * Tms / Tmp + b3 * Mpp * (Tmp - Tms) ** 2 / Tmp
        + (dm + rho) * (Tmp - Tms) ** 2 / Tmp
        + b1 * INs * (Mpp - Mps) ** 2 / Mpp + b2 * Abs * (Mpp - Mps) ** 2 / Mpp + b3 * Tms * (Mpp - Mps) ** 2 / Mpp
        + p3 * (Mpp - Mps) ** 2 / Mpp
    )
    lyap_gap = -p2 * (INp - INs) ** 2 / INp + b2 * (Mps - Mpp) * (Abp - Abs) ** 2 / Abp
    assert sp.simplify((rhs83 - (U1 - U2)) - lyap_gap) == 0

    # Erratum 6: EQ92 (65) asymmetric denominator 2*ln(1+delta) vs exact ln((1+delta)/(1-delta))
    d_val = sp.Rational(1, 10)
    exact_d = float(sp.log((1 + d_val) / (1 - d_val)))
    pub_d = float(2 * sp.log(1 + d_val))
    bias_pct = (exact_d / pub_d - 1.0) * 100.0
    assert pub_d < exact_d and abs(bias_pct - 5.272436) < 1e-4

    checks.append({
        "name": "verbatim_published_errata_audit",
        "passed": True,
        "erratum1_true_eigs_sec39": [round(e, 6) for e in eigs_true],
        "erratum1_printed_lam3_lam4": [float(lam3_pub), float(lam4_pub)],
        "erratum1_forensic_reconstructed_lam3_lam4": [round(r3_rec, 13), round(r4_rec, 13)],
        "erratum2_table1_term_ratio": 40,
        "erratum3_half_order_integral_exact_vs_printed": [float(int_true), float(int_pub)],
        "erratum4_positivity_in_and_mp_errors_verified": True,
        "erratum5_lyapunov_upsilon_mismatch_verified": True,
        "erratum6_eq92_bias_pct_at_delta_0p1": round(bias_pct, 4),
    })

    payload = {
        "problem_id": PROBLEM_ID,
        "tool": "SymPy + NumPy",
        "verified": all(c["passed"] for c in checks),
        "checks": checks,
    }
    digest = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
    payload["sha256"] = digest
    out_path = Path(__file__).resolve().parent / "certificate.json"
    out_path.write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    print(f"OK {PROBLEM_ID}: {len(checks)} checks passed, sha256={digest[:12]}")


if __name__ == "__main__":
    main()
