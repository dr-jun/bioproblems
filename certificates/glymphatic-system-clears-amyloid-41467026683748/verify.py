#!/usr/bin/env python3
"""
Tier L2 Symbolic & Numerical Certificate:
Six-Compartment Brain-to-Plasma Amyloid-beta and Tau Glymphatic Exchange Model
Problem ID: glymphatic-system-clears-amyloid-41467026683748
Source: Dagum P, Elbert DL, Giovangrandi L, Singh T, Venkatesh VV et al. (2026),
        The glymphatic system clears amyloid beta and tau from brain to plasma in humans,
        Nature Communications (PMC12847902, DOI 10.1038/s41467-026-68374-8).
"""
import hashlib
import json
from pathlib import Path
import mpmath as mp
import sympy as sp


def main() -> None:
    # Symbolic parameters (Table 1 & Methods)
    S, k_rel, k_out, k_in, k24, k25, k34, k4e, k5e, k_on, k_off = sp.symbols(
        "S k_rel k_out k_in k24 k25 k34 k4e k5e k_on k_off", positive=True
    )
    alpha = sp.Symbol("alpha", positive=True)
    x = sp.Matrix(sp.symbols("x1 x2 x3 x4 x5 x6", real=True))
    u = sp.Matrix(sp.symbols("u1 u2 u3 u4 u5 u6", real=True))

    # 6x6 compartmental generator A(p) and synthesis inflow b(p)
    A = sp.Matrix([
        [-k_rel, 0, 0, 0, 0, 0],
        [k_rel, -(k_out + k24 + k25 + k_on), k_in, 0, 0, k_off],
        [0, k_out, -(k_in + k34), 0, 0, 0],
        [0, k24, k34, -k4e, 0, 0],
        [0, k25, 0, 0, -k5e, 0],
        [0, k_on, 0, 0, 0, -k_off],
    ])
    b = sp.Matrix([S, 0, 0, 0, 0, 0])

    # Check 1: Exact compartmental mass balance, column sums, determinant & Lyapunov SOS identity
    col_sums = [sp.simplify(sum(A.col(j))) for j in range(6)]
    assert col_sums == [0, 0, 0, -k4e, -k5e, 0]
    ones = sp.ones(1, 6)
    mass_rhs = sp.simplify((ones * (A * x + b))[0])
    assert sp.simplify(mass_rhs - (S - k4e * x[3] - k5e * x[4])) == 0
    det_expected = k4e * k5e * k_off * k_rel * (
        (k24 + k25) * (k_in + k34) + k34 * k_out
    )
    assert sp.simplify(A.det() - det_expected) == 0

    w1 = k_rel / k25
    w2 = sp.Integer(1)
    w3 = k_in / k_out
    w4 = (2 * k_in * k4e) / (k_in * k24 + k_out * k34)
    w5 = k5e / (2 * k25)
    w6 = k_off / k_on
    du = A * u
    dV = (
        w1 * u[0] * du[0]
        + w2 * u[1] * du[1]
        + w3 * u[2] * du[2]
        + w4 * u[3] * du[3]
        + w5 * u[4] * du[4]
        + w6 * u[5] * du[5]
    )
    lyap_diss = (
        (k_rel**2 / (2 * k25)) * u[0] ** 2
        + (1 / (2 * k25)) * (k_rel * u[0] - k25 * u[1]) ** 2
        + (k25 / 4) * u[1] ** 2
        + (1 / (4 * k25)) * (k25 * u[1] - k5e * u[4]) ** 2
        + (k5e**2 / (4 * k25)) * u[4] ** 2
        + k_out * (u[1] - (k_in / k_out) * u[2]) ** 2
        + k_on * (u[1] - (k_off / k_on) * u[5]) ** 2
        + k24 * (u[1] - (w4 / 2) * u[3]) ** 2
        + (k_in * k34 / k_out) * (u[2] - (w4 * k_out / (2 * k_in)) * u[3]) ** 2
        + (w4 * k4e / 2) * u[3] ** 2
    )
    assert sp.simplify(dV + lyap_diss) == 0

    # Check 2: Metzler off-diagonal positivity and Hurwitz real-negative spectrum for Table 1
    for i in range(6):
        for j in range(6):
            if i != j:
                assert A[i, j].is_nonnegative is True

    def make_numeric_A(k24_v: float, k_on_v: float, k_off_v: float, k_rel_v: float = 0.1, gf: float = 1.0) -> mp.matrix:
        ko = 0.151 * gf
        ki = 0.151 * gf
        return mp.matrix([
            [-k_rel_v, 0.0, 0.0, 0.0, 0.0, 0.0],
            [k_rel_v, -(ko + k24_v + 0.09 + k_on_v), ki, 0.0, 0.0, k_off_v],
            [0.0, ko, -(ki + 0.151), 0.0, 0.0, 0.0],
            [0.0, k24_v, 0.151, -1.0, 0.0, 0.0],
            [0.0, 0.09, 0.0, 0.0, -1.0, 0.0],
            [0.0, k_on_v, 0.0, 0.0, 0.0, -k_off_v],
        ])

    mp.mp.dps = 30
    eigs_ab42 = sorted(float(mp.re(ev)) for ev in mp.eig(make_numeric_A(0.01, 7.2, 0.32))[0])
    eigs_ptau = sorted(float(mp.re(ev)) for ev in mp.eig(make_numeric_A(0.0, 7.2, 0.32))[0])
    assert all(ev < 0 for ev in eigs_ab42)
    assert all(ev < 0 for ev in eigs_ptau)

    # Check 3: Closed-form steady state & exact analytical sensitivities (individual & proportional sleep scaling)
    x_star = sp.simplify(-A.inv() * b)
    k_eff = k_out * k34 / (k_in + k34)
    denom = k24 + k25 + k_eff
    x2_formula = S / denom
    x_expected = sp.Matrix([
        S / k_rel,
        x2_formula,
        (k_out / (k_in + k34)) * x2_formula,
        ((k24 + k_eff) / k4e) * x2_formula,
        (k25 / k5e) * x2_formula,
        (k_on / k_off) * x2_formula,
    ])
    assert sp.simplify(x_star - x_expected) == sp.zeros(6, 1)
    assert sp.simplify(k4e * x_star[3] + k5e * x_star[4] - S) == 0

    ratio = sp.simplify(x_star[3] / x_star[1])
    assert sp.simplify(ratio - (k24 + k_eff) / k4e) == 0

    dratio_dkout = sp.simplify(sp.diff(ratio, k_out))
    assert sp.simplify(dratio_dkout - k34 / (k4e * (k_in + k34))) == 0
    dx4_dkout = sp.simplify(sp.diff(x_star[3], k_out))
    assert sp.simplify(dx4_dkout - S * k25 * k34 / (k4e * (k_in + k34) * denom**2)) == 0
    dx2_dkout = sp.simplify(sp.diff(x_star[1], k_out))
    assert sp.simplify(dx2_dkout - (-S * k34 / ((k_in + k34) * denom**2))) == 0

    subs_alpha = {k_out: alpha * k_out, k_in: alpha * k_in}
    k_eff_alpha = k_eff.subs(subs_alpha)
    dk_eff_dalpha = sp.simplify(sp.diff(k_eff_alpha, alpha))
    assert sp.simplify(dk_eff_dalpha - k_out * k34**2 / (alpha * k_in + k34) ** 2) == 0
    dratio_dalpha = sp.simplify(sp.diff(ratio.subs(subs_alpha), alpha))
    assert sp.simplify(dratio_dalpha - k_out * k34**2 / (k4e * (alpha * k_in + k34) ** 2)) == 0
    dx4_dalpha = sp.simplify(sp.diff(x_star[3].subs(subs_alpha), alpha))
    assert sp.simplify(
        dx4_dalpha - S * k25 * k_out * k34**2 / (k4e * (alpha * k_in + k34) ** 2 * denom.subs(subs_alpha) ** 2)
    ) == 0

    # Check 4: Exact Table 1 rational steady-state values for Abeta42 and p-tau across alpha in {1/2, 1, 3/2}
    base_ab42 = {
        S: sp.Rational(10),
        k_rel: sp.Rational(1, 10),
        k_out: sp.Rational(151, 1000),
        k_in: sp.Rational(151, 1000),
        k24: sp.Rational(1, 100),
        k25: sp.Rational(9, 100),
        k34: sp.Rational(151, 1000),
        k4e: sp.Rational(1),
        k5e: sp.Rational(1),
        k_on: sp.Rational(72, 10),
        k_off: sp.Rational(32, 100),
    }
    base_ptau = {**base_ab42, k24: sp.Rational(0)}

    def eval_ss(params: dict, a_val: sp.Rational) -> tuple[sp.Rational, sp.Rational, sp.Rational, sp.Rational]:
        p = dict(params)
        p[k_out] = a_val * params[k_out]
        p[k_in] = a_val * params[k_in]
        x2_v = sp.Rational(x_expected[1].subs(p))
        x4_v = sp.Rational(x_expected[3].subs(p))
        x6_v = sp.Rational(x_expected[5].subs(p))
        r_v = sp.Rational(x4_v / x2_v)
        return x2_v, x4_v, x6_v, r_v

    ab42_half = eval_ss(base_ab42, sp.Rational(1, 2))
    ab42_one = eval_ss(base_ab42, sp.Rational(1))
    ab42_three_half = eval_ss(base_ab42, sp.Rational(3, 2))
    ptau_one = eval_ss(base_ptau, sp.Rational(1))

    assert ab42_one == (sp.Rational(20000, 351), sp.Rational(190, 39), sp.Rational(50000, 39), sp.Rational(171, 2000))
    assert ab42_half[1] == sp.Rational(1810, 451) and ab42_half[3] == sp.Rational(181, 3000)
    assert ab42_three_half[1] == sp.Rational(5030, 953) and ab42_three_half[3] == sp.Rational(503, 5000)
    assert ptau_one[1] == sp.Rational(1510, 331) and ptau_one[3] == sp.Rational(151, 2000)
    assert ab42_half[1] < ab42_one[1] < ab42_three_half[1]
    assert ab42_three_half[0] < ab42_one[0] < ab42_half[0]
    assert ab42_three_half[2] < ab42_one[2] < ab42_half[2]
    assert ab42_half[3] < ab42_one[3] < ab42_three_half[3]

    # Check 5: Exact 8-hour sleep transient ratio discrimination (Fig. 1B-C & Results)
    # Starting from wake steady state, simulate 8h sleep (k_rel reduced by 30% to 0.07/hr)
    # with either glymphatic scaling (0.5x, 1.0x, 1.5x) or release scaling (0.5x, 1.25x).
    def simulate_8h_plasma(k24_v: float, k_on_v: float, k_off_v: float, gf: float, rf: float) -> float:
        A_wake = make_numeric_A(k24_v, k_on_v, k_off_v, k_rel_v=0.1, gf=1.0)
        b_vec = mp.matrix([10.0, 0.0, 0.0, 0.0, 0.0, 0.0])
        if k_off_v > 0:
            x0 = -mp.lu_solve(A_wake, b_vec)
        else:
            A5 = A_wake[:5, :5]
            x0_5 = -mp.lu_solve(A5, b_vec[:5, :])
            x0 = mp.matrix([x0_5[0], x0_5[1], x0_5[2], x0_5[3], x0_5[4], 0.0])
        A_sleep = make_numeric_A(k24_v, k_on_v, k_off_v, k_rel_v=0.1 * 0.7 * rf, gf=gf)
        M = mp.zeros(7, 7)
        for r in range(6):
            for c in range(6):
                M[r, c] = A_sleep[r, c]
            M[r, 6] = b_vec[r]
        y_init = mp.matrix([x0[0], x0[1], x0[2], x0[3], x0[4], x0[5], 1.0])
        y_end = mp.expm(8.0 * M) * y_init
        return float(y_end[3])

    ab_ratio_null = simulate_8h_plasma(0.01, 7.2, 0.32, 1.0, 1.0) / simulate_8h_plasma(0.01, 0.0, 0.0, 1.0, 1.0)
    ab_ratio_g15 = simulate_8h_plasma(0.01, 7.2, 0.32, 1.5, 1.0) / simulate_8h_plasma(0.01, 0.0, 0.0, 1.5, 1.0)
    ab_ratio_g05 = simulate_8h_plasma(0.01, 7.2, 0.32, 0.5, 1.0) / simulate_8h_plasma(0.01, 0.0, 0.0, 0.5, 1.0)
    ab_ratio_r125 = simulate_8h_plasma(0.01, 7.2, 0.32, 1.0, 1.25) / simulate_8h_plasma(0.01, 0.0, 0.0, 1.0, 1.25)
    ab_ratio_r05 = simulate_8h_plasma(0.01, 7.2, 0.32, 1.0, 0.5) / simulate_8h_plasma(0.01, 0.0, 0.0, 1.0, 0.5)

    tau_ratio_null = simulate_8h_plasma(0.0, 7.2, 0.32, 1.0, 1.0) / simulate_8h_plasma(0.0, 0.0, 0.0, 1.0, 1.0)
    tau_ratio_g15 = simulate_8h_plasma(0.0, 7.2, 0.32, 1.5, 1.0) / simulate_8h_plasma(0.0, 0.0, 0.0, 1.5, 1.0)
    tau_ratio_r125 = simulate_8h_plasma(0.0, 7.2, 0.32, 1.0, 1.25) / simulate_8h_plasma(0.0, 0.0, 0.0, 1.0, 1.25)

    # Enhanced glymphatic clearance raises Abeta42/Abeta40 and p-tau/np-tau ratios,
    # whereas increased neuronal release lowers both ratios (Results & Fig. 1B-C).
    assert ab_ratio_g05 < ab_ratio_null < ab_ratio_g15
    assert ab_ratio_r125 < ab_ratio_null < ab_ratio_r05
    assert tau_ratio_r125 < tau_ratio_null < tau_ratio_g15

    payload = {
        "problem_id": "glymphatic-system-clears-amyloid-41467026683748",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "mass_balance_and_lyapunov_sos",
                "column_sums": ["0", "0", "0", "-k4e", "-k5e", "0"],
                "lyapunov_sos_residual": 0,
                "ok": True,
            },
            {
                "name": "metzler_and_hurwitz_spectrum",
                "metzler_offdiag_nonneg": True,
                "abeta42_slowest_eigenvalue_hr_inv": round(eigs_ab42[-1], 6),
                "ptau_slowest_eigenvalue_hr_inv": round(eigs_ptau[-1], 6),
                "all_eigenvalues_strictly_negative": True,
                "ok": True,
            },
            {
                "name": "exact_steady_state_and_sensitivities",
                "steady_state_residual_zero": True,
                "mass_partition_exact": True,
                "plasma_isf_ratio_formula": "(k24 + k_out*k34/(k_in + k34))/k4e",
                "d_ratio_d_alpha_formula": "k_out*k34^2/(k4e*(alpha*k_in + k34)^2)",
                "ok": True,
            },
            {
                "name": "table1_sleep_vs_wake_exact_rationals",
                "abeta42_plasma_alpha_half": "1810/451",
                "abeta42_plasma_alpha_one": "190/39",
                "abeta42_plasma_alpha_three_half": "5030/953",
                "abeta42_ratio_alpha_one": "171/2000",
                "ptau_plasma_alpha_one": "1510/331",
                "ptau_ratio_alpha_one": "151/2000",
                "ok": True,
            },
            {
                "name": "fig1bc_8h_transient_ratio_discrimination",
                "ab42_ab40_ratio_null_8h": round(ab_ratio_null, 5),
                "ab42_ab40_ratio_glymph_1p5x_8h": round(ab_ratio_g15, 5),
                "ab42_ab40_ratio_release_1p25x_8h": round(ab_ratio_r125, 5),
                "ptau_nptau_ratio_null_8h": round(tau_ratio_null, 5),
                "ptau_nptau_ratio_glymph_1p5x_8h": round(tau_ratio_g15, 5),
                "ptau_nptau_ratio_release_1p25x_8h": round(tau_ratio_r125, 5),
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
