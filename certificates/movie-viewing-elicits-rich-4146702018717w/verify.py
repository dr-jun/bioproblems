#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Brain State HMM Dynamics (Rest vs. Movie Viewing)
Problem ID: movie-viewing-elicits-rich-4146702018717w
Source: van der Meer JN, Breakspear M, Chang LJ, Sonkusare S, Cocchi L (2020),
        Movie viewing elicits rich and reliable brain state dynamics,
        Nature Communications 11:5004 (PMC7536385, DOI 10.1038/s41467-020-18717-w).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def _convergent_branch(pw: sp.Expr) -> sp.Expr:
    """Extract the |r| < 1 convergent branch from a SymPy Piecewise geometric summation."""
    if isinstance(pw, sp.Piecewise):
        return sp.simplify(pw.args[0][0])
    return sp.simplify(pw)


def main() -> None:
    # 1. Exact cohort, BOLD acquisition & concatenated HMM matrix dimension audit (Methods)
    num_networks = 14
    num_states = 10
    num_participants_dual = 14
    rest_vols_raw, movie_vols_raw, discarded_vols = 220, 535, 5
    rest_vols = rest_vols_raw - discarded_vols
    movie_vols = movie_vols_raw - discarded_vols
    per_subject_vols = 2 * rest_vols + 2 * movie_vols
    total_concat_vols = num_participants_dual * per_subject_vols
    tr_sec = sp.Rational(2200, 1000)
    sliding_window_vols = 9
    sliding_window_sec = sliding_window_vols * tr_sec
    off_diag_transitions = num_states * (num_states - 1)

    assert rest_vols == 215
    assert movie_vols == 530
    assert per_subject_vols == 1490
    assert total_concat_vols == 20860
    assert sliding_window_sec == sp.Rational(99, 5)  # 19.8 s
    assert off_diag_transitions == 90

    # 2. Symbolic row-stochastic transition matrix simplex invariance & power closure (3x3 general asymmetric)
    p01, p02, p10, p12, p20, p21 = sp.symbols("p01 p02 p10 p12 p20 p21", real=True)
    P3 = sp.Matrix([
        [1 - p01 - p02, p01, p02],
        [p10, 1 - p10 - p12, p12],
        [p20, p21, 1 - p20 - p21],
    ])
    ones3 = sp.Matrix([1, 1, 1])
    assert (P3 * ones3 - ones3).applyfunc(sp.expand) == sp.zeros(3, 1)
    assert ((P3 ** 2) * ones3 - ones3).applyfunc(sp.expand) == sp.zeros(3, 1)
    assert ((P3 ** 3) * ones3 - ones3).applyfunc(sp.expand) == sp.zeros(3, 1)

    pi0, pi1 = sp.symbols("pi0 pi1", real=True)
    pi_vec = sp.Matrix([[pi0, pi1, 1 - pi0 - pi1]])
    step1 = (pi_vec * P3).applyfunc(sp.expand)
    step2_iter = (step1 * P3).applyfunc(sp.expand)
    step2_pow = (pi_vec * (P3 ** 2)).applyfunc(sp.expand)
    assert sp.expand(sum(step1) - 1) == 0
    assert (step2_iter - step2_pow).applyfunc(sp.expand) == sp.zeros(1, 3)

    # Concrete 10x10 asymmetric HMM matrix (states 5 & 9 elevated self-transition, asymmetric 9->5 bias)
    P10 = sp.zeros(10, 10)
    for i in range(10):
        if i == 4:  # State 5 (0-indexed 4)
            P10[i, i] = sp.Rational(4, 5)
            P10[i, 8] = sp.Rational(3, 25)
            for j in range(10):
                if j not in (4, 8):
                    P10[i, j] = sp.Rational(1, 100)
        elif i == 8:  # State 9 (0-indexed 8)
            P10[i, i] = sp.Rational(3, 4)
            P10[i, 4] = sp.Rational(17, 100)
            for j in range(10):
                if j not in (4, 8):
                    P10[i, j] = sp.Rational(1, 100)
        else:
            P10[i, i] = sp.Rational(7, 10)
            for j in range(10):
                if j != i:
                    P10[i, j] = sp.Rational(1, 30)
    ones10 = sp.ones(10, 1)
    assert P10 * ones10 == ones10
    assert (P10 ** 2) * ones10 == ones10
    null_basis = (P10.T - sp.eye(10)).nullspace()
    assert len(null_basis) == 1
    v = null_basis[0]
    pi10 = v / sum(v)
    assert all(x > 0 for x in pi10)
    assert sum(pi10) == 1
    assert sp.simplify(pi10.T * P10 - pi10.T) == sp.zeros(1, 10)

    # Check L1 contraction on two distinct 10-state distributions
    u10 = sp.Matrix([sp.Rational(1, 10)] * 10)
    e0 = sp.Matrix([1] + [0] * 9)
    l1_before = sum(abs(u10[i] - e0[i]) for i in range(10))
    diff_after = (u10.T - e0.T) * P10
    l1_after = sum(abs(diff_after[i]) for i in range(10))
    assert l1_after <= l1_before

    # 3. Exact geometric dwell-time PMF normalization, moments, variance, PGF & partial-sum identities
    r, z = sp.symbols("r z", real=True)
    m, N = sp.symbols("m N", integer=True, nonnegative=True)
    g0 = _convergent_branch(sp.summation(r ** m, (m, 0, sp.oo)))
    g1 = _convergent_branch(sp.summation(m * r ** m, (m, 0, sp.oo)))
    g2 = _convergent_branch(sp.summation(m ** 2 * r ** m, (m, 0, sp.oo)))

    s0 = sp.simplify((1 - r) * g0)
    s1 = sp.simplify((1 - r) * (g1 + g0))
    s2 = sp.simplify((1 - r) * (g2 + 2 * g1 + g0))
    dwell_mean = 1 / (1 - r)
    dwell_var = r / (1 - r) ** 2
    s_var = sp.simplify(s2 - 2 * dwell_mean * s1 + dwell_mean ** 2 * s0)

    assert sp.simplify(s0 - 1) == 0
    assert sp.simplify(s1 - dwell_mean) == 0
    assert sp.simplify(s2 - (1 + r) / (1 - r) ** 2) == 0
    assert sp.simplify(s_var - dwell_var) == 0

    # Cross-check via probability generating function G(z) = (1 - r) * z / (1 - r * z)
    G = (1 - r) * z / (1 - r * z)
    assert sp.simplify(G.subs(z, 1) - 1) == 0
    assert sp.simplify(sp.diff(G, z).subs(z, 1) - dwell_mean) == 0
    assert sp.simplify((sp.diff(G, z, 2) + sp.diff(G, z) - sp.diff(G, z) ** 2).subs(z, 1) - dwell_var) == 0

    # Cross-check exact closed-form partial-sum recurrences used in Lean proof
    S1 = 1 / (1 - r) - (1 / (1 - r)) * r ** N - N * r ** N
    S2 = (1 + r) / (1 - r) ** 2 - ((1 + r) / (1 - r) ** 2) * r ** N - (2 / (1 - r)) * N * r ** N - N ** 2 * r ** N
    assert sp.expand(sp.together(S1.subs(N, 0))) == 0
    assert sp.expand(sp.together(S1.subs(N, N + 1) - S1 - (N + 1) * (1 - r) * r ** N)) == 0
    assert sp.expand(sp.together(S2.subs(N, 0))) == 0
    assert sp.expand(sp.together(S2.subs(N, N + 1) - S2 - (N + 1) ** 2 * (1 - r) * r ** N)) == 0

    # Exact derivatives wrt self-transition probability r
    assert sp.simplify(sp.diff(dwell_mean, r) - 1 / (1 - r) ** 2) == 0
    assert sp.simplify(sp.diff(dwell_var, r) - (1 + r) / (1 - r) ** 3) == 0

    # Concrete dwell-time witness evaluations
    assert dwell_mean.subs(r, sp.Rational(9, 10)) == 10
    assert dwell_var.subs(r, sp.Rational(9, 10)) == 90
    assert (tr_sec * dwell_mean).subs(r, sp.Rational(9, 10)) == 22
    assert dwell_mean.subs(r, sp.Rational(7, 10)) == sp.Rational(10, 3)
    assert dwell_var.subs(r, sp.Rational(7, 10)) == sp.Rational(70, 9)
    assert (tr_sec * dwell_mean).subs(r, sp.Rational(7, 10)) == sp.Rational(22, 3)

    # 4. Switching-rate conservation SR = 1 - sum pi_i P_ii = sum pi_i / E[D_i], flux balance & Cauchy-Schwarz bound
    sr_direct = sum(
        pi_vec[0, i] * P3[i, j]
        for i in range(3)
        for j in range(3)
        if j != i
    )
    sr_complement = 1 - sum(pi_vec[0, i] * P3[i, i] for i in range(3))
    sr_dwell_flux = sum(pi_vec[0, i] / (1 / (1 - P3[i, i])) for i in range(3))
    assert sp.simplify(sr_direct - sr_complement) == 0
    assert sp.simplify(sr_direct - sr_dwell_flux) == 0

    # Verify flux balance & Cauchy-Schwarz bound on the concrete asymmetric 10-state HMM
    sr10_direct = sum(pi10[i] * P10[i, j] for i in range(10) for j in range(10) if j != i)
    sr10_comp = 1 - sum(pi10[i] * P10[i, i] for i in range(10))
    sr10_flux = sum(pi10[i] / (1 / (1 - P10[i, i])) for i in range(10))
    assert sp.simplify(sr10_direct - sr10_comp) == 0
    assert sp.simplify(sr10_direct - sr10_flux) == 0
    for i in range(10):
        out_flux = sum(pi10[i] * P10[i, j] for j in range(10) if j != i)
        in_flux = sum(pi10[j] * P10[j, i] for j in range(10) if j != i)
        assert sp.simplify(out_flux - in_flux) == 0
    avg_dwell10 = sum(pi10[i] / (1 - P10[i, i]) for i in range(10))
    cs_product10 = sp.simplify(avg_dwell10 * sr10_direct)
    assert cs_product10 > 1

    # 5. Exact 2-state resting-state bistable solution (states 5 & 9) vs. 10-state movie benchmark
    p, q = sp.symbols("p q", positive=True)
    Pb = sp.Matrix([[1 - p, p], [q, 1 - q]])
    pi_b = sp.Matrix([[q / (p + q), p / (p + q)]])
    assert sp.simplify(pi_b * Pb - pi_b) == sp.zeros(1, 2)
    assert sp.simplify(sum(pi_b) - 1) == 0
    sr_b = sp.simplify(pi_b[0, 0] * p + pi_b[0, 1] * q)
    sr_b_harmonic = sp.simplify(2 / (1 / p + 1 / q))
    assert sp.simplify(sr_b - 2 * p * q / (p + q)) == 0
    assert sp.simplify(sr_b - sr_b_harmonic) == 0
    avg_dwell_b = sp.simplify(pi_b[0, 0] / p + pi_b[0, 1] / q)
    cs_b = sp.simplify(avg_dwell_b * sr_b - (1 + (p - q) ** 2 / (p + q) ** 2))
    assert cs_b == 0

    sr_rest_witness = sr_b.subs({p: sp.Rational(1, 10), q: sp.Rational(1, 5)})
    sr_movie_witness = sp.Rational(3, 10)
    assert sr_rest_witness == sp.Rational(2, 15)
    assert sr_movie_witness > sr_rest_witness
    turnaround_ratio = sr_movie_witness / sr_rest_witness
    assert turnaround_ratio == sp.Rational(9, 4)

    payload = {
        "problem_id": "movie-viewing-elicits-rich-4146702018717w",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "hmm_cohort_and_matrix_audit",
                "num_canonical_networks": num_networks,
                "num_hmm_states": num_states,
                "total_concatenated_timepoints": total_concat_vols,
                "tr_seconds": str(tr_sec),
                "sliding_window_9vols_seconds": str(sliding_window_sec),
                "off_diag_transitions": off_diag_transitions,
                "ok": True,
            },
            {
                "name": "simplex_invariance_and_power_closure",
                "symbolic_3x3_row_sums_P_P2_P3": [1, 1, 1],
                "concrete_10x10_l1_before": str(l1_before),
                "concrete_10x10_l1_after": str(l1_after),
                "ok": True,
            },
            {
                "name": "geometric_dwell_time_exact_moments",
                "mean_formula": "1/(1 - r)",
                "second_moment_formula": "(1 + r)/(1 - r)^2",
                "variance_formula": "r/(1 - r)^2",
                "rest_r9_10_mean_sec": 22,
                "movie_r7_10_mean_sec": "22/3",
                "ok": True,
            },
            {
                "name": "switching_rate_conservation_and_flux_balance",
                "symbolic_3x3_residual_complement": 0,
                "symbolic_3x3_residual_dwell_flux": 0,
                "concrete_10x10_switching_rate": str(sr10_direct),
                "concrete_10x10_cauchy_schwarz_product": str(cs_product10),
                "ok": True,
            },
            {
                "name": "bistable_rest_vs_multistate_movie_turnaround",
                "bistable_stationary": ["q/(p + q)", "p/(p + q)"],
                "bistable_sr": "2*p*q/(p + q)",
                "rest_witness_sr": str(sr_rest_witness),
                "movie_witness_sr": str(sr_movie_witness),
                "movie_to_rest_turnaround_ratio": str(turnaround_ratio),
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
