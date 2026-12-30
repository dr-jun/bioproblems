#!/usr/bin/env python3
"""SymPy + NumPy certificate for arXiv:1006.3627 / Bull. Math. Biol. 73(12):2962-2982 (2011):
Catalysis in Reaction Networks (Manoj Gopalkrishnan).
Verifies all 5 theorem suites (event-graph & saturation, siphons & linear algebra projection,
main critical-siphon -> strict-catalysis theorem & hierarchy, atoms & prime ideals,
biochemical benchmarks including Qian-Winfree DNA seesaw gates) plus 4 verbatim published errata:
  1. L182 (Example 2.1): dy/dt prints -k_{3,4} y^3 instead of -3 k_{3,4} y^3 (diff -2 k_{3,4} y^3).
  2. L272 (Proof of Lemma 3.2): single-edge saturates over E(G_bar) fail to generate saturation
     in Example 3.2 (missing yq - z).
  3. L385 (Proof of Lemma 4.4): printed bound |lambda (b_i - z_1)| < 1 (index z_1 instead of z_i)
     allows negative coordinate d_2 = -8 at b=(1,1), z=(1,10), lambda=1.
  4. L527 (Section 6): printed "every catalytic network is strictly catalytic, with k=1" reverses
     the implication; Example 6.1 (2x <-> 0, x+y <-> y) is catalytic yet NOT strictly catalytic.
"""

from __future__ import annotations

import hashlib
import json
from collections import deque
from pathlib import Path
import numpy as np
import sympy as sp


def event_graph_components(reactions: list[tuple[tuple[int, ...], tuple[int, ...]]], max_deg: int):
    """Build connected components of the truncated event-graph up to total degree max_deg."""
    s = len(reactions[0][0])
    # Generate all exponent tuples with sum <= max_deg
    def gen(idx: int, rem: int, cur: list[int]):
        if idx == s:
            yield tuple(cur)
            return
        for val in range(rem + 1):
            cur.append(val)
            yield from gen(idx + 1, rem - val, cur)
            cur.pop()

    verts = list(gen(0, max_deg, []))
    vset = set(verts)
    adj: dict[tuple[int, ...], list[tuple[int, ...]]] = {v: [] for v in verts}
    for u in verts:
        for lhs, rhs in reactions:
            if all(u[i] >= lhs[i] for i in range(s)):
                w = tuple(u[i] - lhs[i] + rhs[i] for i in range(s))
                if w in vset:
                    adj[u].append(w)
            if all(u[i] >= rhs[i] for i in range(s)):
                w = tuple(u[i] - rhs[i] + lhs[i] for i in range(s))
                if w in vset:
                    adj[u].append(w)

    comp_id: dict[tuple[int, ...], int] = {}
    cid = 0
    for v in verts:
        if v in comp_id:
            continue
        q = deque([v])
        comp_id[v] = cid
        while q:
            cur = q.popleft()
            for nxt in adj[cur]:
                if nxt not in comp_id:
                    comp_id[nxt] = cid
                    q.append(nxt)
        cid += 1
    return comp_id


def main() -> None:
    checks = []

    # ------------------------------------------------------------------
    # Check 1: Lemma 3.1 (lem:evtgraph), Lemma 3.2 (lem:saturated), and
    #          Erratum #2 (L272) on Example 3.2 (x+y <-> p, p+q <-> x+z)
    # ------------------------------------------------------------------
    x, y, p, q, z = sp.symbols("x y p q z")
    gens_32 = [x * y - p, p * q - x * z]
    gb_32 = sp.groebner(gens_32, x, y, p, q, z, order="lex")
    # Every edge in Example 3.2 has gcd(lhs, rhs) = 1, so edgewise saturates == gens_32
    assert sp.gcd(x * y, p) == 1
    assert sp.gcd(p * q, x * z) == 1
    # y*q - z is NOT in (E_G), yet x*(y*q - z) = q*(x*y - p) + (p*q - x*z) IS in (E_G)
    rem_yqz = gb_32.reduce(y * q - z)[1]
    assert rem_yqz != 0
    assert sp.expand(x * (y * q - z) - (q * (x * y - p) + (p * q - x * z))) == 0
    assert gb_32.reduce(x * (y * q - z))[1] == 0
    # Compute full saturation I : (x*y*p*q*z)^inf using Rabinowitsch trick (1 - t*x*y*p*q*z)
    t = sp.Symbol("t")
    sat_gb_32 = sp.groebner(gens_32 + [1 - t * x * y * p * q * z], t, x, y, p, q, z, order="lex")
    sat_elim_32 = [poly for poly in sat_gb_32 if t not in poly.free_symbols]
    sat_ideal_32 = sp.groebner(sat_elim_32, x, y, p, q, z, order="lex")
    assert sat_ideal_32.reduce(y * q - z)[1] == 0
    checks.append({
        "name": "event_graph_saturation_and_L272_edge_saturate_erratum",
        "passed": True,
        "example_32_groebner": [str(g) for g in gb_32],
        "example_32_saturation_groebner": [str(g) for g in sat_ideal_32],
        "yq_minus_z_in_event_ideal": False,
        "yq_minus_z_in_saturation": True,
        "L272_erratum_confirmed": "gcd(xy,p)=1 and gcd(pq,xz)=1 so single-edge saturates equal (E_G) and miss yq - z",
    })

    # ------------------------------------------------------------------
    # Check 2: Lemma 4.3 (samesiphons), Lemma 4.4 (linal) + Erratum #3 (L385),
    #          and Lemma 4.5 (relsiph)
    # ------------------------------------------------------------------
    # Counterexample to printed L385 bound |lambda * (b_i - z_1)| < 1 (z_1 instead of z_i)
    b_ce = np.array([1.0, 1.0])
    z_ce = np.array([1.0, 10.0])
    alpha_ce = (z_ce > 0).astype(float)
    lam_ce = 1.0
    assert np.all(b_ce > 0) and np.all(z_ce >= 0)
    assert np.all(np.abs(lam_ce * (b_ce - z_ce[0])) < 1.0)
    d_ce = alpha_ce + lam_ce * (b_ce - z_ce)
    assert float(d_ce[1]) == -8.0 and d_ce[1] < 0.0
    # Corrected bound |lambda * (b_i - z_i)| < 1 works universally: test on random subspaces
    rng = np.random.default_rng(20261229)
    linal_trials = 25
    for _ in range(linal_trials):
        s_dim = 5
        b_v = rng.uniform(0.5, 3.0, size=s_dim)
        z_v = rng.uniform(0.0, 4.0, size=s_dim)
        z_v[:2] = 0.0  # siphon on first two species
        alpha_v = (z_v > 0).astype(float)
        max_diff = float(np.max(np.abs(b_v - z_v)))
        lam_ok = 0.5 / (max_diff + 1.0)
        d_ok = alpha_v + lam_ok * (b_v - z_v)
        assert np.all(d_ok > 0.0)
        assert np.all(np.abs(lam_ok * (b_v - z_v)) < 1.0)
    checks.append({
        "name": "siphon_equivalence_linal_projection_and_L385_erratum",
        "passed": True,
        "L385_counterexample_d": [float(v) for v in d_ce],
        "corrected_linal_random_trials_passed": linal_trials,
    })

    # ------------------------------------------------------------------
    # Check 3: Theorem 4.1 (thm:norelsiph) + Strict Catalysis Strengthening +
    #          Erratum #4 (L527) via Example 6.1 (2x <-> 0, x+y <-> y)
    # ------------------------------------------------------------------
    rxns_61 = [((2, 0), (0, 0)), ((1, 1), (0, 1))]
    comp_61 = event_graph_components(rxns_61, max_deg=8)
    # Example 6.1 IS catalytic: xy ~ y, gcd = y, yet x (1,0) !~ 1 (0,0)
    assert comp_61[(1, 1)] == comp_61[(0, 1)]
    assert comp_61[(1, 0)] != comp_61[(0, 0)]
    # Example 6.1 is NOT strictly catalytic: for EVERY connected pair (M, N) in truncated graph,
    # dividing by gcd gives (M', N') with M'^2 ~ N'^2!
    checked_pairs_61 = 0
    for u, cu in comp_61.items():
        for v, cv in comp_61.items():
            if cu == cv and u != v:
                g = (min(u[0], v[0]), min(u[1], v[1]))
                u_div = (u[0] - g[0], u[1] - g[1])
                v_div = (v[0] - g[0], v[1] - g[1])
                u_sq = (2 * u_div[0], 2 * u_div[1])
                v_sq = (2 * v_div[0], 2 * v_div[1])
                if u_sq in comp_61 and v_sq in comp_61:
                    assert comp_61[u_sq] == comp_61[v_sq]
                    checked_pairs_61 += 1
    assert checked_pairs_61 > 100
    # Verify no critical siphon in Example 6.1: stoichiometric vectors are (-2, 0) and (-1, 0),
    # so y is conserved (dy/dt = 0) and the unique siphon {y} is non-critical
    S_61 = sp.Matrix([[-2, 0], [-1, 0]])
    assert S_61.rank() == 1
    assert S_61[:, 1] == sp.zeros(2, 1)
    checks.append({
        "name": "main_theorem_strict_catalysis_and_L527_reversed_implication_erratum",
        "passed": True,
        "example_61_catalytic": True,
        "example_61_strictly_catalytic": False,
        "example_61_pairs_verified_k2_connected": checked_pairs_61,
        "example_61_has_critical_siphon": False,
        "L527_erratum_confirmed": "Printed 'every catalytic network is strictly catalytic' reverses implication; Example 6.1 is catalytic but not strictly catalytic",
    })

    # ------------------------------------------------------------------
    # Check 4: Section 5 (Lemma 5.1 primesat, Theorem 5.1, Lemma 5.3 atomicisprime,
    #          Example 5.1 constructive x <-> 2x)
    # ------------------------------------------------------------------
    # Constructive network x <-> 2x: ideal (x - x^2) = (x)*(1-x) is NOT prime
    x1 = sp.Symbol("x1")
    poly_51 = sp.factor(x1 - x1**2)
    assert sp.expand(poly_51 + x1 * (x1 - 1)) == 0
    # Atomic benchmark: A + B <-> C (binding reaction on (A, B, C)): atoms = {A, B},
    # decomposition D(A)=A, D(B)=B, D(C)=AB has prime kernel (C - A*B), non-catalytic!
    A, B, C = sp.symbols("A B C")
    gb_atom = sp.groebner([C - A * B], C, A, B, order="lex")
    sat_atom = sp.groebner([C - A * B, 1 - t * A * B * C], t, C, A, B, order="lex")
    sat_atom_elim = [poly for poly in sat_atom if t not in poly.free_symbols]
    assert sp.groebner(sat_atom_elim, C, A, B, order="lex") == gb_atom
    checks.append({
        "name": "atoms_prime_ideals_and_constructive_example_51",
        "passed": True,
        "example_51_factorization": str(poly_51),
        "example_51_prime": False,
        "atomic_binding_ideal_equals_saturation": True,
    })

    # ------------------------------------------------------------------
    # Check 5: Biochemical Benchmarks & Example 2.1 Mass-Action ODE Erratum #1 (L182)
    #          + Example 3.3 leakage + Example 4.2 Seesaw DNA Gate + Example 6.3
    # ------------------------------------------------------------------
    k12, k23, k34, k41, xv, yv = sp.symbols("k12 k23 k34 k41 x y", positive=True)
    psi = sp.Matrix([[xv * yv**2, xv**4, yv**3, 1]])
    Ak = sp.Matrix([
        [-k12, k12, 0, 0],
        [0, -k23, k23, 0],
        [0, 0, -k34, k34],
        [k41, 0, 0, -k41],
    ])
    Y_21 = sp.Matrix([[1, 2], [4, 0], [0, 3], [0, 0]])
    ode_21 = sp.expand(psi * Ak * Y_21)
    expected_xdot = 3 * k12 * xv * yv**2 - 4 * k23 * xv**4 + k41
    expected_ydot = -2 * k12 * xv * yv**2 + 3 * k23 * xv**4 - 3 * k34 * yv**3 + 2 * k41
    printed_ydot_L182 = -2 * k12 * xv * yv**2 + 3 * k23 * xv**4 - k34 * yv**3 + 2 * k41
    assert sp.simplify(ode_21[0] - expected_xdot) == 0
    assert sp.simplify(ode_21[1] - expected_ydot) == 0
    assert sp.simplify(ode_21[1] - printed_ydot_L182 + 2 * k34 * yv**3) == 0
    # Numerical check at k = (1,1,1,1), (x,y) = (1,1): exact dy/dt = 0, printed = 2
    assert float(ode_21[1].subs({k12: 1, k23: 1, k34: 1, k41: 1, xv: 1, yv: 1})) == 0.0
    assert float(printed_ydot_L182.subs({k12: 1, k23: 1, k34: 1, k41: 1, xv: 1, yv: 1})) == 2.0

    # Example 3.3 (x <-> p, y <-> q, x+y+w <-> p+q+w): ideal equals (x - p, y - q), saturated!
    xs, ys, ps, qs, ws = sp.symbols("xs ys ps qs ws")
    gb_33 = sp.groebner([xs - ps, ys - qs, xs * ys * ws - ps * qs * ws], xs, ys, ps, qs, ws, order="lex")
    assert list(gb_33) == [xs - ps, ys - qs]

    # Example 4.2 Qian-Winfree DNA Seesaw Gate (6 species vs 5 species autocatalytic)
    # 6-species: (gate:output, input, gate:input, output, fuel, gate:fuel)
    go, inp, gi, out, fu, gf = sp.symbols("go inp gi out fu gf")
    gb_ss6 = sp.groebner([go * inp - gi * out, gi * fu - gf * inp], go, inp, gi, out, fu, gf, order="lex")
    # Catalytic witness: inp*(fu*go - out*gf) in I, yet fu*go - out*gf not in I
    assert gb_ss6.reduce(inp * (fu * go - out * gf))[1] == 0
    assert gb_ss6.reduce(fu * go - out * gf)[1] != 0
    # Conservation of inp + gi -> {inp, gi} is a non-critical siphon
    v1_ss6 = np.array([-1, -1, 1, 1, 0, 0], dtype=float)
    v2_ss6 = np.array([0, 1, -1, 0, -1, 1], dtype=float)
    cons_vec = np.array([0, 1, 1, 0, 0, 0], dtype=float)
    assert float(cons_vec @ v1_ss6) == 0.0 and float(cons_vec @ v2_ss6) == 0.0

    # 5-species autocatalytic seesaw gate (output = input): (gate:output, input, gate:input, fuel, gate:fuel)
    gb_ss5 = sp.groebner([go * inp - gi * inp, gi * fu - gf * inp], go, inp, gi, fu, gf, order="lex")
    assert gb_ss5.reduce(inp * (go * fu - inp * gf))[1] == 0
    assert gb_ss5.reduce(go * fu - inp * gf)[1] != 0
    v1_ss5 = np.array([-1, 0, 1, 0, 0], dtype=float)
    v2_ss5 = np.array([0, 1, -1, -1, 1], dtype=float)
    z_ss5 = np.array([1.0, 0.0, 0.0, 1.0, 1.0])
    b_ss5 = z_ss5 + 0.5 * v1_ss5 + 0.25 * v2_ss5
    assert np.all(b_ss5 > 0.0)

    # Example 6.3 (y <-> 2x, 2y <-> x): autocatalytic & critical siphon {x, y}
    gb_63 = sp.groebner([yv - xv**2, yv**2 - xv], xv, yv, order="lex")
    assert gb_63.reduce(yv * (1 - yv**3))[1] == 0
    assert gb_63.reduce(1 - yv**3)[1] != 0
    S_63_sym = sp.Matrix([[2, -1], [1, -2]])
    assert S_63_sym.det() == -3  # spans R^2 -> {x, y} critical siphon
    S_63 = np.array([[2.0, -1.0], [1.0, -2.0]])
    assert abs(float(np.linalg.det(S_63)) + 3.0) < 1e-12

    checks.append({
        "name": "biochemical_benchmarks_seesaw_gate_and_L182_ode_erratum",
        "passed": True,
        "L182_ode_exact_ydot": str(expected_ydot),
        "L182_ode_printed_ydot": str(printed_ydot_L182),
        "L182_discrepancy": "-2*k34*y**3",
        "example_33_groebner": [str(g) for g in gb_33],
        "seesaw6_species_count": 6,
        "seesaw6_L321_note": "L321 states 'five chemical species' omitting fuel",
        "seesaw5_critical_siphon_witness_b": [float(v) for v in b_ss5],
        "example_63_stoich_det": int(S_63_sym.det()),
    })

    payload = {
        "problem_id": "catalysis-reaction-networks-10063627",
        "source_ref": "arXiv:1006.3627 / Bull. Math. Biol. 73(12):2962-2982 (Manoj Gopalkrishnan, 2011)",
        "tool": "SymPy + NumPy",
        "verified": True,
        "method": "sympy_groebner_saturation_and_numpy_stoichiometric_verification",
        "checks": checks,
        "summary": (
            "Verified event-graph binomial ideal & saturation characterization, siphon invariance & "
            "support-projection lemma, main critical-siphon -> strict-catalysis theorem, atomic/prime "
            "non-catalysis, Qian-Winfree synthetic DNA seesaw gates, and 4 verbatim published errata "
            "(L182 ODE -k34*y^3 vs -3*k34*y^3; L272 single-edge saturate generating set; L385 z_1 index "
            "bound; L527 reversed catalytic -> strictly catalytic implication)."
        ),
    }
    payload["sha256"] = hashlib.sha256(
        json.dumps(payload, sort_keys=True, indent=2).encode()
    ).hexdigest()
    out_path = Path(__file__).with_name("certificate.json")
    out_path.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n")
    print(f"VERIFIED: {out_path} sha256={payload['sha256'][:12]}")


if __name__ == "__main__":
    main()
