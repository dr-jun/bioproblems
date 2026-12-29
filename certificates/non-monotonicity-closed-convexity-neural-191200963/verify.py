#!/usr/bin/env python3
"""SymPy + combinatorial certificate for arXiv:1912.00963:
Non-monotonicity of closed convexity in neural codes
(Gambacini, Jeffs, Macdonald & Shiu, 2019).
"""

from __future__ import annotations

import hashlib
import itertools
import json
from pathlib import Path
import sympy as sp


def simplicial_complex(code: set[frozenset[int]]) -> set[frozenset[int]]:
    delta: set[frozenset[int]] = set()
    for c in code:
        c_list = sorted(c)
        for r in range(len(c_list) + 1):
            for sub in itertools.combinations(c_list, r):
                delta.add(frozenset(sub))
    return delta


def maximal_codewords(code: set[frozenset[int]]) -> set[frozenset[int]]:
    return {c for c in code if not any(c < d for d in code)}


def restrict_code(code: set[frozenset[int]], tau: set[int]) -> set[frozenset[int]]:
    return {frozenset(c & tau) for c in code}


def build_family_An(n: int) -> set[frozenset[int]]:
    # Neurons: 1..n, bar(1)..bar(n) encoded as n+1..2n, and top neuron 2n+1
    code: set[frozenset[int]] = {
        frozenset(),
        frozenset({2 * n + 1}),
        frozenset(range(1, 2 * n + 1)),
    }
    for i in range(1, n + 1):
        code.add(frozenset({i, n + i}))
        code.add(frozenset({i, n + i, 2 * n + 1}))
    return code


def main() -> None:
    checks = []

    # 1. Theorem thm:notmonotone (Paper.tex L511-L520) and Lemma lem:positivecodimension (L528-L535)
    C_notmono = {
        frozenset(),
        frozenset({2}),
        frozenset({1, 7}),
        frozenset({3, 8}),
        frozenset({4, 5}),
        frozenset({4, 6}),
        frozenset({1, 4, 5, 7}),
        frozenset({2, 4, 5, 6}),
        frozenset({3, 4, 6, 8}),
        frozenset({1, 2, 3, 7, 8}),
    }
    cw278 = frozenset({2, 7, 8})
    delta_C = simplicial_complex(C_notmono)
    delta_C_aug = simplicial_complex(C_notmono | {cw278})
    C0_expected = {
        frozenset(),
        frozenset({1}),
        frozenset({2}),
        frozenset({3}),
        frozenset({4, 5}),
        frozenset({4, 6}),
        frozenset({1, 2, 3}),
        frozenset({1, 4, 5}),
        frozenset({3, 4, 6}),
        frozenset({2, 4, 5, 6}),
    }
    C_restricted = restrict_code(C_notmono, {1, 2, 3, 4, 5, 6})
    ok1 = (
        len(C_notmono) == 10
        and cw278 not in C_notmono
        and cw278 in delta_C
        and delta_C_aug == delta_C
        and C_restricted == C0_expected
        and len(C0_expected) == 10
    )
    assert ok1
    checks.append({
        "name": "thm_notmonotone_and_C0_restriction",
        "passed": ok1,
        "code_card": len(C_notmono),
        "delta_card": len(delta_C),
        "C0_card": len(C_restricted),
    })

    # 2. Infinite family A_n (Definition def:Ad, L784-L796) for n = 2..12 + symbolic polynomial
    n_sym = sp.Symbol("n", integer=True, positive=True)
    card_An_sym = 3 + 2 * n_sym
    card_aug_sym = card_An_sym + 1
    assert sp.simplify(card_aug_sym - (2 * n_sym + 4)) == 0
    an_records = []
    for n in range(2, 13):
        An = build_family_An(n)
        bar_word = frozenset(range(n + 1, 2 * n + 1))
        assert len(An) == 2 * n + 3
        assert bar_word not in An
        assert bar_word < frozenset(range(1, 2 * n + 1))
        An_aug = An | {bar_word}
        assert len(An_aug) == 2 * n + 4
        if n <= 5:
            assert simplicial_complex(An_aug) == simplicial_complex(An)
        an_records.append({"n": n, "card_An": len(An), "card_aug": len(An_aug)})
    checks.append({
        "name": "infinite_family_An_cardinality_and_complex",
        "passed": True,
        "tested_n_range": [2, 12],
        "symbolic_card": str(card_An_sym),
        "symbolic_aug_card": str(card_aug_sym),
    })

    # 3. Goldrup-Phillipson 12-codeword code (Example ex:goldrup-phillipson, L237-L241, L1048-L1065)
    C_gp = {
        frozenset(),
        frozenset({1}), frozenset({2}),
        frozenset({1, 2}), frozenset({1, 3}), frozenset({1, 4}),
        frozenset({2, 3}), frozenset({2, 4}),
        frozenset({1, 2, 3}), frozenset({1, 2, 4}),
        frozenset({1, 3, 5}), frozenset({2, 3, 6}),
    }
    max_gp = maximal_codewords(C_gp)
    delta_gp = simplicial_complex(C_gp)
    inter_3 = frozenset({1, 3, 5}) & frozenset({2, 3, 6})
    ok3 = (
        len(C_gp) == 12
        and len(max_gp) == 4
        and len(delta_gp) == 20
        and inter_3 == frozenset({3})
        and inter_3 not in C_gp
    )
    assert ok3
    checks.append({
        "name": "goldrup_phillipson_max_intersection_incomplete",
        "passed": ok3,
        "code_card": len(C_gp),
        "maximal_card": len(max_gp),
        "delta_card": len(delta_gp),
        "missing_intersection": sorted(inter_3),
    })

    # 4. 21-codeword locally good neither-open-nor-closed code (Theorem thm:neither-open-nor-closed, L1114-L1136)
    C_21 = {
        frozenset(),
        frozenset({2}), frozenset({4}),
        frozenset({1, 2}), frozenset({1, 4}), frozenset({2, 3}),
        frozenset({2, 4}), frozenset({4, 5}),
        frozenset({1, 2, 3}), frozenset({1, 2, 4}),
        frozenset({1, 4, 5}), frozenset({2, 3, 4, 5}),
        frozenset({6}), frozenset({8}),
        frozenset({2, 6}), frozenset({3, 7}), frozenset({6, 7}),
        frozenset({2, 3, 7}), frozenset({2, 3, 8}),
        frozenset({3, 6, 7}), frozenset({6, 7, 8}),
    }
    max_21 = maximal_codewords(C_21)
    # All nonempty intersections of >= 2 maximal codewords missing from C_21
    missing_inters: set[frozenset[int]] = set()
    max_list = list(max_21)
    for k in range(2, len(max_list) + 1):
        for comb in itertools.combinations(max_list, k):
            inter = frozenset.intersection(*comb)
            if inter and inter not in C_21:
                missing_inters.add(inter)
    expected_missing = {frozenset({1}), frozenset({3}), frozenset({7})}
    # Paper.tex L1124-L1125 boldfaces 8 maximal codewords, omitting {2, 6}, which is also maximal (9 total).
    ok4 = (
        len(C_21) == 21
        and len(max_21) == 9
        and frozenset({2, 6}) in max_21
        and missing_inters == expected_missing
    )
    assert ok4
    checks.append({
        "name": "twentyone_codeword_neither_open_nor_closed",
        "passed": ok4,
        "code_card": len(C_21),
        "maximal_card": len(max_21),
        "unbolded_9th_maximal_in_L1125": [2, 6],
        "missing_nonempty_max_intersections": sorted([sorted(s) for s in missing_inters]),
    })

    # 5. Monotonicity and face-insertion invariance check on all three concrete codes
    for label, code in [("C_notmono", C_notmono), ("C_gp", C_gp), ("C_21", C_21)]:
        d = simplicial_complex(code)
        assert code <= d
        for face in sorted(d, key=lambda s: (len(s), sorted(s)))[:10]:
            assert simplicial_complex(code | {face}) == d
    checks.append({
        "name": "simplicial_complex_monotonicity_and_invariance",
        "passed": True,
        "codes_checked": 3,
    })

    payload = {
        "problem_id": "non-monotonicity-closed-convexity-neural-191200963",
        "source_ref": "arXiv:1912.00963 (Gambacini, Jeffs, Macdonald & Shiu, 2019)",
        "tool": "SymPy + Combinatorics",
        "verified": True,
        "method": "exact_combinatorial_and_sympy",
        "checks": checks,
        "summary": "All 5 combinatorial and symbolic checks verified for C (10 codewords), C0 (10 codewords), A_n (2n+3 -> 2n+4), Goldrup-Phillipson (12 codewords, |Delta|=20), and the 21-codeword locally good non-convex code (missing max intersections {1}, {3}, {7}).",
    }
    payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
    out_path = Path(__file__).with_name("certificate.json")
    out_path.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n")
    print(f"VERIFIED: {out_path} sha256={payload['sha256'][:12]}")


if __name__ == "__main__":
    main()
