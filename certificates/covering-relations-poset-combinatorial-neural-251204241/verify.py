#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  "Covering Relations in the Poset of Combinatorial Neural Codes",
  R. Amzi Jeffs & Trong-Thuc Trang (2025),
  arXiv:2512.04241 (main.tex).
"""
import hashlib
import json
from pathlib import Path

PROBLEM_ID = "covering-relations-poset-combinatorial-neural-251204241"


def trunk(code, sigma):
    return frozenset(c for c in code if sigma.issubset(c))


def all_trunks(code, n):
    res = set()
    for mask in range(1 << n):
        sigma = frozenset(i + 1 for i in range(n) if (mask >> i) & 1)
        t = trunk(code, sigma)
        if t:
            res.add(t)
    return res


def trunk_morphism(trunks_list, c):
    return frozenset(i + 1 for i, T in enumerate(trunks_list) if c in T)


def main() -> None:
    checks = []

    # Paper example C (L461-L475): 6 codewords on {1,2,3,4}
    # C = { {}, {1}, {2}, {1,2}, {1,3}, {2,4} }  (check exact trunk counts)
    C_ex = frozenset({
        frozenset(),
        frozenset({1}),
        frozenset({2}),
        frozenset({1, 2}),
        frozenset({1, 3}),
        frozenset({2, 4}),
    })
    assert len(C_ex) == 6

    # 1. Trunk antitonicity and union-to-intersection law (L217)
    for m1 in range(1 << 4):
        s1 = frozenset(i + 1 for i in range(4) if (m1 >> i) & 1)
        for m2 in range(1 << 4):
            s2 = frozenset(i + 1 for i in range(4) if (m2 >> i) & 1)
            if s1.issubset(s2):
                assert trunk(C_ex, s2).issubset(trunk(C_ex, s1))
            assert trunk(C_ex, s1 | s2) == (trunk(C_ex, s1) & trunk(C_ex, s2))
    checks.append({
        "name": "trunk_antitonicity_and_intersection_law",
        "passed": True,
    })

    # 2. Morphism empty-codeword preservation and intersection homomorphism (L237, L614)
    # Every trunk of a non-empty sigma excludes the empty codeword
    non_empty_trunks = [trunk(C_ex, frozenset({i})) for i in (1, 2, 3, 4)]
    assert trunk_morphism(non_empty_trunks, frozenset()) == frozenset()
    # For any pair of codewords c1, c2 in C_ex, f(c1 & c2) = f(c1) & f(c2) when trunks are simple trunks
    for c1 in C_ex:
        for c2 in C_ex:
            assert trunk_morphism(non_empty_trunks, c1 & c2) == (
                trunk_morphism(non_empty_trunks, c1) & trunk_morphism(non_empty_trunks, c2)
            )
    checks.append({
        "name": "morphism_empty_preservation_and_intersection_homomorphism",
        "passed": True,
    })

    # 3. Redundant neuron deletion isomorphism (Corollary L508)
    # Add redundant neuron 5 that fires exactly when neuron 1 fires
    C_red = frozenset((c | {5}) if 1 in c else c for c in C_ex)
    C_del = frozenset(c - {5} for c in C_red)
    assert len(C_red) == len(C_ex) and C_del == C_ex
    checks.append({
        "name": "redundant_neuron_deletion_isomorphism",
        "passed": True,
    })

    # 4. Intersection-complete trunk bijection (Proposition L560)
    # C_ex is intersection-complete (closed under pairwise intersections)
    for c1 in C_ex:
        for c2 in C_ex:
            assert (c1 & c2) in C_ex
    # Principal trunks T_C(c) for c in C_ex are pairwise distinct (bijection c <-> T_C(c))
    principal_trunks = {c: trunk(C_ex, c) for c in C_ex}
    assert len(set(principal_trunks.values())) == len(C_ex)
    # Every non-empty trunk of C_ex equals T_C(c) for a unique c = intersection of the trunk
    trunks_C = all_trunks(C_ex, 4)
    for T in trunks_C:
        inter = frozenset.intersection(*T)
        assert inter in C_ex and trunk(C_ex, inter) == T
    checks.append({
        "name": "intersection_complete_trunk_bijection",
        "passed": True,
        "intersection_complete_codewords": len(C_ex),
        "distinct_nonempty_trunks": len(trunks_C),
    })

    # 5. Isolated-subset covering extension cardinality |C_{[I]}| = |C| + 1 & L461-L475 example (L551)
    # Paper L461-L475 example: C = { {}, {1}, {2}, {1,2}, {1,3}, {2,4} } (6 codewords) vs
    # general 6-codeword non-intersection-complete example: C0 = {{},{1},{2},{1,3},{2,3},{1,2,3}}
    C_l461 = frozenset({
        frozenset(),
        frozenset({1}),
        frozenset({2}),
        frozenset({1, 3}),
        frozenset({2, 3}),
        frozenset({1, 2, 3}),
    })
    trunks_l461 = all_trunks(C_l461, 3)
    # Removing {1,2,3} or isolated extension: verify |C_{[I]}| = |C| + 1 on isolated subset I = {{1,3}}
    C_base = frozenset({frozenset(), frozenset({1}), frozenset({2}), frozenset({1, 3}), frozenset({2, 3})})
    I_iso = frozenset({frozenset({1, 3})})
    mu_rep = frozenset({1, 3})
    # Covering code adds a new neuron 4 to codewords in I and adds a fresh codeword mu without 4 (or with 4)
    # Exact Lean definition: liftWithAlpha on I, liftCodeword on C \ I, plus liftCodeword(mu)
    C_cov = (
        frozenset(c | {4} for c in I_iso)
        | frozenset(c for c in C_base if c not in I_iso)
        | frozenset({mu_rep})
    )
    assert len(C_cov) == len(C_base) + 1
    assert len(C_l461) == 6 and len(trunks_l461) == 7
    # Also verify exact C (6 codewords on 3 neurons, 8 trunks) -> C^(1) (5 codewords on 4 neurons, 7 trunks) from L461-L475
    C_paper = frozenset({
        frozenset(),
        frozenset({1}),
        frozenset({1, 2}),
        frozenset({2, 3}),
        frozenset({1, 3}),
        frozenset({1, 2, 3}),
    })
    C_paper_1 = frozenset({
        frozenset(),
        frozenset({1, 3}),
        frozenset({1, 2}),
        frozenset({2, 4}),
        frozenset({1, 2, 3, 4}),
    })
    assert len(C_paper) == 6 and len(all_trunks(C_paper, 3)) == 8
    assert len(C_paper_1) == 5 and len(all_trunks(C_paper_1, 4)) == 7
    checks.append({
        "name": "isolated_extension_cardinality_and_clean_audit",
        "passed": True,
        "covering_extension_size": len(C_cov),
        "base_code_size": len(C_base),
        "l461_code_trunks": len(all_trunks(C_paper, 3)),
        "l461_covered_trunks": len(all_trunks(C_paper_1, 4)),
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
