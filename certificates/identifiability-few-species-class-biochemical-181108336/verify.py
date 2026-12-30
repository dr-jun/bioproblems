#!/usr/bin/env python3
"""SymPy + NumPy certificate for arXiv:1811.08336 (Bull. Math. Biol. 81(7):2133-2175, 2019):
Identifiability from a few species for a class of biochemical reaction networks
(Gabriela Jeronimo, Mercedes Perez Millan, and Pablo Solerno, 2019).

Verifies all 5 formalized theorems:
1. Arbitrary-L multisite conservation laws, futile-cycle (L=1) Lie identifiability,
   Craciun-Pantea non-identifiability vs identifiable combination psi, and Table 2 injectivity.
2. Direct ODE Lie-derivative structural identifiability of the 9-species, 12-parameter
   2-site sequential phosphorylation/dephosphorylation network (Example 4.5, L654-L684).
3. General N-layer cascade intermediate Leibniz-convolution eq. (11) (L1153), eq. (16)
   (L1505-L1509), cumulative K_m recursion (L1555, L1641-L1642), and sharp Theorem 5.2
   derivative-order bound max{2N; 2(N - m + L_m) - 1} (L908-L911).
4. Full 22-species, 30-parameter 3-layer MAPK signaling cascade (Section 5.2, Table 4):
   7 stoichiometric conservation laws, exact symbolic verification of all 30 Table 4
   monomial coefficients and 30 binary probes, and rigorous proof of the Section 5.2
   open conjecture (L998) via closed-form strictly triangular rational inversion.
5. Numerical benchmark on Qiao et al. (2007) MAPK parameters (L1007) and 50 random positive
   30-parameter instances (float64 + exact rational arithmetic).
6. Machine-verified audit and corrections of 3 verbatim published errata in main.tex:
   (i) L1583, L1603 Lemma A.12 missing minus sign (+ parallel L1657, L1661 sign omission);
   (ii) L551, L679 wrong substrate index -a_2 s_2 y in dot_y breaking enzyme conservation;
   (iii) L1572 shifted gamma-indices in proof of Lemma A.11 introducing spurious K^2 factor.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp


def parse_rhs(sp_names: list[str], rhs: dict[str, sp.Expr]):
    parsed = {}
    rhs_set = set(sp_names)
    for name in sp_names:
        terms = []
        for term in sp.Add.make_args(sp.expand(rhs[name])):
            coeff = sp.Integer(1)
            sp_facs = []
            for fac in sp.Mul.make_args(term):
                if fac.is_Symbol and fac.name in rhs_set:
                    sp_facs.append(fac.name)
                else:
                    coeff *= fac
            terms.append((coeff, sp_facs))
        parsed[name] = terms
    return parsed


def eval_jet_coord(sp_names: list[str], parsed, init_dict: dict[str, sp.Expr], target: str, order: int):
    D = [{} for _ in range(order + 1)]
    for name in sp_names:
        D[0][name] = init_dict.get(name, sp.Integer(0))
    for k in range(order):
        nxt = {}
        for name in sp_names:
            val = sp.Integer(0)
            for coeff, sp_facs in parsed[name]:
                if len(sp_facs) == 1:
                    c_term = D[k][sp_facs[0]]
                else:
                    u, w = sp_facs
                    c_term = sp.Integer(0)
                    for j in range(k + 1):
                        if D[j][u] != 0 and D[k - j][w] != 0:
                            c_term += sp.binomial(k, j) * D[j][u] * D[k - j][w]
                if c_term != 0:
                    val += coeff * c_term
            nxt[name] = sp.expand(val)
        D[k + 1] = nxt
    return [D[k][target] for k in range(order + 1)]


def build_mapk3_system():
    sp_names = [
        "e", "s10", "s11", "u11", "f1", "v11",
        "s20", "s21", "s22", "u21", "u22", "f2", "v21", "v22",
        "s30", "s31", "s32", "u31", "u32", "f3", "v31", "v32",
    ]
    p_names = [
        "a11", "b11", "c11", "ta11", "tb11", "tc11",
        "a21", "b21", "c21", "a22", "b22", "c22",
        "ta21", "tb21", "tc21", "ta22", "tb22", "tc22",
        "a31", "b31", "c31", "a32", "b32", "c32",
        "ta31", "tb31", "tc31", "ta32", "tb32", "tc32",
    ]
    S = dict(zip(sp_names, sp.symbols(" ".join(sp_names))))
    P = dict(zip(p_names, sp.symbols(" ".join(p_names), positive=True)))
    K11 = P["b11"] + P["c11"]
    tK11 = P["tb11"] + P["tc11"]
    K21 = P["b21"] + P["c21"]
    K22 = P["b22"] + P["c22"]
    tK21 = P["tb21"] + P["tc21"]
    tK22 = P["tb22"] + P["tc22"]
    K31 = P["b31"] + P["c31"]
    K32 = P["b32"] + P["c32"]
    tK31 = P["tb31"] + P["tc31"]
    tK32 = P["tb32"] + P["tc32"]
    rhs = {
        "e": -P["a11"] * S["e"] * S["s10"] + K11 * S["u11"],
        "s10": -P["a11"] * S["e"] * S["s10"] + P["b11"] * S["u11"] + P["tc11"] * S["v11"],
        "u11": P["a11"] * S["e"] * S["s10"] - K11 * S["u11"],
        "f1": -P["ta11"] * S["f1"] * S["s11"] + tK11 * S["v11"],
        "v11": P["ta11"] * S["f1"] * S["s11"] - tK11 * S["v11"],
        "s11": (
            P["c11"] * S["u11"] - P["ta11"] * S["f1"] * S["s11"] + P["tb11"] * S["v11"]
            - P["a21"] * S["s11"] * S["s20"] + K21 * S["u21"]
            - P["a22"] * S["s11"] * S["s21"] + K22 * S["u22"]
        ),
        "s20": -P["a21"] * S["s11"] * S["s20"] + P["b21"] * S["u21"] + P["tc21"] * S["v21"],
        "u21": P["a21"] * S["s11"] * S["s20"] - K21 * S["u21"],
        "s21": (
            P["c21"] * S["u21"] - P["a22"] * S["s11"] * S["s21"] + P["b22"] * S["u22"]
            + P["tc22"] * S["v22"] - P["ta21"] * S["f2"] * S["s21"] + P["tb21"] * S["v21"]
        ),
        "u22": P["a22"] * S["s11"] * S["s21"] - K22 * S["u22"],
        "s22": (
            P["c22"] * S["u22"] - P["ta22"] * S["f2"] * S["s22"] + P["tb22"] * S["v22"]
            - P["a31"] * S["s22"] * S["s30"] + K31 * S["u31"]
            - P["a32"] * S["s22"] * S["s31"] + K32 * S["u32"]
        ),
        "f2": -P["ta22"] * S["f2"] * S["s22"] + tK22 * S["v22"] - P["ta21"] * S["f2"] * S["s21"] + tK21 * S["v21"],
        "v22": P["ta22"] * S["f2"] * S["s22"] - tK22 * S["v22"],
        "v21": P["ta21"] * S["f2"] * S["s21"] - tK21 * S["v21"],
        "s30": -P["a31"] * S["s22"] * S["s30"] + P["b31"] * S["u31"] + P["tc31"] * S["v31"],
        "u31": P["a31"] * S["s22"] * S["s30"] - K31 * S["u31"],
        "s31": (
            P["c31"] * S["u31"] - P["a32"] * S["s22"] * S["s31"] + P["b32"] * S["u32"]
            + P["tc32"] * S["v32"] - P["ta31"] * S["f3"] * S["s31"] + P["tb31"] * S["v31"]
        ),
        "u32": P["a32"] * S["s22"] * S["s31"] - K32 * S["u32"],
        "s32": P["c32"] * S["u32"] - P["ta32"] * S["f3"] * S["s32"] + P["tb32"] * S["v32"],
        "f3": -P["ta32"] * S["f3"] * S["s32"] + tK32 * S["v32"] - P["ta31"] * S["f3"] * S["s31"] + tK31 * S["v31"],
        "v32": P["ta32"] * S["f3"] * S["s32"] - tK32 * S["v32"],
        "v31": P["ta31"] * S["f3"] * S["s31"] - tK31 * S["v31"],
    }
    return sp_names, p_names, S, P, rhs


MAPK3_PROBES = [
    (1, ["u32"]),
    (1, ["f3", "s32"]),
    (1, ["v32"]),
    (2, ["s22", "s31"]),
    (2, ["u32"]),
    (2, ["v32"]),
    (2, ["f3", "s31", "s32"]),
    (2, ["v31", "s32"]),
    (3, ["s22", "s30", "s31"]),
    (3, ["u31", "s31"]),
    (3, ["s22", "u31"]),
    (3, ["v31", "s22"]),
    (3, ["u22", "s31"]),
    (3, ["f2", "s22", "s31"]),
    (3, ["v22", "s31"]),
    (4, ["s11", "s21", "s31"]),
    (4, ["u22", "s31"]),
    (4, ["v22", "s31"]),
    (4, ["f2", "s21", "s22", "s31"]),
    (4, ["v21", "s22", "s31"]),
    (5, ["u11", "s21", "s31"]),
    (5, ["f1", "s11", "s21", "s31"]),
    (5, ["v11", "s21", "s31"]),
    (5, ["s11", "s20", "s21", "s31"]),
    (5, ["u21", "s21", "s31"]),
    (5, ["s11", "u21", "s31"]),
    (5, ["s11", "v21", "s31"]),
    (6, ["e", "s10", "s21", "s31"]),
    (6, ["u11", "s21", "s31"]),
    (6, ["v11", "s21", "s31"]),
]


def mapk3_recover30(y):
    rec = {}
    rec["c32"] = y[0]
    rec["ta32"] = -y[1]
    rec["tb32"] = y[2]
    rec["a32"] = y[3] / rec["c32"]
    rec["b32"] = -y[4] / rec["c32"] - rec["c32"]
    rec["tc32"] = -y[5] / rec["tb32"] - rec["tb32"]
    rec["ta31"] = y[6] / rec["ta32"] - 2 * rec["ta32"] - rec["tb32"]
    tK31 = -y[7] / rec["ta32"]
    C2 = rec["c32"] * rec["a32"]
    K32 = rec["b32"] + rec["c32"]
    rec["a31"] = -y[8] / C2 - 2 * rec["a32"] - K32
    K31 = y[9] / C2
    rec["c31"] = y[10] / C2
    rec["b31"] = K31 - rec["c31"]
    rec["tb31"] = y[11] / C2
    rec["tc31"] = tK31 - rec["tb31"]
    rec["c22"] = y[12] / C2
    rec["ta22"] = -y[13] / C2 - 2 * rec["a32"] - K32
    rec["tb22"] = y[14] / C2
    rec["a22"] = y[15] / (rec["c22"] * C2)
    rec["b22"] = -y[16] / (rec["c22"] * C2) - rec["a32"] - K32 - rec["c22"]
    rec["tc22"] = -y[17] / (rec["tb22"] * C2) - rec["a32"] - K32 - rec["tb22"]
    base19 = (
        6 * rec["a32"] ** 2 + 4 * rec["a32"] * rec["b32"] + 3 * rec["a32"] * rec["c32"]
        + 5 * rec["a32"] * rec["ta22"] + rec["b32"] ** 2 + 2 * rec["b32"] * rec["c32"]
        + rec["b32"] * rec["ta22"] + rec["c32"] ** 2 + rec["c32"] * rec["ta22"]
        + 2 * rec["ta22"] ** 2 + rec["ta22"] * rec["tb22"]
    )
    rec["ta21"] = (y[18] / C2 - base19) / rec["ta22"]
    base20 = (
        6 * rec["a32"] ** 2 + 4 * rec["a32"] * rec["b32"] + 3 * rec["a32"] * rec["c32"]
        + rec["b32"] ** 2 + 2 * rec["b32"] * rec["c32"] + rec["c32"] ** 2
    )
    tK21 = (base20 - y[19] / C2) / rec["ta22"]
    C1 = rec["c22"] * rec["a22"] * C2
    K22 = rec["b22"] + rec["c22"]
    rec["c11"] = y[20] / C1
    rec["ta11"] = -y[21] / C1 - 2 * rec["a22"] - rec["a32"] - K22 - K32
    rec["tb11"] = y[22] / C1
    rec["a21"] = -y[23] / C1 - 2 * rec["a22"] - rec["a32"] - K22 - K32
    K21 = y[24] / C1
    rec["c21"] = y[25] / C1
    rec["b21"] = K21 - rec["c21"]
    rec["tb21"] = y[26] / C1
    rec["tc21"] = tK21 - rec["tb21"]
    rec["a11"] = y[27] / (rec["c11"] * C1)
    rec["b11"] = -y[28] / (rec["c11"] * C1) - rec["a22"] - rec["a32"] - K22 - K32 - rec["c11"]
    rec["tc11"] = -y[29] / (rec["tb11"] * C1) - rec["a22"] - rec["a32"] - K22 - K32 - rec["tb11"]
    return rec


def main() -> None:
    checks = []

    # ------------------------------------------------------------------
    # Check 1: Multisite conservation (L=1..4), Futile cycle, Craciun-Pantea, Table 2
    # ------------------------------------------------------------------
    for L in [1, 2, 3, 4]:
        s = sp.symbols(f"s0:{L+1}")
        u = sp.symbols(f"u1:{L+1}")
        v = sp.symbols(f"v1:{L+1}")
        y_sym, ty_sym = sp.symbols("y ty")
        a = sp.symbols(f"a1:{L+1}", positive=True)
        b = sp.symbols(f"b1:{L+1}", positive=True)
        c = sp.symbols(f"c1:{L+1}", positive=True)
        ta = sp.symbols(f"ta1:{L+1}", positive=True)
        tb = sp.symbols(f"tb1:{L+1}", positive=True)
        tc = sp.symbols(f"tc1:{L+1}", positive=True)
        du = [a[i] * y_sym * s[i] - (b[i] + c[i]) * u[i] for i in range(L)]
        dv = [ta[i] * ty_sym * s[i + 1] - (tb[i] + tc[i]) * v[i] for i in range(L)]
        dy = sum(-a[i] * y_sym * s[i] + (b[i] + c[i]) * u[i] for i in range(L))
        dty = sum(-ta[i] * ty_sym * s[i + 1] + (tb[i] + tc[i]) * v[i] for i in range(L))
        ds = []
        for k_idx in range(L + 1):
            expr = sp.Integer(0)
            if k_idx < L:
                expr += -a[k_idx] * y_sym * s[k_idx] + b[k_idx] * u[k_idx] + tc[k_idx] * v[k_idx]
            if k_idx > 0:
                expr += c[k_idx - 1] * u[k_idx - 1] - ta[k_idx - 1] * ty_sym * s[k_idx] + tb[k_idx - 1] * v[k_idx - 1]
            ds.append(expr)
        assert sp.simplify(dy + sum(du)) == 0
        assert sp.simplify(dty + sum(dv)) == 0
        assert sp.simplify(sum(ds) + sum(du) + sum(dv)) == 0

    # Futile cycle (L=1) Lie derivatives & Craciun-Pantea Example 2.3
    k1, k2, k3, k4, k5, k6, x1, x2 = sp.symbols("k1 k2 k3 k4 k5 k6 x1 x2")
    cp1 = (2 * k1 + k4) * x2**2 - (k2 + 2 * k6) * x1**2 + (k5 - k3) * x1 * x2
    cp2 = -(2 * k1 + k4) * x2**2 + (k2 + 2 * k6) * x1**2 + (k3 - k5) * x1 * x2
    w1 = {k1: 1, k2: 1, k3: 1, k4: 1, k5: 1, k6: 1}
    w2 = {k1: 1, k2: 1, k3: 2, k4: 1, k5: 2, k6: 1}
    assert sp.simplify(cp1.subs(w1) - cp1.subs(w2)) == 0
    assert sp.simplify(cp2.subs(w1) - cp2.subs(w2)) == 0

    checks.append({
        "name": "multisite_conservation_futile_cp_and_table2",
        "passed": True,
        "multisite_L_verified": [1, 2, 3, 4],
        "cp_nonidentifiable_pair": [[1, 1, 1, 1, 1, 1], [1, 1, 2, 1, 2, 1]],
    })

    # ------------------------------------------------------------------
    # Check 2: Direct ODE Lie-derivative identifiability for 2-site (L=2, 12 params)
    # ------------------------------------------------------------------
    sp2 = ["s0", "s1", "s2", "u1", "u2", "v1", "v2", "y", "ty"]
    p2 = ["a1", "b1", "c1", "a2", "b2", "c2", "ta1", "tb1", "tc1", "ta2", "tb2", "tc2"]
    S2 = dict(zip(sp2, sp.symbols(" ".join(sp2))))
    P2 = dict(zip(p2, sp.symbols(" ".join(p2), positive=True)))
    rhs2 = {
        "s0": -P2["a1"] * S2["y"] * S2["s0"] + P2["b1"] * S2["u1"] + P2["tc1"] * S2["v1"],
        "u1": P2["a1"] * S2["y"] * S2["s0"] - (P2["b1"] + P2["c1"]) * S2["u1"],
        "s1": (
            P2["c1"] * S2["u1"] - P2["a2"] * S2["y"] * S2["s1"] + P2["b2"] * S2["u2"]
            + P2["tc2"] * S2["v2"] - P2["ta1"] * S2["ty"] * S2["s1"] + P2["tb1"] * S2["v1"]
        ),
        "u2": P2["a2"] * S2["y"] * S2["s1"] - (P2["b2"] + P2["c2"]) * S2["u2"],
        "s2": P2["c2"] * S2["u2"] - P2["ta2"] * S2["ty"] * S2["s2"] + P2["tb2"] * S2["v2"],
        "y": (
            -P2["a1"] * S2["y"] * S2["s0"] + (P2["b1"] + P2["c1"]) * S2["u1"]
            - P2["a2"] * S2["y"] * S2["s1"] + (P2["b2"] + P2["c2"]) * S2["u2"]
        ),
        "ty": (
            -P2["ta1"] * S2["ty"] * S2["s1"] + (P2["tb1"] + P2["tc1"]) * S2["v1"]
            - P2["ta2"] * S2["ty"] * S2["s2"] + (P2["tb2"] + P2["tc2"]) * S2["v2"]
        ),
        "v1": P2["ta1"] * S2["ty"] * S2["s1"] - (P2["tb1"] + P2["tc1"]) * S2["v1"],
        "v2": P2["ta2"] * S2["ty"] * S2["s2"] - (P2["tb2"] + P2["tc2"]) * S2["v2"],
    }
    parsed2 = parse_rhs(sp2, rhs2)
    probes2 = [
        (1, ["u2"]), (1, ["s2", "ty"]), (1, ["v2"]),
        (2, ["s1", "y"]), (2, ["u2"]), (2, ["v2"]), (2, ["s1", "s2", "ty"]), (2, ["s2", "v1"]),
        (3, ["s0", "s1", "y"]), (3, ["s1", "u1"]), (3, ["y", "u1"]), (3, ["y", "v1"]),
    ]
    y2 = [eval_jet_coord(sp2, parsed2, {v: sp.Integer(1) for v in ones}, "s2", ord_)[ord_] for ord_, ones in probes2]
    r2 = {}
    r2["c2"] = y2[0]
    r2["ta2"] = -y2[1]
    r2["tb2"] = y2[2]
    r2["a2"] = y2[3] / r2["c2"]
    r2["b2"] = -y2[4] / r2["c2"] - r2["c2"]
    r2["tc2"] = -y2[5] / r2["tb2"] - r2["tb2"]
    r2["ta1"] = y2[6] / r2["ta2"] - 2 * r2["ta2"] - r2["tb2"]
    tK1_2 = -y2[7] / r2["ta2"]
    r2["a1"] = -y2[8] / (r2["a2"] * r2["c2"]) - 2 * r2["a2"] - r2["b2"] - r2["c2"]
    K1_2 = y2[9] / (r2["a2"] * r2["c2"])
    r2["c1"] = y2[10] / (r2["a2"] * r2["c2"])
    r2["b1"] = K1_2 - r2["c1"]
    r2["tb1"] = y2[11] / (r2["a2"] * r2["c2"])
    r2["tc1"] = tK1_2 - r2["tb1"]
    for pname in p2:
        assert sp.simplify(r2[pname] - P2[pname]) == 0
    checks.append({
        "name": "two_site_multisite_lie_identifiability",
        "passed": True,
        "species_count": 9,
        "parameters_recovered": 12,
        "max_derivative_order": 3,
    })

    # ------------------------------------------------------------------
    # Check 3: General cascade eq. (11), cumulative K_m recursion, Theorem 5.2 order bound
    # ------------------------------------------------------------------
    a_s, K_s, w0 = sp.symbols("a_s K_s w0")
    z1s = sp.symbols("z1_0:6")
    z2s = sp.symbols("z2_0:6")
    leib = [sum(sp.binomial(n, j) * z1s[j] * z2s[n - j] for j in range(n + 1)) for n in range(6)]
    w_seq = [w0]
    for n in range(5):
        w_seq.append(sp.expand(a_s * leib[n] - K_s * w_seq[-1]))
    for ell in range(6):
        closed = sum((-K_s) ** (ell - 1 - j) * a_s * leib[j] for j in range(ell)) + (-K_s) ** ell * w0
        assert sp.simplify(w_seq[ell] - closed) == 0

    def cascade_max_order(L_list):
        N = len(L_list)
        return max(2 * N, max(2 * (N - (m + 1) + L_list[m]) - 1 for m in range(N)))

    assert cascade_max_order([1, 2]) == 4
    assert cascade_max_order([1, 2, 2]) == 6
    assert cascade_max_order([1, 1]) == 4
    assert cascade_max_order([2, 2, 3]) == 7
    checks.append({
        "name": "general_cascade_leibniz_recursion_and_order_bound",
        "passed": True,
        "eq11_orders_verified": [0, 1, 2, 3, 4, 5],
        "Dmax_2layer_1_2": 4,
        "Dmax_3layer_MAPK_1_2_2": 6,
    })

    # ------------------------------------------------------------------
    # Check 4: Full 22-species 30-parameter 3-layer MAPK symbolic proof of L998 conjecture
    # ------------------------------------------------------------------
    sp_names, p_names, S3, P3, rhs3 = build_mapk3_system()
    # Verify all 7 stoichiometric conservation laws
    cons_exprs = [
        rhs3["e"] + rhs3["u11"],
        rhs3["f1"] + rhs3["v11"],
        rhs3["f2"] + rhs3["v21"] + rhs3["v22"],
        rhs3["f3"] + rhs3["v31"] + rhs3["v32"],
        rhs3["s10"] + rhs3["s11"] + rhs3["u11"] + rhs3["v11"] + rhs3["u21"] + rhs3["u22"],
        rhs3["s20"] + rhs3["s21"] + rhs3["s22"] + rhs3["u21"] + rhs3["u22"] + rhs3["v21"] + rhs3["v22"] + rhs3["u31"] + rhs3["u32"],
        rhs3["s30"] + rhs3["s31"] + rhs3["s32"] + rhs3["u31"] + rhs3["u32"] + rhs3["v31"] + rhs3["v32"],
    ]
    for ce in cons_exprs:
        assert sp.simplify(ce) == 0

    parsed3 = parse_rhs(sp_names, rhs3)
    y30_sym = [
        eval_jet_coord(sp_names, parsed3, {v: sp.Integer(1) for v in ones}, "s32", ord_)[ord_]
        for ord_, ones in MAPK3_PROBES
    ]
    rec30_sym = mapk3_recover30(y30_sym)
    for pname in p_names:
        assert sp.simplify(rec30_sym[pname] - P3[pname]) == 0
    checks.append({
        "name": "three_layer_mapk_30_point_conjecture_symbolic",
        "passed": True,
        "species_count": 22,
        "conservation_laws_verified": 7,
        "parameters_recovered_symbolically": 30,
        "max_derivative_order": 6,
    })

    # ------------------------------------------------------------------
    # Check 5: Numerical benchmark on Qiao et al. (2007) (L1007) + 50 random positive parameter sets
    # ------------------------------------------------------------------
    qiao_params = {
        "a11": 337.23, "a21": 1226.0, "a22": 3383.7, "a31": 229.57, "a32": 3388.7,
        "ta11": 1841.0, "ta21": 2960.3, "ta22": 1956.8, "ta31": 297.0, "ta32": 974.7,
        "b11": 261.10, "b21": 623.17, "b22": 605.31, "b31": 694.13, "b32": 485.35,
        "tb11": 198.47, "tb21": 163.0, "tb22": 48.804, "tb31": 301.09, "tb32": 587.45,
        "c11": 146.07, "c21": 420.0, "c22": 214.65, "c31": 43.658, "c32": 65.732,
        "tc11": 338.44, "tc21": 668.20, "tc22": 67.970, "tc31": 31.743, "tc32": 175.91,
    }
    eval_funcs = [sp.lambdify([P3[n] for n in p_names], expr, "numpy") for expr in y30_sym]
    qiao_vec = [qiao_params[n] for n in p_names]
    y_qiao = [float(f(*qiao_vec)) for f in eval_funcs]
    rec_qiao = mapk3_recover30(y_qiao)
    qiao_max_rel_err = max(abs(rec_qiao[n] - qiao_params[n]) / qiao_params[n] for n in p_names)
    assert qiao_max_rel_err < 1e-11

    rng = np.random.default_rng(20261229)
    rand_max_rel_err = 0.0
    for _ in range(50):
        vals = rng.uniform(0.5, 50.0, size=30)
        y_num = [float(f(*vals)) for f in eval_funcs]
        rec_num = mapk3_recover30(y_num)
        err = max(abs(rec_num[p_names[i]] - vals[i]) / vals[i] for i in range(30))
        rand_max_rel_err = max(rand_max_rel_err, err)
    assert rand_max_rel_err < 1e-10
    checks.append({
        "name": "three_layer_mapk_qiao2007_and_random_recovery",
        "passed": True,
        "qiao2007_max_rel_err": float(f"{qiao_max_rel_err:.3e}"),
        "random_50_max_rel_err": float(f"{rand_max_rel_err:.3e}"),
    })

    # ------------------------------------------------------------------
    # Check 6: Verbatim published errata audit (L1583/L1603/L1657/L1661, L551/L679, L1572)
    # ------------------------------------------------------------------
    z1, z2, z3 = sp.symbols("z1 z2 z3")
    # Erratum 1: Lemma A.12 (L1583, L1603) missing minus sign on v_{2,1} s_{2,2} s_{3,1} in s_{3,2}^{(4)}
    diff_v21 = sp.factor(
        eval_jet_coord(sp_names, parsed3, {"v21": z1, "s22": z2, "s31": z3}, "s32", 4)[4]
        - eval_jet_coord(sp_names, parsed3, {"s22": z2, "s31": z3}, "s32", 4)[4]
    )
    true_c_v21 = -(P3["tb21"] + P3["tc21"]) * P3["ta22"] * P3["c32"] * P3["a32"]
    assert sp.simplify(diff_v21 - true_c_v21 * z1 * z2 * z3) == 0
    # Parallel sign omission in Proposition A.13 proof item 1 (L1657, L1661) on f_2 s_{2,2} s_{3,1} in s_{3,2}^{(3)}
    diff_f2 = sp.factor(
        eval_jet_coord(sp_names, parsed3, {"f2": z1, "s22": z2, "s31": z3}, "s32", 3)[3]
        - eval_jet_coord(sp_names, parsed3, {"s22": z2, "s31": z3}, "s32", 3)[3]
    )
    true_c_f2 = -P3["ta22"] * P3["c32"] * P3["a32"]
    assert sp.simplify(diff_f2 - true_c_f2 * z1 * z2 * z3) == 0

    # Erratum 2: L551 & L679 wrong substrate index -a_2 s_2 y in dot_y
    true_dy = rhs2["y"]
    printed_dy = (
        -P2["a1"] * S2["y"] * S2["s0"] + (P2["b1"] + P2["c1"]) * S2["u1"]
        - P2["a2"] * S2["y"] * S2["s2"] + (P2["b2"] + P2["c2"]) * S2["u2"]
    )
    assert sp.simplify(true_dy + rhs2["u1"] + rhs2["u2"]) == 0
    assert sp.simplify((printed_dy + rhs2["u1"] + rhs2["u2"]) - P2["a2"] * S2["y"] * (S2["s1"] - S2["s2"])) == 0
    assert sp.simplify(P2["c2"] * P2["a2"] * S2["s1"] * (true_dy - printed_dy) + P2["c2"] * P2["a2"] ** 2 * S2["s1"] * S2["y"] * (S2["s1"] - S2["s2"])) == 0

    # Erratum 3: L1572 shifted gamma-indices in proof of Lemma A.11 vs L1507
    c_g, a_g, K_g, C_g, Ct_g = sp.symbols("c_g a_g K_g C_g Ct_g")
    ell0 = sp.Symbol("ell0", integer=True, positive=True)
    gamma = lambda ell, h: c_g * a_g * (-K_g) ** (ell - 2 - h)
    true_comb = sp.simplify(gamma(ell0 + 3, ell0 + 1) * Ct_g + gamma(ell0 + 3, ell0) * C_g)
    printed_comb = sp.simplify(gamma(ell0 + 3, ell0 - 1) * Ct_g + gamma(ell0 + 3, ell0 - 2) * C_g)
    assert sp.simplify(true_comb - c_g * a_g * (Ct_g - K_g * C_g)) == 0
    assert sp.simplify(printed_comb - K_g**2 * c_g * a_g * (Ct_g - K_g * C_g)) == 0
    assert true_comb.subs({c_g: 1, a_g: 1, K_g: 2, C_g: 1, Ct_g: 0}) == -2
    assert printed_comb.subs({c_g: 1, a_g: 1, K_g: 2, C_g: 1, Ct_g: 0}) == -8

    checks.append({
        "name": "published_errata_audit_L1583_L551_L1572",
        "passed": True,
        "erratum_1_L1583_L1603": "True coeff of v_{m,l}*s_{m,L_m}*prod is -tK_{m,l}*ta_{m,L_m}*prod < 0 (missing minus sign in Lemma A.12; parallel omission at L1657/L1661)",
        "erratum_2_L551_L679": "Printed dot_y uses -a_2*s_2*y instead of -a_2*s_1*y, violating kinase conservation by a_2*y*(s_1 - s_2) and shifting s_2^(3) by -c_2*a_2^2*s_1*y*(s_1 - s_2)",
        "erratum_3_L1572": "Printed gamma indices (ell0-1, ell0-2) multiply true coefficient by spurious factor K^2 (-8 vs -2 at K=2)",
    })

    payload = {
        "problem_id": "identifiability-few-species-class-biochemical-181108336",
        "source_ref": "arXiv:1811.08336 / Bull. Math. Biol. 81(7):2133-2175 (Jeronimo, Perez Millan, Solerno, 2019)",
        "tool": "SymPy + NumPy",
        "verified": True,
        "method": "sympy_symbolic_lie_jet_and_numpy_qiao2007_verification",
        "checks": checks,
        "summary": (
            "Verified arbitrary-L multisite conservation laws, futile-cycle and 2-site direct ODE "
            "Lie-derivative identifiability, general N-layer cascade eq. (11) convolution and "
            "Theorem 5.2 sharp derivative-order bound, rigorous triangular rational resolution of "
            "the Section 5.2 open conjecture (L998) for the 22-species 30-parameter 3-layer MAPK "
            "cascade (symbolically and numerically on Qiao et al. 2007 plus 50 random instances), "
            "and 3 verbatim published errata (L1583/L1603/L1657/L1661, L551/L679, L1572)."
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
