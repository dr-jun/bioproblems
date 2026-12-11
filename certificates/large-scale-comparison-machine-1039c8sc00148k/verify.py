#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: ChEMBL Large-Scale Virtual Assay ML Benchmark
Problem ID: large-scale-comparison-machine-1039c8sc00148k
Source: Mayr A, Klambauer G, Unterthiner T, Steijaert M, Wegner JK, Ceulemans H,
        Clevert DA, Hochreiter S (2018), Chemical Science 9:5441-5451 (PMC6011237).
"""
import hashlib
import itertools
import json
from pathlib import Path
import sympy as sp


def exact_mw_kernel(a: sp.Rational, b: sp.Rational) -> sp.Rational:
    if b < a:
        return sp.Rational(1)
    if a == b:
        return sp.Rational(1, 2)
    return sp.Rational(0)


def exact_roc_auc(s_pos: list[sp.Rational], s_neg: list[sp.Rational]) -> sp.Rational:
    total = sum(exact_mw_kernel(a, b) for a in s_pos for b in s_neg)
    return total / (len(s_pos) * len(s_neg))


def main() -> None:
    # 1. Laplacian-adjusted Naive Bayes feature weights (Methods: Naive bayes statistics;
    #    Xia et al. 2004, J. Med. Chem. 47:4463-4470, Ref. 68; Pipeline Pilot)
    A, B, p, K = sp.symbols("A B p K", positive=True)
    P_corr = (A + p * K) / (B + K)
    w_nb = sp.log(P_corr / p)
    lor = sp.log((P_corr * (1 - p)) / ((1 - P_corr) * p))

    # Exact Pipeline Pilot specialization at K = 1 / p
    pp_ratio = sp.simplify((P_corr / p).subs(K, 1 / p) - (A + 1) / (p * B + 1))
    assert pp_ratio == 0

    # Exact zero under statistical independence A = p * B
    assert sp.simplify(w_nb.subs(A, p * B)) == 0
    assert sp.simplify(lor.subs(A, p * B)) == 0

    # Exact positive partial derivatives wrt active count A
    dw_dA = sp.simplify(sp.diff(w_nb, A) - 1 / (A + p * K))
    dlor_dA = sp.simplify(
        sp.diff(lor, A) - (1 / (A + p * K) + 1 / (B - A + (1 - p) * K))
    )
    assert dw_dA == 0
    assert dlor_dA == 0

    # Concrete ChEMBL rare-active witness: p = 1/100, K = 100 (= 1/p), B = 200
    p_val, K_val, B_val = sp.Rational(1, 100), sp.Rational(100), sp.Rational(200)
    pcorr_indep = P_corr.subs({A: 2, B: B_val, p: p_val, K: K_val})
    pcorr_enrich = P_corr.subs({A: 20, B: B_val, p: p_val, K: K_val})
    assert pcorr_indep == sp.Rational(1, 100)
    assert sp.simplify(w_nb.subs({A: 2, B: B_val, p: p_val, K: K_val})) == 0
    assert pcorr_enrich == sp.Rational(7, 100)
    assert sp.simplify(w_nb.subs({A: 20, B: B_val, p: p_val, K: K_val}) - sp.log(7)) == 0
    assert sp.simplify(
        lor.subs({A: 20, B: B_val, p: p_val, K: K_val}) - sp.log(sp.Rational(231, 31))
    ) == 0

    # 2. Exact ROC-AUC / Mann-Whitney U [0, 1] bounds, inversion symmetry & sigmoid invariance
    #    (Results, citing Hanley & McNeil 1982, Radiology 143:29-36, Ref. 50)
    s_pos_1 = [sp.Rational(9, 10), sp.Rational(4, 10)]
    s_neg_1 = [sp.Rational(6, 10), sp.Rational(2, 10)]
    auc_1 = exact_roc_auc(s_pos_1, s_neg_1)
    assert auc_1 == sp.Rational(3, 4)
    assert exact_roc_auc([-x for x in s_pos_1], [-y for y in s_neg_1]) == 1 - auc_1
    assert exact_roc_auc(s_neg_1, s_pos_1) == 1 - auc_1

    # Tie-handling test case
    s_pos_2 = [sp.Rational(4, 5), sp.Rational(1, 2), sp.Rational(1, 5)]
    s_neg_2 = [sp.Rational(1, 2), sp.Rational(1, 2), sp.Rational(1, 10)]
    auc_2 = exact_roc_auc(s_pos_2, s_neg_2)
    assert auc_2 == sp.Rational(2, 3)
    assert exact_roc_auc([-x for x in s_pos_2], [-y for y in s_neg_2]) == 1 - auc_2
    assert exact_roc_auc(s_neg_2, s_pos_2) == 1 - auc_2

    # Constant predictor gives exact 1/2, perfect separation gives 1, total inversion gives 0
    assert exact_roc_auc([sp.Rational(1, 3)] * 3, [sp.Rational(1, 3)] * 4) == sp.Rational(1, 2)
    assert exact_roc_auc([sp.Rational(9, 10), sp.Rational(8, 10)], [sp.Rational(3, 10), sp.Rational(1, 10)]) == 1
    assert exact_roc_auc([sp.Rational(1, 10), sp.Rational(2, 10)], [sp.Rational(8, 10), sp.Rational(9, 10)]) == 0

    # FNN logistic sigmoid output (Methods: Deep learning) is strictly increasing: d/dz sigma(z) = sigma(z)(1-sigma(z)) > 0
    z = sp.Symbol("z", real=True)
    sigma = 1 / (1 + sp.exp(-z))
    assert sp.simplify(sp.diff(sigma, z) - sigma * (1 - sigma)) == 0
    # Verify exact AUC preservation under sigmoid transformation
    sig_pos_2 = [sigma.subs(z, x) for x in s_pos_2]
    sig_neg_2 = [sigma.subs(z, y) for y in s_neg_2]
    auc_2_sig = sum(
        sp.Rational(1) if (a - b).evalf() > 0 else (sp.Rational(1, 2) if a == b else sp.Rational(0))
        for a in sig_pos_2
        for b in sig_neg_2
    ) / (len(sig_pos_2) * len(sig_neg_2))
    assert auc_2_sig == auc_2

    # 3. Binary double-error parity identity & Table 2 (22 matched ChEMBL assay pairs) discordance bounds
    for v, s, t in itertools.product((0, 1), repeat=3):
        d_vt = int(v != t)
        d_vs = int(v != s)
        d_st = int(s != t)
        j_vst = int((v != s) and (s != t))
        assert d_vt == d_vs + d_st - 2 * j_vst
        assert 0 <= j_vst <= min(d_vs, d_st)

    # All 22 matched ChEMBL assay pairs from Mayr et al. (2018) Table 2: (Assay, Surrogate, Target, surr_acc, dl_acc)
    table2 = [
        ("CHEMBL1909134", "CHEMBL1613777", "CYP450-2C19", sp.Rational(54, 100), sp.Rational(95, 100)),
        ("CHEMBL1909200", "CHEMBL1614521", "ERK",         sp.Rational(56, 100), sp.Rational(98, 100)),
        ("CHEMBL1909136", "CHEMBL1614110", "CYP450-2D6",  sp.Rational(51, 100), sp.Rational(91, 100)),
        ("CHEMBL1909135", "CHEMBL1614027", "CYP450-2C9",  sp.Rational(68, 100), sp.Rational(95, 100)),
        ("CHEMBL1909138", "CHEMBL1614108", "CYP450-3A4",  sp.Rational(86, 100), sp.Rational(95, 100)),
        ("CHEMBL1614310", "CHEMBL1614544", "Lamin A",     sp.Rational(65, 100), sp.Rational(74, 100)),
        ("CHEMBL1737863", "CHEMBL1614255", "PMI",         sp.Rational(62, 100), sp.Rational(75, 100)),
        ("CHEMBL1614016", "CHEMBL1794352", "Luciferase",  sp.Rational(86, 100), sp.Rational(88, 100)),
        ("CHEMBL1794393", "CHEMBL1614512", "MKP-3",       sp.Rational(67, 100), sp.Rational(70, 100)),
        ("CHEMBL1614355", "CHEMBL1614052", "NPSR1",       sp.Rational(70, 100), sp.Rational(70, 100)),
        ("CHEMBL1614479", "CHEMBL1614052", "NPSR1",       sp.Rational(94, 100), sp.Rational(91, 100)),
        ("CHEMBL1614197", "CHEMBL1614087", "ROR",         sp.Rational(74, 100), sp.Rational(71, 100)),
        ("CHEMBL1614539", "CHEMBL1614052", "NPSR1",       sp.Rational(88, 100), sp.Rational(79, 100)),
        ("CHEMBL1738575", "CHEMBL1614247", "NOD2",        sp.Rational(87, 100), sp.Rational(75, 100)),
        ("CHEMBL1737868", "CHEMBL1738317", "ATAD5",       sp.Rational(100, 100), sp.Rational(81, 100)),
        ("CHEMBL1613806", "CHEMBL1613949", "PTPN7",       sp.Rational(92, 100), sp.Rational(69, 100)),
        ("CHEMBL1614105", "CHEMBL1614290", "SUA1",        sp.Rational(96, 100), sp.Rational(92, 100)),
        ("CHEMBL1963940", "CHEMBL1794352", "Luciferase",  sp.Rational(100, 100), sp.Rational(87, 100)),
        ("CHEMBL1741321", "CHEMBL1614110", "CYP450-2D6",  sp.Rational(99, 100), sp.Rational(83, 100)),
        ("CHEMBL1741325", "CHEMBL1614027", "CYP450-2C9",  sp.Rational(99, 100), sp.Rational(75, 100)),
        ("CHEMBL1741323", "CHEMBL1613777", "CYP450-2C19", sp.Rational(99, 100), sp.Rational(77, 100)),
        ("CHEMBL1741324", "CHEMBL1613886", "CYP450-3A4",  sp.Rational(100, 100), sp.Rational(74, 100)),
    ]
    assert len(table2) == 22
    surr_mean = sum(row[3] for row in table2) / len(table2)
    dl_mean = sum(row[4] for row in table2) / len(table2)
    assert surr_mean == sp.Rational(1793, 2200)  # 0.8150 (paper: 0.81 +/- 0.17)
    assert dl_mean == sp.Rational(361, 440)      # 0.82045... (paper: 0.82 +/- 0.10)

    # Check implied virtual-vs-surrogate discordance bounds [|acc_dl - acc_surr|, 2 - acc_dl - acc_surr]
    for _, _, _, a_surr, a_dl in table2:
        lo = abs(a_dl - a_surr)
        hi = 2 - a_dl - a_surr
        assert 0 <= lo <= hi <= 1
    # Exact key pair bounds
    cyp2c19_lo, cyp2c19_hi = abs(table2[0][4] - table2[0][3]), 2 - table2[0][4] - table2[0][3]
    assert (cyp2c19_lo, cyp2c19_hi) == (sp.Rational(41, 100), sp.Rational(51, 100))
    cyp3a4_lo, cyp3a4_hi = abs(table2[21][4] - table2[21][3]), 2 - table2[21][4] - table2[21][3]
    assert (cyp3a4_lo, cyp3a4_hi) == (sp.Rational(26, 100), sp.Rational(26, 100))

    # 4. Table 1 & Table 3 nested cluster-CV vs random-CV optimism bias audit
    cluster_cv_folds = [sp.Rational(722, 1000), sp.Rational(729, 1000), sp.Rational(743, 1000)]
    random_cv_folds = [sp.Rational(747, 1000), sp.Rational(760, 1000), sp.Rational(754, 1000)]
    ccv_mean = sum(cluster_cv_folds) / 3
    rcv_mean = sum(random_cv_folds) / 3
    optimism_gap = rcv_mean - ccv_mean
    assert ccv_mean == sp.Rational(1097, 1500)   # 0.73133... (Table 1 FNN ECFP6+ToxF: 0.731)
    assert rcv_mean == sp.Rational(2261, 3000)   # 0.75366...
    assert optimism_gap == sp.Rational(67, 3000) # 0.02233... (Methods text: avg 0.02 higher)

    # Table 1 ECFP6/Graph/SMILES strict ordering across all 9 benchmarked methods
    table1_ecfp6_order = [
        ("FNN_ECFP6", sp.Rational(724, 1000)),
        ("SVM_ECFP6", sp.Rational(715, 1000)),
        ("SmilesLSTM", sp.Rational(698, 1000)),
        ("GC", sp.Rational(692, 1000)),
        ("RF_ECFP6", sp.Rational(679, 1000)),
        ("Weave", sp.Rational(673, 1000)),
        ("KNN_ECFP6", sp.Rational(669, 1000)),
        ("NB_ECFP6", sp.Rational(661, 1000)),
        ("SEA_ECFP6", sp.Rational(593, 1000)),
    ]
    for idx in range(len(table1_ecfp6_order) - 1):
        assert table1_ecfp6_order[idx][1] > table1_ecfp6_order[idx + 1][1]
    assert table1_ecfp6_order[-1][1] > sp.Rational(1, 2)
    # Best overall FNN SemiF = 0.743
    assert sp.Rational(743, 1000) > table1_ecfp6_order[0][1]

    payload = {
        "problem_id": "large-scale-comparison-machine-1039c8sc00148k",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "laplacian_nb_weights_and_derivatives",
                "pipeline_pilot_reduction_residual": 0,
                "independence_zero_verified": True,
                "dw_dA_residual": 0,
                "dlor_dA_residual": 0,
                "witness_pcorr_10x_enrichment": "7/100",
                "ok": True,
            },
            {
                "name": "roc_auc_mann_whitney_symmetries_and_sigmoid_invariance",
                "auc_witness_2x2": "3/4",
                "auc_ties_3x3": "2/3",
                "inversion_sum": 1,
                "constant_score_baseline": "1/2",
                "sigmoid_invariance_verified": True,
                "ok": True,
            },
            {
                "name": "virtual_vs_surrogate_table2_discordance_audit",
                "n_assay_pairs": 22,
                "surrogate_mean_acc": "1793/2200",
                "dl_mean_acc": "361/440",
                "cyp2c19_discordance_interval": ["41/100", "51/100"],
                "cyp3a4_exact_discordance": "26/100",
                "boolean_parity_all_8_states": True,
                "ok": True,
            },
            {
                "name": "table1_and_table3_cluster_cv_optimism_audit",
                "cluster_cv_mean_auc": "1097/1500",
                "random_cv_mean_auc": "2261/3000",
                "random_cv_optimism_bias": "67/3000",
                "methods_strictly_ordered": 9,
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
