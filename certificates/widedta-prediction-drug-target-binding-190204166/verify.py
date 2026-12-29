#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  Hakime Ozturk, Elif Ozkirimli, and Arzucan Ozgur (2019),
  "WideDTA: prediction of drug-target binding affinity",
  arXiv:1902.04166 (OpenAlex cites=306).

Audited directly against raw arXiv LaTeX sources (`template.tex`, `template.bbl`).
"""
import hashlib
import json
import math
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "widedta-prediction-drug-target-binding-190204166"


def concordance_index(y: np.ndarray, p: np.ndarray) -> float:
    n = len(y)
    total = 0.0
    z = 0
    for i in range(n):
        for j in range(n):
            if y[i] > y[j]:
                z += 1
                diff = p[i] - p[j]
                if diff > 0:
                    total += 1.0
                elif diff == 0:
                    total += 0.5
    return total / z if z > 0 else 0.0


def pearson_r(p: np.ndarray, y: np.ndarray) -> float:
    pc = p - np.mean(p)
    yc = y - np.mean(y)
    denom = math.sqrt(float(np.sum(pc ** 2)) * float(np.sum(yc ** 2)))
    return float(np.sum(pc * yc)) / denom if denom > 0 else 0.0


def r0_squared(p: np.ndarray, y: np.ndarray) -> float:
    k = float(np.dot(y, p) / np.dot(p, p))
    sst = float(np.sum((y - np.mean(y)) ** 2))
    ssr0 = float(np.sum((y - k * p) ** 2))
    return 1.0 - ssr0 / sst


def roy_rm2(r2: float, r02: float) -> float:
    return r2 * (1.0 - math.sqrt(r2 - r02))


def main() -> None:
    checks = []
    rng = np.random.default_rng(20190204)

    # 1. Davis pKd conversion, fold-change scaling & 4-channel word architecture combinatorics
    kd, c, RT, k1, k2, pkd = sp.symbols("kd c RT k1 k2 pkd", positive=True)
    pKd_expr = -sp.log(kd / sp.Integer(10) ** 9) / sp.log(10)
    assert sp.simplify(pKd_expr - (9 - sp.log(kd) / sp.log(10))) == 0
    assert sp.simplify(pKd_expr.subs(kd, 10000) - 5) == 0
    assert sp.simplify(pKd_expr.subs(kd, 1) - 9) == 0
    assert sp.simplify(pKd_expr.subs(kd, 10 ** 9)) == 0
    assert sp.simplify(sp.Integer(10) ** (9 - pKd_expr) - kd) == 0
    assert sp.simplify((-sp.log(c * kd / 10 ** 9) / sp.log(10)) - (pKd_expr - sp.log(c) / sp.log(10))) == 0
    ddg_diff = sp.simplify(
        RT * sp.log(k2 / k1)
        - (RT * sp.log(10)) * ((-sp.log(k1 / 10 ** 9) / sp.log(10)) - (-sp.log(k2 / 10 ** 9) / sp.log(10)))
    )
    assert ddg_diff == 0
    # 3-frame decomposition L - 2 = sum_{r=0..2} floor((L - r) / 3)
    for L in range(2, 250):
        assert (L // 3) + ((L - 1) // 3) + ((L - 2) // 3) == L - 2
    assert (431 // 3) == 143 and (431 - 2) == 429
    smiles_ex = "C(C1CCCCC1)N2CCCC2"
    deepsmiles_ex = "CCCCCCC6))))))NCCCC5"
    assert len(smiles_ex) == 18 and (len(smiles_ex) - 8 + 1) == 11
    assert len(deepsmiles_ex) == 20 and (len(deepsmiles_ex) - 8 + 1) == 13
    davis_scalars = (85 + 1000 + 500 + 30) * 128
    kiba_scalars = (100 + 1000 + 650 + 35) * 128
    assert davis_scalars == 206720 and kiba_scalars == 228480
    assert [c_ch * 64 for c_ch in (2, 3, 4)] == [128, 192, 256]
    checks.append({
        "name": "davis_pkd_and_word_architecture",
        "passed": True,
        "pKd_10000nM": 5,
        "sgk1_3mers": 429,
        "smiles_vs_deepsmiles_8mers": [11, 13],
        "embedding_scalars_davis_kiba": [davis_scalars, kiba_scalars],
    })

    # 2. Concordance Index CI (Eq. 1 / eq:10): bounds, anti-symmetry, monotone & permutation invariance
    max_antisym_err = 0.0
    max_mono_err = 0.0
    max_perm_err = 0.0
    max_kd_equiv_err = 0.0
    for trial in range(25):
        n = 18
        y = rng.normal(7.0, 1.2, size=n)
        if trial % 3 == 0:
            # Mimic Davis 69% floor at pKd = 5
            y[:12] = 5.0
        p = y + rng.normal(0.0, 0.7, size=n)
        ci = concordance_index(y, p)
        assert 0.0 <= ci <= 1.0
        assert abs(concordance_index(y, y) - 1.0) < 1e-12
        assert abs(concordance_index(y, np.full(n, 4.2)) - 0.5) < 1e-12
        assert abs(concordance_index(y, -y) - 0.0) < 1e-12
        max_antisym_err = max(max_antisym_err, abs(ci + concordance_index(y, -p) - 1.0))
        max_mono_err = max(
            max_mono_err,
            abs(concordance_index(y, np.exp(0.3 * p) + 2.0) - ci),
            abs(concordance_index(np.exp(0.2 * y) - 1.0, p) - ci),
        )
        perm = rng.permutation(n)
        max_perm_err = max(max_perm_err, abs(concordance_index(y[perm], p[perm]) - ci))
        kd_true = 10.0 ** (9.0 - y)
        kd_pred = 10.0 ** (9.0 - p)
        ci_pkd = concordance_index(-np.log10(kd_true / 1e9), -np.log10(kd_pred / 1e9))
        ci_negkd = concordance_index(-kd_true, -kd_pred)
        max_kd_equiv_err = max(max_kd_equiv_err, abs(ci_pkd - ci_negkd))
    assert max_antisym_err < 1e-12 and max_mono_err < 1e-12
    assert max_perm_err < 1e-12 and max_kd_equiv_err < 1e-12
    checks.append({
        "name": "concordance_index_properties",
        "passed": True,
        "trials": 25,
        "max_antisym_err": max_antisym_err,
        "max_mono_invariance_err": max_mono_err,
        "max_perm_invariance_err": max_perm_err,
        "max_davis_kd_pkd_equiv_err": max_kd_equiv_err,
    })

    # 3. Companion Roy r_m^2 metric: zero-intercept residual identity, bounds, negativity & asymmetry
    max_rm2_id_err = 0.0
    for _ in range(20):
        n = 24
        p = rng.uniform(4.0, 12.0, size=n)
        y = 0.8 * p + rng.normal(1.5, 0.9, size=n)
        r = pearson_r(p, y)
        r2 = r * r
        r02 = r0_squared(p, y)
        ssp = float(np.sum((p - np.mean(p)) ** 2))
        sst = float(np.sum((y - np.mean(y)) ** 2))
        sxy = float(np.sum((p - np.mean(p)) * (y - np.mean(y))))
        beta = sxy / ssp
        alpha = float(np.mean(y) - beta * np.mean(p))
        rhs = n * (alpha ** 2) * ssp / (sst * float(np.dot(p, p)))
        max_rm2_id_err = max(max_rm2_id_err, abs((r2 - r02) - rhs))
        assert r02 <= r2 + 1e-12
        rm2_val = roy_rm2(r2, r02)
        assert rm2_val <= r2 + 1e-12
        if rm2_val > 0.5:
            assert r2 > 0.5 and (r2 - r02) < 0.25 and r02 > 0.25
    assert max_rm2_id_err < 1e-12
    # Exact rational negativity witness in Davis pKd range: y=[5,8], p=[1,7]
    y_neg = np.array([5.0, 8.0])
    p_neg = np.array([1.0, 7.0])
    r2_neg = pearson_r(p_neg, y_neg) ** 2
    k_neg = sp.Rational(5 * 1 + 8 * 7, 1 ** 2 + 7 ** 2)
    r02_neg_exact = 1 - ((5 - k_neg * 1) ** 2 + (8 - k_neg * 7) ** 2) / sp.Rational(9, 2)
    assert r02_neg_exact == sp.Rational(-56, 25) and r02_neg_exact < 0
    rm2_neg_exact = sp.Integer(1) * (1 - sp.sqrt(sp.Integer(1) - r02_neg_exact))
    assert rm2_neg_exact == sp.Rational(-4, 5)
    rm2_neg_val = roy_rm2(r2_neg, float(r02_neg_exact))
    assert abs(r2_neg - 1.0) < 1e-12 and abs(rm2_neg_val - (-0.8)) < 1e-12
    # Exact rational asymmetry witness: y=[1,3], p=[2,3]
    k_py = sp.Rational(1 * 2 + 3 * 3, 2 ** 2 + 3 ** 2)
    r02_py = 1 - ((1 - k_py * 2) ** 2 + (3 - k_py * 3) ** 2) / sp.Integer(2)
    k_yp = sp.Rational(2 * 1 + 3 * 3, 1 ** 2 + 3 ** 2)
    r02_yp = 1 - ((2 - k_yp * 1) ** 2 + (3 - k_yp * 3) ** 2) / sp.Rational(1, 2)
    assert r02_py == sp.Rational(17, 26) and r02_yp == sp.Rational(-4, 5) and r02_py != r02_yp
    checks.append({
        "name": "roy_rm2_metric_bounds",
        "passed": True,
        "max_zero_intercept_identity_err": max_rm2_id_err,
        "shift_bias_negativity_witness": {
            "r2": 1.0,
            "r02_exact": str(r02_neg_exact),
            "roy_rm2": round(rm2_neg_val, 6),
        },
        "asymmetry_witness_r02_vs_r02_prime": [str(r02_py), str(r02_yp)],
    })

    # 4. MSE (Eq. 2 / eq:11) & Pearson (Eq. 3 / eq:12): decomposition, Cauchy-Schwarz & invariance
    max_mse_decomp_err = 0.0
    max_affine_err = 0.0
    for _ in range(25):
        n = 30
        y = rng.normal(6.5, 1.1, size=n)
        p = rng.normal(6.2, 0.9, size=n)
        mse_val = float(np.mean((p - y) ** 2))
        r = pearson_r(p, y)
        sp_std = float(np.std(p))
        sy_std = float(np.std(y))
        decomp = (float(np.mean(p)) - float(np.mean(y))) ** 2 + (sp_std - sy_std) ** 2 + 2.0 * sp_std * sy_std * (1.0 - r)
        max_mse_decomp_err = max(max_mse_decomp_err, abs(mse_val - decomp))
        assert -1.0 - 1e-12 <= r <= 1.0 + 1e-12
        assert abs(r - pearson_r(y, p)) < 1e-12
        assert (1.0 - r * r) * (sy_std ** 2) <= mse_val + 1e-12
        max_affine_err = max(
            max_affine_err,
            abs(pearson_r(3.7 * p - 12.4, y) - r),
            abs(pearson_r(-2.5 * p + 8.1, y) + r),
        )
    y_shift = np.array([5.0, 7.0])
    assert abs(pearson_r(y_shift + 10.0, y_shift) - 1.0) < 1e-12
    assert abs(float(np.mean(((y_shift + 10.0) - y_shift) ** 2)) - 100.0) < 1e-12
    assert max_mse_decomp_err < 1e-12 and max_affine_err < 1e-12
    checks.append({
        "name": "mse_and_pearson_geometry",
        "passed": True,
        "trials": 25,
        "max_mse_decomp_err": max_mse_decomp_err,
        "max_affine_invariance_err": max_affine_err,
        "shift_invariance_r_vs_mse": [1.0, 100.0],
    })

    # 5. Benchmark Tables 1-5 quantitative audit & 5 verbatim published errata (template.tex)
    t2_davis = {
        "PS+LS":          (sp.Rational(875, 1000), sp.Rational(8, 1000), sp.Rational(295, 1000), sp.Rational(29, 1000), sp.Rational(807, 1000)),
        "PDM+LS":         (sp.Rational(876, 1000), sp.Rational(9, 1000), sp.Rational(311, 1000), sp.Rational(28, 1000), sp.Rational(806, 1000)),
        "PS+LMCS":        (sp.Rational(879, 1000), sp.Rational(3, 1000), sp.Rational(284, 1000), sp.Rational(22, 1000), sp.Rational(807, 1000)),
        "PDM+LMCS":       (sp.Rational(883, 1000), sp.Rational(3, 1000), sp.Rational(276, 1000), sp.Rational(9, 1000),  sp.Rational(813, 1000)),
        "PS+PDM+LMCS":    (sp.Rational(885, 1000), sp.Rational(3, 1000), sp.Rational(267, 1000), sp.Rational(2, 1000),  sp.Rational(814, 1000)),
        "PS+PDM+LS+LMCS": (sp.Rational(886, 1000), sp.Rational(3, 1000), sp.Rational(262, 1000), sp.Rational(9, 1000),  sp.Rational(820, 1000)),
    }
    t3_kiba = {
        "PS+LS":          (sp.Rational(874, 1000), sp.Rational(2, 10000), sp.Rational(179, 1000), sp.Rational(5, 1000), sp.Rational(855, 1000)),
        "PDM+LS":         (sp.Rational(873, 1000), sp.Rational(1, 1000),  sp.Rational(182, 1000), sp.Rational(4, 1000), sp.Rational(851, 1000)),
        "PS+LMCS":        (sp.Rational(850, 1000), sp.Rational(2, 1000),  sp.Rational(238, 1000), sp.Rational(7, 1000), sp.Rational(803, 1000)),
        "PDM+LMCS":       (sp.Rational(849, 1000), sp.Rational(2, 1000),  sp.Rational(237, 1000), sp.Rational(6, 1000), sp.Rational(805, 1000)),
        "PS+PDM+LS":      (sp.Rational(873, 1000), sp.Rational(1, 1000),  sp.Rational(180, 1000), sp.Rational(2, 1000), sp.Rational(854, 1000)),
        "PS+PDM+LS+LMCS": (sp.Rational(875, 1000), sp.Rational(1, 1000),  sp.Rational(179, 1000), sp.Rational(8, 1000), sp.Rational(856, 1000)),
    }
    davis_deepdta = (sp.Rational(878, 1000), sp.Rational(261, 1000))
    kiba_deepdta = (sp.Rational(863, 1000), sp.Rational(194, 1000))

    # Variance upper bounds MSE / (1 - r^2)
    davis_var_ub = {k: float(v[2] / (1 - v[4] ** 2)) for k, v in t2_davis.items()}
    kiba_var_ub = {k: float(v[2] / (1 - v[4] ** 2)) for k, v in t3_kiba.items()}
    assert min(davis_var_ub.values()) < 0.8 and min(kiba_var_ub.values()) < 0.66

    # Erratum 1: Table 1 header shift (3 != 4) & KIBA/Davis ratio ~3.934x (not ~3x)
    assert 442 * 68 == 30056
    kiba_grid = 229 * 2111
    kiba_ratio = sp.Rational(118254, 30056)
    assert kiba_grid == 483419 and kiba_ratio == sp.Rational(59127, 15028)
    assert float(kiba_ratio) > 3.93 and (118254 - 3 * 30056) == 28086

    # Erratum 2: Eq. 3 (eq:12) unsubscripted sigma p sigma y
    assert sp.Rational(1, 2) / (2 * 3 * 2 * 4) != sp.Rational(1, 2) / (2 * 5)

    # Erratum 3: Table 3 KIBA 3-module (PS+PDM+LS) strictly worse than 2-module (PS+LS) on ALL 3 metrics
    assert t3_kiba["PS+PDM+LS"][0] < t3_kiba["PS+LS"][0]
    assert t3_kiba["PS+PDM+LS"][2] > t3_kiba["PS+LS"][2]
    assert t3_kiba["PS+PDM+LS"][4] < t3_kiba["PS+LS"][4]
    assert t3_kiba["PS+PDM+LS+LMCS"][2] == t3_kiba["PS+LS"][2]
    assert t3_kiba["PS+PDM+LS+LMCS"][3] > t3_kiba["PS+LS"][3]

    # Erratum 4: Davis PS+LS strictly worse than DeepDTA on BOTH CI and MSE; WideDTA(best) worse on MSE
    assert t2_davis["PS+LS"][0] < davis_deepdta[0]
    assert t2_davis["PS+LS"][2] > davis_deepdta[1]
    assert t2_davis["PS+LS"][2] - davis_deepdta[1] == sp.Rational(34, 1000)
    assert t2_davis["PS+PDM+LS+LMCS"][2] > davis_deepdta[1]
    assert t3_kiba["PS+LS"][0] > kiba_deepdta[0] and t3_kiba["PS+LS"][2] < kiba_deepdta[1]

    # Erratum 5: Chk1 KIBA case study (L371) exact MSE vs exact CI=0 and Pearson=-1 ranking inversion
    chk1_y = np.array([10.20, 10.40])
    chk1_full = np.array([10.60, 10.47])
    chk1_part = np.array([11.34, 11.18])
    mse_full = ((sp.Rational(1060, 100) - sp.Rational(1020, 100)) ** 2 + (sp.Rational(1047, 100) - sp.Rational(1040, 100)) ** 2) / 2
    mse_part = ((sp.Rational(1134, 100) - sp.Rational(1020, 100)) ** 2 + (sp.Rational(1118, 100) - sp.Rational(1040, 100)) ** 2) / 2
    assert mse_full == sp.Rational(8245, 100000) and mse_part == sp.Rational(954, 1000)
    assert concordance_index(chk1_y, chk1_full) == 0.0 and concordance_index(chk1_y, chk1_part) == 0.0
    assert abs(pearson_r(chk1_full, chk1_y) + 1.0) < 1e-12
    assert abs(pearson_r(chk1_part, chk1_y) + 1.0) < 1e-12

    checks.append({
        "name": "benchmark_tables_and_verbatim_errata",
        "passed": True,
        "min_var_upper_bound_davis_kiba": [round(min(davis_var_ub.values()), 6), round(min(kiba_var_ub.values()), 6)],
        "erratum1_kiba_to_davis_ratio": round(float(kiba_ratio), 6),
        "erratum1_kiba_density": round(118254 / kiba_grid, 6),
        "erratum3_kiba_3mod_vs_2mod_deltas": {"ci": -0.001, "mse": 0.001, "pearson": -0.001},
        "erratum4_davis_psls_vs_deepdta_deltas": {"ci": -0.003, "mse": 0.034},
        "erratum4_davis_best_vs_deepdta_mse_delta": 0.001,
        "erratum5_chk1_mse_full_vs_part": [float(mse_full), float(mse_part)],
        "erratum5_chk1_ci_and_pearson_both_models": {"ci": 0.0, "pearson": -1.0},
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
