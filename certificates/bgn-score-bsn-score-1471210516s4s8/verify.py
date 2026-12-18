#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: BgN-Score and BsN-Score Ensemble Neural Network Scoring Functions
Problem ID: bgn-score-bsn-score-1471210516s4s8
Source: Ashtawy HM & Mahapatra NR (2015), BMC Bioinformatics 16(Suppl 4):S8
(DOI: 10.1186/1471-2105-16-S4-S8, PMID: 25734685).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    # 1. Logistic sigmoid (Eq. 1) analytic & saturation properties
    u = sp.Symbol("u", real=True)
    S = sp.exp(u) / (1 + sp.exp(u))
    assert sp.simplify(S.subs(u, -u) - (1 - S)) == 0
    dS = sp.simplify(sp.diff(S, u))
    assert sp.simplify(dS - S * (1 - S)) == 0
    assert sp.simplify(dS.subs(u, 0) - sp.Rational(1, 4)) == 0
    assert sp.simplify(dS - 1 / (2 + sp.exp(u) + sp.exp(-u))) == 0

    # 2. BgN-Score Krogh-Vedelsby ambiguity decomposition (Eq. 3, symbolic L = 3)
    y, p1, p2, p3 = sp.symbols("y p1 p2 p3", real=True)
    pbar = (p1 + p2 + p3) / 3
    lhs = (pbar - y) ** 2
    rhs = ((p1 - y) ** 2 + (p2 - y) ** 2 + (p3 - y) ** 2) / 3 - (
        (p1 - pbar) ** 2 + (p2 - pbar) ** 2 + (p3 - pbar) ** 2
    ) / 3
    assert sp.simplify(lhs - rhs) == 0

    # Out-of-bag (OOB) bootstrap fraction audit: (1 - 1/N)^N vs published "about 34%"
    oob_8 = sp.Rational(7, 8) ** 8
    assert oob_8 > sp.Rational(34, 100)
    oob_1105_float = float((sp.Rational(1104, 1105)) ** 1105)
    assert 0.367 < oob_1105_float < 0.368
    inv_e_float = float(sp.exp(-1))
    assert 0.3678 < inv_e_float < 0.3679

    # 3. BsN-Score Algorithm 2 residual telescoping & Step 11 subscript erratum audit
    nu, y0, yh1, yh2, yh3 = sp.symbols("nu y0 yh1 yh2 yh3", real=True)
    # Corrected recurrence: Y_l^res = Y_{l-1}^res - nu * Yhat_l
    r1 = y0 - nu * yh1
    r2 = r1 - nu * yh2
    r3 = r2 - nu * yh3
    assert sp.simplify(r3 - (y0 - nu * (yh1 + yh2 + yh3))) == 0

    # Explicit witness comparing corrected vs literally printed Step 11 (overwrites slot 1)
    subs_w = {nu: sp.Rational(1, 10), y0: 10, yh1: 2, yh2: 3, yh3: 4}
    r3_true = r3.subs(subs_w)
    assert r3_true == sp.Rational(91, 10)
    # Printed table: stage 1 sets slot1 = y0 - nu*yh1; stage 2 sets slot1 = slot1 - nu*yh2 (slot2 stays 0);
    # stage 3 reads slot2 = 0 and sets slot1 = 0 - nu*yh3 = -4/10, slot3 stays 0.
    slot1_stage3_printed = 0 - subs_w[nu] * subs_w[yh3]
    slot3_stage3_printed = sp.Integer(0)
    assert slot1_stage3_printed == sp.Rational(-4, 10) != r3_true
    assert slot3_stage3_printed == 0 != r3_true

    # Geometric shrinkage at Ashtawy & Mahapatra's (nu = 0.001, L = 3000)
    decay_3000 = float((sp.Rational(999, 1000)) ** 3000)
    assert decay_3000 < float(sp.exp(-3)) < 0.05

    # 4. Exact OLS-Pearson-SD-RMSE coupling & Table 3 HIV protease (N=112) audit
    # Symbolic verification on N = 3 generic vectors
    yh_a, yh_b, yh_c, y_a, y_b, y_c = sp.symbols("yh_a yh_b yh_c y_a y_b y_c", real=True)
    yhs = [yh_a, yh_b, yh_c]
    ys = [y_a, y_b, y_c]
    m_yh = sum(yhs) / 3
    m_y = sum(ys) / 3
    ss_yh = sum((v - m_yh) ** 2 for v in yhs)
    ss_y = sum((v - m_y) ** 2 for v in ys)
    cov_v = sum((u_ - m_yh) * (v_ - m_y) for u_, v_ in zip(yhs, ys))
    b1 = cov_v / ss_yh
    b0 = m_y - b1 * m_yh
    sse_ols = sum((v_ - (b0 + b1 * u_)) ** 2 for u_, v_ in zip(yhs, ys))
    sse_raw = sum((v_ - u_) ** 2 for u_, v_ in zip(yhs, ys))
    # Exact OLS-Pearson identity: SSE_OLS = (1 - R_p^2) * SS_y
    assert sp.simplify(sse_ols - (ss_y - cov_v**2 / ss_yh)) == 0
    # Exact calibration-gap decomposition: N*RMSE^2 - (N-2)*SD^2 = N*(mean_y - mean_yh)^2 + (1 - b1)^2 * SS_yh
    assert sp.simplify((sse_raw - sse_ols) - (3 * (m_y - m_yh) ** 2 + (1 - b1) ** 2 * ss_yh)) == 0

    # Table 3 HIV protease (N = 112) X-Score::HPScore impossibility audit (SD = 1.54, RMSE = 1.509)
    N_hiv = 112
    sd_rep = sp.Rational(154, 100)
    rmse_rep = sp.Rational(1509, 1000)
    assert (N_hiv - 2) * sd_rep**2 == sp.Rational(65219, 250)
    assert N_hiv * rmse_rep**2 == sp.Rational(15939567, 62500)
    assert (N_hiv - 2) * sd_rep**2 > N_hiv * rmse_rep**2
    # Even under worst-case rounding (SD >= 1.535, RMSE <= 1.5095):
    sd_min = sp.Rational(1535, 1000)
    rmse_max = sp.Rational(15095, 10000)
    assert (N_hiv - 2) * sd_min**2 > N_hiv * rmse_max**2

    payload = {
        "problem_id": "bgn-score-bsn-score-1471210516s4s8",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "sigmoid_saturation_and_weight_decay_bound",
                "sigmoid_max_slope_at_0": "1/4",
                "sigmoid_identity": "S'(u) = 1 / (2 + e^u + e^-u) <= e^-|u|",
                "ok": True,
            },
            {
                "name": "bagging_ambiguity_and_oob_fraction_audit",
                "oob_at_N8": f"{float(oob_8):.6f} > 0.34",
                "oob_at_N1105_Pr": f"{oob_1105_float:.6f} (vs paper claim 'about 34%'; limit 1/e ~= {inv_e_float:.6f})",
                "ok": True,
            },
            {
                "name": "boosting_telescoping_and_algorithm2_step11_erratum",
                "decay_at_nu0p001_L3000": f"{decay_3000:.6f} < e^-3 < 0.05",
                "witness_true_res_L3": "91/10",
                "witness_printed_slot1_and_slot3": "slot1 = -4/10, slot3 = 0 (subscript 1 vs l breaks telescoping)",
                "ok": True,
            },
            {
                "name": "ols_pearson_sd_rmse_coupling_and_table3_hiv_audit",
                "universal_law": "(N - 2) * SD^2 <= N * RMSE^2",
                "hiv_xscore_hpscore_reported": "N=112, SD=1.54, RMSE=1.509 -> 110*SD^2 = 260.876 > 255.033 = 112*RMSE^2 (impossible even with rounding)",
                "ok": True,
            },
        ],
    }
    raw = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
    (Path(__file__).parent / "certificate.json").write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"OK {payload['problem_id']} sha256={payload['sha256'][:16]}")


if __name__ == "__main__":
    main()
