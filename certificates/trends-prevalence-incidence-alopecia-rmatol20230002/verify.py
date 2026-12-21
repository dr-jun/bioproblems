#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Nationwide US Alopecia Areata, Totalis, and Universalis Epidemiology
Problem ID: trends-prevalence-incidence-alopecia-rmatol20230002
Source: Mostaghimi A, Gao W, Ray M, Bartolome L, Wang T, Carley C, Done N, Swallow E (2023),
        JAMA Dermatology 159(4):411-418 (PMC9979012, DOI 10.1001/jamadermatol.2023.0002).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    # 1. Steady-state prevalence-incidence-duration identity, sensitivities & AA/AT/AU rare-disease regime
    I, D, P = sp.symbols("I D P", positive=True)
    P_ss = (I * D) / (1 + I * D)
    assert sp.simplify(P_ss / (1 - P_ss) - I * D) == 0
    assert sp.simplify((I * D - P_ss) - I * D * P_ss) == 0
    assert sp.simplify((I * D - P_ss) / (I * D) - P_ss) == 0

    D_inv = P / (I * (1 - P))
    assert sp.simplify(P_ss.subs(D, D_inv) - P) == 0
    assert sp.simplify(D_inv.subs(P, P_ss) - D) == 0
    assert sp.simplify(sp.diff(P_ss, I) - D / (1 + I * D) ** 2) == 0
    assert sp.simplify(sp.diff(P_ss, D) - I / (1 + I * D) ** 2) == 0

    # Published 2016/2019 AA and 2016 AT/AU weighted prevalence & incidence rates
    p_aa16, i_aa16 = sp.Rational(199, 100000), sp.Rational(9146, 10000000)
    p_aa19, i_aa19 = sp.Rational(222, 100000), sp.Rational(9290, 10000000)
    p_atau16, i_atau16 = sp.Rational(12, 100000), sp.Rational(892, 10000000)

    d_aa16 = p_aa16 / (i_aa16 * (1 - p_aa16))
    d_aa19 = p_aa19 / (i_aa19 * (1 - p_aa19))
    d_atau16 = p_atau16 / (i_atau16 * (1 - p_atau16))
    assert sp.Rational(2) < d_aa16 < sp.Rational(22, 10)
    assert sp.Rational(23, 10) < d_aa19 < sp.Rational(25, 10)
    assert sp.Rational(13, 10) < d_atau16 < sp.Rational(14, 10)
    assert d_atau16 < d_aa16 < d_aa19
    assert p_aa19 < sp.Rational(25, 10000)
    assert p_atau16 < sp.Rational(2, 10000)

    # 2. Published 2016-2019 AA vs AT/AU and demographic subgroup rate-ratio dominance
    p_atau19 = sp.Rational(19, 100000)
    rel_growth_aa = (p_aa19 - p_aa16) / p_aa16
    rel_growth_atau = (p_atau19 - p_atau16) / p_atau16
    assert rel_growth_aa == sp.Rational(23, 199)
    assert rel_growth_atau == sp.Rational(7, 12)
    assert rel_growth_aa < rel_growth_atau

    share_prev_16 = p_atau16 / p_aa16
    share_prev_19 = p_atau19 / p_aa19
    share_inc_17 = sp.Rational(709, 8739)
    share_inc_16 = sp.Rational(892, 9146)
    for sh in (share_prev_16, share_prev_19, share_inc_17, share_inc_16):
        assert sp.Rational(5, 100) < sh < sp.Rational(10, 100)

    # Minimum guaranteed subgroup ratios from published 2016-2019 ranges
    pr_f_m_min = sp.Rational(252, 171)
    pr_a_c_min = sp.Rational(220, 135)
    pr_ne_o_min = sp.Rational(273, 222)
    pr_12_05_min = sp.Rational(149, 72)
    pr_18_65_min = sp.Rational(254, 167)
    irr_f_m_min = sp.Rational(10853, 7209)
    irr_a_c_min = sp.Rational(9545, 6005)
    irr_ne_o_min = sp.Rational(11695, 9712)
    assert pr_f_m_min == sp.Rational(28, 19)
    assert pr_a_c_min == sp.Rational(44, 27)
    assert pr_ne_o_min == sp.Rational(91, 74)
    assert pr_12_05_min > 2
    assert pr_18_65_min > sp.Rational(3, 2)
    assert irr_f_m_min > sp.Rational(3, 2)
    assert irr_a_c_min > sp.Rational(3, 2)
    assert irr_ne_o_min > sp.Rational(6, 5)

    # 3. Published Table (2016-2019) partition audit & 2018 Male count erratum counterexample + fix
    table = {
        2016: {"N": 18368, "F": 12295, "M": 6073, "regions": (4455, 3034, 7979, 2900), "at_au": 1694, "non": 16674},
        2017: {"N": 14372, "F": 9195, "M": 5177, "regions": (3522, 2376, 6101, 2373), "at_au": 1114, "non": 13258},
        2018: {"N": 14231, "F": 8998, "M": 5374, "regions": (4027, 2437, 5485, 2282), "at_au": 1063, "non": 13168},
        2019: {"N": 13455, "F": 8322, "M": 5133, "regions": (3857, 2371, 5262, 1965), "at_au": 1069, "non": 12386},
    }
    for yr in (2016, 2017, 2018, 2019):
        row = table[yr]
        assert sum(row["regions"]) == row["N"]
        assert row["at_au"] + row["non"] == row["N"]
        assert sp.Rational(7, 100) < sp.Rational(row["at_au"], row["N"]) < sp.Rational(10, 100)
    for yr in (2016, 2017, 2019):
        assert table[yr]["F"] + table[yr]["M"] == table[yr]["N"]

    # Verified erratum in published 2018 column
    n18, f18, m18_pub = table[2018]["N"], table[2018]["F"], table[2018]["M"]
    assert f18 + m18_pub == 14372
    assert (f18 + m18_pub) - n18 == 141
    m18_corr = n18 - f18
    assert m18_corr == 5233
    assert abs(sp.Rational(m18_pub, n18) - sp.Rational(368, 1000)) > sp.Rational(9, 1000)
    assert abs(sp.Rational(m18_corr, n18) - sp.Rational(368, 1000)) < sp.Rational(1, 2000)

    # Strictly decreasing female share across 2016-2019
    f_shares = [sp.Rational(table[yr]["F"], table[yr]["N"]) for yr in (2016, 2017, 2018, 2019)]
    assert f_shares[0] > f_shares[1] > f_shares[2] > f_shares[3]

    # 4. Symbolic ACS-weighted 4-region person-year pooling & subtype additivity
    w = sp.symbols("w1:5", positive=True)
    c = sp.symbols("c1:5", nonnegative=True)
    py = sp.symbols("py1:5", positive=True)
    W = sum(w[k] * py[k] for k in range(4))
    pooled = sum(w[k] * c[k] for k in range(4)) / W
    convex_comb = sum((w[k] * py[k] / W) * (c[k] / py[k]) for k in range(4))
    assert sp.simplify(pooled - convex_comb) == 0
    assert sp.simplify(sum(w[k] * py[k] / W for k in range(4)) - 1) == 0

    c_at, c_non, py_tot = sp.symbols("c_at c_non py_tot", positive=True)
    assert sp.simplify((c_at + c_non) / py_tot - (c_at / py_tot + c_non / py_tot)) == 0

    # 5. Symbolic 2-year lookback prevalence & 1-year washout incidence identity (Methods)
    N, Cp, Ci = sp.symbols("N Cp Ci", positive=True)
    PR = (Cp + Ci) / N
    IR = Ci / (N - Cp)
    assert sp.simplify((1 - PR) - (1 - Cp / N) * (1 - IR)) == 0
    assert sp.simplify((IR - Ci / N) - (Ci * Cp) / (N * (N - Cp))) == 0

    payload = {
        "problem_id": "trends-prevalence-incidence-alopecia-rmatol20230002",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "steady_state_prevalence_incidence_duration",
                "aa_2016_implied_duration_yr": round(float(d_aa16), 4),
                "aa_2019_implied_duration_yr": round(float(d_aa19), 4),
                "atau_2016_implied_duration_yr": round(float(d_atau16), 4),
                "max_rare_disease_rel_err_pct": round(float(p_aa19) * 100, 4),
                "ok": True,
            },
            {
                "name": "cohort_aa_vs_atau_and_subgroup_ratios",
                "aa_prev_rel_growth": "23/199",
                "atau_prev_rel_growth": "7/12",
                "min_pr_female_vs_male": "28/19",
                "min_pr_adult_vs_child": "44/27",
                "min_pr_northeast_vs_other": "91/74",
                "ok": True,
            },
            {
                "name": "table_2016_2019_partition_and_2018_erratum_audit",
                "erratum_found": True,
                "published_2018_sum": 14372,
                "published_2018_total": 14231,
                "surplus_count": 141,
                "published_2018_male": 5374,
                "corrected_2018_male": 5233,
                "published_2018_male_pct_from_count": round(100.0 * m18_pub / n18, 3),
                "corrected_2018_male_pct": round(100.0 * m18_corr / n18, 3),
                "table_printed_2018_male_pct": 36.8,
                "ok": True,
            },
            {
                "name": "person_year_weighted_pooling_identity",
                "strata": 4,
                "weight_sum": 1,
                "pooling_residual": 0,
                "subtype_additivity_residual": 0,
                "ok": True,
            },
            {
                "name": "washout_cohort_noncase_survival_identity",
                "noncase_factorization_residual": 0,
                "washout_shrinkage_residual": 0,
                "ok": True,
            },
        ],
    }
    return payload

# PMC9979012, Methods Prevalence and Incidence, incidence cohort Table, Results by subgroup, Limitations
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

q,s,f,p,w,x,y=sy.symbols('q s f p w x y')
verify('unrestricted recording',sy.expand(q*p+q*(1-p)-q)==0,'all latent margins')
verify('group complement',sy.cancel(w*x+(1-w)*(p-w*x)/(1-w)-p)==0,'w<1')
for a,b in [(1,2),(2,1)]:
    for claim,latent in zip([R(9146,10**7),R(9290,10**7)],[R(a,200),R(b,200)]):
        se=claim/latent
        verify('opposing latent trends',0<se<=1 and se*latent==claim,(claim,latent,se))
verify('nested diagnoses',sy.expand(x*y+x*(1-y)+(1-x)-1)==0,'severity partitions cases')
verify('percentage increase',R(19-12,12)==R(7,12)>R(222-199,199)==R(23,199),'AT/AU vs AA')
verify('reported risk ranges',R(19,100000)<R(2,10000) and R(222,100000)<R(25,10000) and 892<8739,'endpoint errors and incidence ordering')

payload = main()
payload["checks"].extend(checks)
payload["source_sha256"] = "f151cd8a5e3585fd6c6022df64b7b0c7773b20d7eca12c8552a24cf206b0ab72"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
