#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Therapy-Induced Cancer Drug Resistance & DIRF Microenvironment Feedback
Problem ID: mathematical-modeling-therapy-induced-01038srep22498
Source: Sun X, Bao J, Shao Y (2016), Mathematical Modeling of Therapy-induced Cancer Drug
        Resistance: Connecting Cancer Mechanisms to Population Survival Rates,
        Scientific Reports 6:22498 (PMC4772546).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> dict:
    # 1. Deterministic primary-tumor resistance takeover equilibrium & Jacobian eigenvalues (Eqs. 1-2)
    rS, rR, u, dSe, Tmax = sp.symbols("rS rR u dSe Tmax", positive=True)
    CS, CR = sp.symbols("CS CR", real=True)
    fS = rS * CS * (1 - (CS + CR) / Tmax) - u * CS - dSe * CS
    fR = rR * CR * (1 - (CS + CR) / Tmax) + u * CS

    assert sp.simplify(fS.subs({CS: 0, CR: Tmax})) == 0
    assert sp.simplify(fR.subs({CS: 0, CR: Tmax})) == 0

    J = sp.Matrix([[sp.diff(fS, CS), sp.diff(fS, CR)],
                   [sp.diff(fR, CS), sp.diff(fR, CR)]]).subs({CS: 0, CR: Tmax})
    assert J == sp.Matrix([[-(u + dSe), 0], [u - rR, -rR]])
    eigs = list(J.eigenvals().keys())
    assert set(eigs) == {-(u + dSe), -rR}
    assert sp.simplify(J.trace() - (-(u + dSe + rR))) == 0
    assert sp.simplify(J.det() - (u + dSe) * rR) == 0

    # 2. Angiogenic carrying-capacity equilibrium (Eq. 4) & T_max(C_K) monotonicity
    rK, Kmax, dK, KTm, y, CK = sp.symbols("rK Kmax dK KTm y CK", positive=True)
    fK = rK * y**3 * (1 - CK / Kmax) - dK * y**2 * CK
    ck_star = sp.solve(sp.Eq(fK, 0), CK)[0]
    ck_expected = rK * Kmax * y / (rK * y + dK * Kmax)
    assert sp.simplify(ck_star - ck_expected) == 0
    assert sp.simplify(sp.diff(ck_star, y) - dK * rK * Kmax**2 / (rK * y + dK * Kmax)**2) == 0
    tmax_ck = CK / (1 + CK / KTm)
    assert sp.simplify(sp.diff(tmax_ck, CK) - KTm**2 / (KTm + CK)**2) == 0

    # 3. DIRF linear ODE (Eq. 6) analytic solution, QSS (Eq. 7) & monotone feedback rates (Eqs. 8-11)
    t = sp.Symbol("t", real=True, nonnegative=True)
    VDS, KDS, dDIRF, D, CS_pos, F0 = sp.symbols("VDS KDS dDIRF D CS_pos F0", positive=True)
    F_qss = (VDS / dDIRF) * (D / (KDS + D)) * CS_pos
    F_t = F_qss + (F0 - F_qss) * sp.exp(-dDIRF * t)
    assert sp.simplify(sp.diff(F_t, t) - ((VDS * D / (KDS + D)) * CS_pos - dDIRF * F_t)) == 0
    assert sp.simplify(F_t.subs(t, 0) - F0) == 0
    assert sp.limit(F_t, t, sp.oo) == F_qss

    F, K1, K2, K3, Klam, qM, alpha, lam = sp.symbols("F K1 K2 K3 Klam qM alpha lam", positive=True)
    rS_til = rS * (1 + F / (K1 + F))
    rR_til = rR * (1 + F / (K2 + F))
    qM_til = qM * (alpha + F / (K3 + F))
    lam_til = lam * (F / (Klam + F))
    assert sp.simplify(sp.diff(rS_til, F) - rS * K1 / (K1 + F)**2) == 0
    assert sp.simplify(sp.diff(rR_til, F) - rR * K2 / (K2 + F)**2) == 0
    assert sp.simplify(sp.diff(qM_til, F) - qM * K3 / (K3 + F)**2) == 0
    assert sp.simplify(sp.diff(lam_til, F) - lam * Klam / (Klam + F)**2) == 0

    # 4. BRAFi+MEKi vs BRAFi+PI3Ki synergy mechanism (Eqs. 13-15), Eq. (3) sign audit, Bliss Eq. (16)
    B, M, P, dS, KB, KM, KDS1, KDS2, KP = sp.symbols("B M P dS KB KM KDS1 KDS2 KP", positive=True)
    dS_bm = dS * (B / (KB + B) + M / (KM + M))
    dirf_bm = (VDS / dDIRF) * (B / (KDS1 + B) + M / (KDS2 + M)) * CS_pos
    dirf_b = (VDS / dDIRF) * (B / (KDS1 + B)) * CS_pos
    dirf_pi3k = dirf_b * (KP / (KP + P))
    assert sp.simplify(sp.diff(dS_bm, M) - dS * KM / (KM + M)**2) == 0
    assert sp.simplify(sp.diff(dirf_bm, M) - (VDS / dDIRF) * CS_pos * KDS2 / (KDS2 + M)**2) == 0
    assert sp.simplify(sp.diff(dirf_pi3k, P) + dirf_b * KP / (KP + P)**2) == 0

    # Concrete Eq. (3) sign witness for dS = 0.6 > 0.5 at B/KB = M/KM = 9
    one_minus_dS_witness = 1 - sp.Rational(6, 10) * (sp.Rational(9, 10) + sp.Rational(9, 10))
    assert one_minus_dS_witness == sp.Rational(-2, 25)
    assert one_minus_dS_witness < 0

    # Bliss Independence survival identity (Eq. 16)
    R1, R2, R12 = sp.symbols("R1 R2 R12", real=True)
    CI = R12 - (R1 + R2 - R1 * R2)
    assert sp.simplify(CI - ((1 - R1) * (1 - R2) - (1 - R12))) == 0

    payload = {
        "problem_id": "mathematical-modeling-therapy-induced-01038srep22498",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "resistant_takeover_equilibrium_jacobian_and_angiogenesis",
                "eigenvalues": ["-(u + dSe)", "-rR"],
                "ck_equilibrium": str(ck_expected),
                "ok": True,
            },
            {
                "name": "dirf_ode_analytic_solution_qss_and_monotone_rates",
                "qss_limit": str(F_qss),
                "ok": True,
            },
            {
                "name": "braf_mek_vs_pi3k_synergy_eq3_sign_audit_and_bliss_identity",
                "witness_one_minus_dS_at_dS0p6": str(one_minus_dS_witness),
                "bliss_survival_identity_residual": 0,
                "ok": True,
            },
        ],
    }
    return payload

# PMC4772546, Eqs. 1–5, 10–12 and 15, initial data, Supplementary Table S1
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

S,Rc,M,K,q,u,d=sy.symbols('S R M K q u d',nonnegative=True)
after=sy.Matrix([S*(1-q*K),Rc*(1-u*K),M+q*K*(1-d)*S+u*K*Rc+u*K*M])
verify('total jump',sy.expand(sum(after)-S-Rc-M-K*(u*M-q*d*S))==0,after)
sample=after.subs({S:R(1,5),Rc:R(1,1000),M:0,q:R(1,10000),K:11000,u:R(1,20000),d:R(1,4)})
verify('interior jump before threshold',sample[0]<0 and sum(sample)<R(8,5),sample)
a,b=sy.Min(1,q*K),sy.Min(1,u*K)
M1=M+(1-d)*a*S+b*Rc+b*M
verify('capped extension',sy.expand(S*(1-a)+Rc*(1-b)+M1-S-Rc-M-b*M+a*d*S)==0,'bounded transfers')

payload = main()
payload["checks"].extend(checks)
payload["source_sha256"] = "df623e8df5f6ad66871b9e12d4a084a7a9c30ecd928a146588d54e93f446c85f"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
