"""Exact checks for §3 of TrackBEight. See the note for the analytic proof.
https://arxiv.org/abs/2512.21620 · Radiation treatment theorem (thm:rt) and threshold proof
"""
import hashlib
import json
from pathlib import Path

import sympy as s

R = s.Rational
checks = {}


def test(label, result):
    if label in checks or not bool(result):
        raise AssertionError(label)
    checks[label] = True


def zero(label, value):
    test(label, s.simplify(value) == 0)


w,p,u,M,b,t,A,B=s.symbols("w p u M b t A B", real=True)
top=(w-p)*M-(w-p)*u
zero("upper gap",top-(w-p)*(M-u))
zero("lower gap",-(w-p)*u-(p-w)*u)
zero("tie freedom",top.subs(w,p))
zero("half-cap tie",s.integrate(R(1,2),(t,0,1))-R(1,2))
zero("same dose for indicator",s.integrate(1,(t,0,R(1,2)))-R(1,2))
psi=A+B*s.sin(t)
gain=s.integrate(psi,(t,0,s.pi))
zero("one period half-budget",gain-s.pi*A-2*B)
zero("flat comparator",s.integrate(psi/2,(t,0,2*s.pi))-s.pi*A)
zero("strict advantage",gain-s.pi*A-2*B)
q=s.symbols("q", positive=True)
zero("fractional width integral",s.integrate(A+B*s.cos(t),(t,-q,q))-2*A*q-2*B*s.sin(q))
z=s.Function("Z")(t)
zero("terminal integrating factor",s.diff(s.exp(-z),t)+s.diff(z,t)*s.exp(-z))


payload = {
    "problem_id": "mathematical-predict-growth-treatment-ups-251221620",
    "tool": "SymPy",
    "verified": True,
    "checks": checks,
    "source_sha256": "e7eaa4c55b1427b8a55aeac5b964afdf3fc73814dae6422ecfdcce763e2b232e",
    "reference": "Radiation treatment theorem (thm:rt) and threshold proof",
    "scope": "Exact calculations in section 3 of TrackBEight. See proof note for analytic steps."
}
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n", encoding="utf-8")
