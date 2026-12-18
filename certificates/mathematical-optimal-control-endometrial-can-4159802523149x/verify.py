"""Exact checks for §7 of TrackBEight. See the note for the analytic proof.
https://doi.org/10.1038/s41598-025-23149-x · Eq. (1), matrix form (3), Theorems 4.3 and 5.4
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


T,A,C,D,U,z=s.symbols("T A C D U z",real=True)
# Effective coefficients after taking powers. Zero drug inputs and D=U=0.
F=s.Matrix([2*T*(1-T/2)-T*A-T+A, C/10+19*T*A/10-A*C-A,
            C*(1-C/4)-3*A*C/(2*(1+C))])
p={T:1,A:1,C:1}
test("coexistence",F.subs(p)==s.zeros(3,1))
J=F.jacobian([T,A,C]).subs(p)
test("exact derivative",J==s.Matrix([[-2,0,0],[R(19,10),-R(1,10),-R(9,10)],[0,-R(3,4),R(1,8)]]))
P=(z+R(1,10))*(z-R(1,8))-R(27,40)
zero("charpoly",(z*s.eye(3)-J).det()-(z+2)*P)
zero("block determinant",P.subs(z,0)+R(11,16))
test("positive root",P.subs(z,0)<0<P.subs(z,1))
zero("P3 cell formula", (1+1)*R(3,4)/R(3,2)-1)
zero("P3 activated formula consistency", (1-R(19,10))/(R(1,10)-1)-1)
zero("P1 residual", F[0].subs({T:R(10,19),A:0,C:0})-R(90,361))
zero("P2 activation residual", F[1].subs({T:1,A:0,C:4})-R(2,5))
zero("matrix S1 sign discrepancy", 2*T*(1-T/2)-T-(-3*T-T**2)-4*T)
zero("matrix S4 extra factor",(-A*C*D/(1+D)+A*D/(1+D)).subs({A:1,C:0,D:1})-R(1,2))
g,h,w,m,b=s.symbols("g h w m b",positive=True)
zero("weighted transfer", h/g*(-g*T*A)+h*T*A)
zero("logistic cap",m-4*b*m*T*(1-b*T)-m*(1-2*b*T)**2)


literal = F.copy()
literal[0] = -3*T-T**2-T*A+5*A
test("matrix reading equilibrium",literal.subs(p)==s.zeros(3,1))
poly = (z*s.eye(3)-literal.jacobian([T,A,C]).subs(p)).det()
zero("literal cubic", poly-(z**3+239*z**2/40-135*z/16-R(127,40)))
test("matrix reading unstable",poly.subs(z,0)<0<poly.subs(z,2))

payload = {
    "problem_id": "mathematical-optimal-control-endometrial-can-4159802523149x",
    "tool": "SymPy",
    "verified": True,
    "checks": checks,
    "source_sha256": "a25c09331f42a9519e1a79cc9ae59d361a3cd8556c2abe0fd1b5c14149e2ce65",
    "reference": "Eq. (1), matrix form (3), Theorems 4.3 and 5.4",
    "scope": "Exact calculations in section 7 of TrackBEight. See proof note for analytic steps."
}
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n", encoding="utf-8")
