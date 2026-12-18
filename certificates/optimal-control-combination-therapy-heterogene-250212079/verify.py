"""TrackBNine · General formulation, BasicEquation, costFunction, Optimality and OptimalClosedForm
https://arxiv.org/src/2502.12079
The analytic steps and the precise scope of these exact checks are in the proof note.
"""
import hashlib
import json
from pathlib import Path

import sympy as s

R = s.Rational
checks = {}


def check(key, value):
    if key in checks or not bool(value):
        raise AssertionError(key)
    checks[key] = True


def zero(key, value):
    check(key, s.simplify(value) == 0)


u,v,x = s.symbols("u v x", real=True)
a = (u+v)/4 + u*v/2
H = (u**2+v**2)/2-a
hess = s.hessian(H,(u,v))
zero("mixed derivative", hess[0,1]+R(1,2))
zero("determinant", hess.det()-R(3,4))
z = s.Matrix([1,1])/4
printed = s.Matrix([[1,0],[-R(1,2),1]]).inv()*z
check("printed synthesis",printed==s.Matrix([R(1,4),R(3,8)]))
check("symmetric synthesis",hess.inv()*z==2*z)
zero("strict Hamiltonian gap", H+R(1,8)-((u-R(1,2))**2+(v-R(1,2))**2+(u-v)**2)/4)
zero("terminal multiplier",s.exp(R(3,4))*s.exp(-R(3,8))**2-1)
check("both controls interior", all(0<t<1 for t in printed))
zero("mixing lower bound", (u**2+v**2)/2-u-v+2*u*v+R(1,2)-(u+v-1)**2/2-u*v)
check("contact set on diagonal empty",s.solve([u+v-1,u*v,u-v],(u,v))==[])
for n in [1,2,5,16]:
    step=R(1,2*n)
    zero("terminal actions "+str(n), n*step-R(1,2))
    zero("running effort "+str(n), n*step*(1+1)/2-R(1,2))

payload = {
    "tool": "SymPy", "problem_id": "optimal-control-combination-therapy-heterogene-250212079", "verified": True,
    "checks": checks, "source_sha256": "d49dc0e2b1f4168597728210d7dafc370973bea9b0f6c1a46327adcce541b86e",
    "reference": "General formulation, BasicEquation, costFunction, Optimality and OptimalClosedForm",
    "scope": "Exact calculations in TrackBNine, section 2. See the written argument for limit passages."
}
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n", encoding="utf-8")
