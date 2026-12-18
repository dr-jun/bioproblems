"""Exact checks for §5 of TrackBEight. See the note for the analytic proof.
https://arxiv.org/abs/1806.10627 · Systems (2) and (15), profiles (13) and (24), conditions (6)–(9), (16)–(19)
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


T, h, e, D, Xi, a, delta, U, V, C = s.symbols("T h e D Xi a delta U V C", positive=True)
d = D*(1-h)
nu = d*e
rate = -e*T*(1-T)
logu = e*((1+h)*T-1)
logv = 2*d*e*T/Xi
logc = e*((3+h)*T-2)
zero("zero flux",d*logc+nu-d*logu-Xi*logv)
zero("v amplitude",nu*2*d*e/Xi-delta*(2*d*nu*e/(Xi*delta)))
zero("enzyme ODE divided by u",D*(s.diff(logu,T)*rate+logu**2)+nu*logu-D*h*e**2+
     D*e**2*(1+h)*(2+h)*T*(1-T))
zero("matrix power",2*d/Xi*(Xi*h/(2*d))-h)
y=s.symbols("y",real=True)
# d=1,D=2,xi=2,p=1/2,chi=nu=beta=delta=1,alpha=15/2,C_c=C_F=1
zero("printed V coefficient",R(5,2)*3/(R(15,2)*2*R(1,2))-1)
vp=1/(1+s.exp(-y))
up=s.exp(-y)/(1+s.exp(-y))**3
zero("printed profile squared residual", (s.diff(vp,y)**2-up**2*vp).subs(y,0)-R(7,128))
uc=s.exp(-y)/(1+s.exp(-y))**R(3,2)
cc=s.exp(-2*y)/(1+s.exp(-y))**R(7,2)
zero("corrected enzyme",2*s.diff(uc,y,2)+s.diff(uc,y)+R(15,2)*cc-uc)
zero("corrected v",s.diff(vp,y)-uc*s.sqrt(vp))
zero("corrected transport",s.diff(cc,y)+cc-cc*s.diff(uc,y)/uc-2*cc*s.diff(vp,y)/vp)
# System (15). R0 is the positive square root in the wave speed.
chi,xi,m,l,alpha,beta,R0,du,dc,mu,delta,u,v,c=s.symbols("chi xi m l alpha beta R0 du dc mu delta u v c", positive=True)
H=m*l
speed=xi*H/R0
q=xi*(delta*alpha+beta*H)/(m*(chi*alpha+xi*H))
U0=chi*alpha*H*(chi*alpha+xi*H)/((delta*alpha+beta*H)*R0**2)
A=H*U0*q/(alpha*speed)
B=(delta*alpha+beta*H)/(alpha*m)
w=1-A*v-B*u
wp=A*(speed*v+alpha*c-beta*u)/U0-B*v
zero("growth matrix residual",speed*wp-q*delta*u+q*m*(1-l*c-w))
zero("combined transport velocity",chi*(v+beta*R0*u/(chi*alpha))+xi*wp/q-R0*c)
cp=-R0*c*(1-c)/dc
zero("growth cell residual",dc*s.diff(cp,c)*cp+speed*cp-2*R0*c*cp+(xi*H-R0**2)/dc*c*(1-c))
witness={chi:1,xi:1,m:1,l:R(1,2),alpha:1,beta:1,R0:R(1,2),delta:R(1,4)}
zero("diffusivity", U0.subs(witness)-4)
zero("admissible q", q.subs(witness)-R(1,2))
zero("positive matrix floor",(1-B*alpha/beta).subs(witness)-R(1,4))


payload = {
    "problem_id": "exact-traveling-wave-solutions-one-180610627",
    "tool": "SymPy",
    "verified": True,
    "checks": checks,
    "source_sha256": "cec46369d92f955deb3b2da8293717ebdcd3391ef1da50f24d9df3824ddee848",
    "reference": "Systems (2) and (15), profiles (13) and (24), conditions (6)–(9), (16)–(19)",
    "scope": "Exact calculations in section 5 of TrackBEight. See proof note for analytic steps."
}
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n", encoding="utf-8")
