"""Reproducible checks for PMC8577313 · Fig. 4b–e, Extended Data 9, Methods KCA and Calculating Time Spent in Each State."""
import hashlib
import json
from pathlib import Path
import sympy as s
Q = s.Rational
checks = {}


def check(name, predicate, value=True):
    if not bool(predicate) or name in checks:
        raise ValueError(name)
    checks[name] = str(value)


def zero(name, expression):
    check(name, s.simplify(expression) == 0, 0)


from itertools import product
x,p,q,r=s.symbols("x p q r")
def T(x):
    return s.Matrix([[1+x,1-x],[1-x,1+x]])/2
zero("stationary",sum(T(x)[:,0])-1)
for u in range(1,7):
    M=T(x)**u
    kin=M*M.T/2
    check(f"distance {u}",(kin-T(x**(2*u))/2).applyfunc(s.expand)==s.zeros(2))
    check(f"signed ambiguity {u}",(kin-kin.subs(x,-x)).applyfunc(s.expand)==s.zeros(2))
zero("squared matrix separation",sum(e**2 for e in T(x)-T(-x))-4*x**2)
for u,v in product([1],range(2,5)):
    for leaves in product(range(2),repeat=3):
        a,b,c=leaves
        def prob(z):
            return sum(T(z**(v-u))[j,i]*T(z**u)[a,j]*T(z**u)[b,j]*T(z**v)[c,i]/2 for i,j in product(range(2),repeat=2))
        zero(f"triple {u},{v} {leaves}",prob(x)-prob(-x))
A=s.Matrix([[p,1-p],[q,1-q]]);B=s.Matrix([[r,1-r],[1-r,r]])
zero("branch likelihood product",sum(A[0,i]*B[1,j] for i,j in product(range(2),repeat=2))-sum(A[0,:])*sum(B[1,:]))
for sign in (-1,1):
    H=T(Q(sign,2))
    w=[H[0,j]**2/2 for j in range(2)]
    check(f"ancestral posterior {sign}",w[0]/sum(w)==Q(5+4*sign,10),w[0]/sum(w))


payload = dict(problem_id='single-molecule-imaging-transcription-s4158602024324', source_xml_sha256='936ff11e3f40b294604ead164f0687d7c09bb81b2aa4ed5c4ebd7036d0ff207d',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n")
