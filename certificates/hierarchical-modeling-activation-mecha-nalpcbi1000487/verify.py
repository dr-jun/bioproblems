"""Independent mathematical checks. PMC2722018, Tables 1–2, MM-GBSA, targeted dynamics and binding energies."""
import hashlib
import json
from pathlib import Path
import sympy as s
from sympy import Rational as Q

checks = []
def check(label, condition):
    if not bool(condition):
        raise ArithmeticError(label)
    checks.append(dict(name=label, ok=True))

def same(label, lhs, rhs):
    check(label, s.simplify(lhs-rhs) == 0)

data=[
([-644177,-639972,-644969,-644844,-647325,-640213],[-330607,-333170,-326969,-328557,-328363,-335768],[320186,320767,320376,320124,319829,319503],[1445,-1608,-3170]),
([-492332,-479976,-484915,-507857,-508979,-505656],[-342664,-353689,-347783,-343154,-344416,-347449],[323885,323984,324245,326168,325946,326757],[-18298,-21692,-22919])]
for j,(e,g,t,expected) in enumerate(data):
    f=[a+b-c for a,b,c in zip(e,g,t)]
    gaps=[f[i+3]-f[i] for i in range(3)]
    check('active minus inactive cents '+str(j),gaps==expected)
    for i in [1,2]:
        same('cycle '+str((j,i)),gaps[i]-gaps[0],(f[i+3]-f[3])-(f[i]-f[0]))
        check('roundoff robust '+str((j,i)),gaps[i]+20<gaps[0])
same('ABL active gas sum',-794054-154894+304095,-644853)
same('corrected ABL gap',-644853-328557-320124+1294970,1436)
k,N,x,z=s.symbols('k N x z',positive=True)
U=k*(x-z)**2/(2*N)
same('forced motion',s.diff(U,x),k*(x-z)/N)
same('moving reference',s.diff(U,z),-s.diff(U,x))
a,b,u=s.symbols('a b u',positive=True)
same('rate ambiguity',u*a/(u*a+u*b),a/(a+b))

report = dict(problem_id="hierarchical-modeling-activation-mecha-nalpcbi1000487", tool="sympy-"+s.__version__, verified=True,
              source_sha256="01c0e56da0abd47aff55924d448d1e788dd210853c50768fd726b2e01e8d0dde", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
