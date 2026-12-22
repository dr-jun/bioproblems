"""Independent mathematical checks. PMC12439283, Eqs. (1)–(3), Tables 2–3, exposure matching and efficacy."""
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

x,y,z=s.symbols('x y z',nonnegative=True)
L=[240*x+1670*y+5000*z,162*x+1300*y+2500*z,263*x+1220*y+830*z]
same('first dominated',L[0]-L[1],78*x+370*y+2500*z)
same('weight boundary',L[2]-L[1],101*x-80*y-1670*z)
for j,w in enumerate([(1,0,0),(0,1,0),(0,0,1),(80,101,0)]):
    losses=[p.subs(dict(zip((x,y,z),w))) for p in L]
    check('optimizer '+str(j),[i for i,t in enumerate(losses) if t==min(losses)]==[[1],[2],[2],[1,2]][j])
for i,h in enumerate([500,750,917]):
    same('joint lower '+str(i),max(0,h+667-1000),[167,417,584][i])
    same('joint upper '+str(i),min(h,667),[500,667,667][i])
b,a,t=s.symbols('b a t',real=True)
P=1/(1+s.exp(-b*t-a))
same('exposure slope',s.diff(P,t),b*P*(1-P))

report = dict(problem_id="population-pharmacokinetics-exposure-r-01002psp470050", tool="sympy-"+s.__version__, verified=True,
              source_sha256="43cb34a2d62dad4442d974462a8d089403bbca87e081ac92ce510ac2661c6ce4", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
