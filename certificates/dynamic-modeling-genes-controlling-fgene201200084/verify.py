# PMC3357477 · Eqs. 1–4, stem and early progenitor compartments · https://pmc.ncbi.nlm.nih.gov/articles/PMC3357477/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, expected=0):
    difference = s.factor(value - expected)
    if difference != 0:
        raise AssertionError((name, difference))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

t,w,p,m,S,A,x,y=s.symbols('t w p m S A x y',real=True)
r=w*(2*p-1);v=w*m
N=S*s.exp((r-v)*t)
B=(A+S)*s.exp(r*t)-N
check('normal equation',N.diff(t),(r-v)*N)
check('abnormal equation',B.diff(t),r*B+v*N)
check('initial state',B.subs(t,0),A)
check('sum independence',s.diff(B+N,m))
check('fraction change',s.diff(N/(N+B),t),-v*N/(N+B))
check('no transfer',B.subs(m,0),A*s.exp(r*t))
check('zero renewal drift',s.simplify((N+B).subs(p,R(1,2))),S+A)
bad=2*(2*p-m); normal=2*p-m;abnormal=m;exit_rate=2*(1-p)
check('printed outflow excess',bad+abnormal+exit_rate-2,2*p-m)
check('zero mutation full renewal printed',bad.subs({p:1,m:0}),4)
check('repair conservation',normal+abnormal+exit_rate,2)
check('symmetry of growth and transfer',s.Matrix([[r-v,0],[v,r]]).det(),r*(r-v))
check('split rate non-identifiability',(s.Matrix([2*(2*R(3,4)-1),2*R(1,4)])-s.Matrix([4*(2*R(5,8)-1),4*R(1,8)])).norm())

payload = dict(problem_id='dynamic-modeling-genes-controlling-fgene201200084', tool='SymPy', verified=True,
               source_sha256='067fd9b4a77336cd333e818a399954959dfce51836f35248ca76a7f8e61653e8', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
