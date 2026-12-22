# PMC9693125 · Eqs. (1)–(6), type II epithelial cells and functional subunits
import json, hashlib
from pathlib import Path
import sympy as s

Q = s.Rational
checks = {}


def test(name, claim, value=True):
    if not claim or name in checks:
        raise ValueError(name)
    checks[name] = str(value)


def zero(name, expr):
    test(name, s.simplify(expr) == 0, 0)


x,a,b,k,y=s.symbols('D alpha beta gamma h',positive=True)
p=s.exp(-a*x-b*x*x)
for n in [1,2,3,5,10]:
    v=1-(1-p)**n
    zero('baseline '+str(n),v.subs(x,0)-1)
    zero('loss '+str(n),s.diff(v,x)+n*p*(1-p)**(n-1)*(a+2*b*x))
    zero('tail '+str(n),s.limit(v,x,s.oo))
L=1/(1+s.exp(4*k*(1-y)))
N=(1-s.erf(s.sqrt(s.pi)*k*(1-y)))/2
for f,name in [(L,'logistic'),(N,'normal')]:
    zero('middle '+name,f.subs(y,1)-Q(1,2))
    zero('slope '+name,s.diff(f,y).subs(y,1)-k)
test('different cubic',s.simplify((s.diff(L,y,3)-s.diff(N,y,3)).subs(y,1))!=0)


payload = dict(problem_id='agent-based-model-radiation-0ijms232213920', source_xml_sha256='1e32811a73a1c56a64f4640c9d95fa2edd6fa862915915a18f47736539f45d26',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
