# PMC4263113 · Eqs. (1), (2), (7)–(13), Tables 1–4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4263113/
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

u,v,z,a,b,h=s.symbols('u v z a b h',real=True)
Y=s.Matrix([[1,2],[0,1]])
p=s.Matrix([u,v])
check("first monomial log", (Y.T*p)[0],u)
check("second monomial log",(Y.T*p)[1],2*u+v)
check("printed row minus column at log c=(1,1)",((Y-Y.T)*s.ones(2,1))[0],2)
check("2D block determinant",s.Matrix([[a,b],[h,0]]).det(),-b*h)
check("fold derivative under linear rescaling",s.diff(a*(z**3-z+b),z),a*(3*z**2-1))
check("degenerate zero not fold",(s.diff(z**3,z,2)).subs(z,0))
check("shared time factor leaves zeros",s.expand(a*(b*u-h*v)-((a*b)*u-(a*h)*v)))
check("table 1 threshold separation",R(10973-7079,10**6),R(1947,500000))

payload = dict(problem_id='method-inverse-bifurcation-biochemical-switc-s1291801401142', tool='SymPy', verified=True,
               source_sha256='e738d0f949d3b04605aa730f23269ac6b9c7cdc94a2ab655b829ffcee1b70733', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
