# PMC8195438 · Fig 2, Eqs 1–10, binary flip with cusp · https://pmc-oa-opendata.s3.amazonaws.com/PMC8195438.1/PMC8195438.1.xml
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

x,a,b,y,M,c=s.symbols("x a b y M c")
f=-4*x**3-2*a*x-b
g=-y*((y-M)**2+c)
check("cusp discriminant",s.discriminant(f,x),-16*(8*a**3+27*b**2))
check("fold plus collision",s.discriminant(g,y),-4*c*(M**2+c)**2)
check("collision off Eq 2",g.subs({y:0,M:1,c:-1}))
check("zero slope",s.diff(g,y).subs({y:0,M:1,c:-1}))
check("two distinct folds",s.solve(g.subs({M:3,c:-4}),y)[-1],5)

payload = dict(problem_id='quantifying-transitions-elegans-data-nalpcbi1009034', tool='SymPy', verified=True,
               source_sha256='8fbcb3de6b313b4095be5a28950c475296eef7d7537470bc2b7913a26eb3ba68', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
