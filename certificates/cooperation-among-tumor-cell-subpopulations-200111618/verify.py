# arXiv:2001.11618v1 · Replicator equations and simplified public goods model fit-exsi and fit+exsi · https://arxiv.org/abs/2001.11618v1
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

a,b,x,y,p,k,h=s.symbols('a b x y p k h',positive=True)
den=lambda t:(1+a*t)*(1+b*t)
g=lambda t:a*t/(1+a*t)-b*t/(1+b*t)
check("two frequencies",g(y)-g(x),(a-b)*(y-x)*(1-a*b*x*y)/(den(x)*den(y)))
check("stationary point",g(x).diff(x),(a-b)*(1-a*b*x*x)/den(x)**2)
check("interior equation",(p-g(x))*den(x),a*b*p*x*x+(p*(a+b)+b-a)*x+p)
check("maximum at half",g(R(1,2)).subs({a:4,b:1}),R(1,3))
check("cost tangent",(R(1,3)-g(x)).subs({a:4,b:1}),(2*x-1)**2/(3*(1+4*x)*(1+x)))
F=x**h/(k**h+x**h)
E=-x*F.diff(x,2)/F.diff(x)
check("Hill curvature",E,1-h+2*h*F)
check('curvature derivative',E.diff(x),2*h*h*k**h*x**(h-1)/(k**h+x**h)**2)

payload = dict(problem_id='cooperation-among-tumor-cell-subpopulations-200111618', tool='SymPy', verified=True,
               source_sha256='0e4615cad7e4b2c4238efd1d5e769f9fb5b5460956ec83b4d16f9cd2445ea802', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
