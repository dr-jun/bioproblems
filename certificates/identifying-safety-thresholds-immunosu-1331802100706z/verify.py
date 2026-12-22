"""Exact checks. PMC8478771, equations (1)–(5), Figs. 5, 7 and 8. https://pmc.ncbi.nlm.nih.gov/articles/PMC8478771/"""
from pathlib import Path
import hashlib
import json
import sympy as s

checks = []
def check(name, expr):
    v = s.simplify(expr)
    if v != 0:
        raise ArithmeticError((name, v))
    checks.append(dict(identity=name, residual=str(v)))

b,k,t,m,u,L,K,D,r=s.symbols('b k t m u L K D r',positive=True)
Y=b*(1-m+m*s.exp(-k*t))
Z=b*(1+u*s.exp(-k*(1+u)*t))/(1+u)
for name,w,a,c in [('production',Y,1-m,1),('clearance',Z,1,1+u)]:
    check(name+' initial',w.subs(t,0)-b)
    check(name+' ODE',w.diff(t)-k*(b*a-c*w))
    check(name+' limit',s.limit(w,t,s.oo)-b*a/c)
check('same plateau',Y.subs(m,u/(1+u)).limit(t,s.oo)-Z.limit(t,s.oo))
check('different slopes',(Y.subs(m,u/(1+u)).diff(t)-Z.diff(t)).subs(t,0)-k*b*u**2/(1+u))
check('equality surface',Y.subs(s.exp(-k*t),(L-b*(1-m))/(b*m))-L)
check('exposure order',m*D/(K+D)-m*r/(K+r)-m*K*(D-r)/(K+D)/(K+r))
check('kernel mass',s.integrate(k*s.exp(-k*(t-r)),(r,0,t))+s.exp(-k*t)-1)
check('threshold example',Y.subs({b:6,m:s.Rational(2,3),k:1,t:s.log(4)})-3)

payload = dict(problem_id="identifying-safety-thresholds-immunosu-1331802100706z", tool="SymPy", checks=checks,
               source_sha256="440439bc03f9d514bfc55c23160cb5473fea00b56bc4368ed70129f8797967b2", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
