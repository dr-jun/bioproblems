"""ODE Tumor Growth Models, Eqs. (1)–(5), model comparison and power-law discussion. https://arxiv.org/src/1312.4857"""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, prop):
    if not bool(prop):
        raise ArithmeticError(name)
    checks.append(name)

t,r,k,x,a=s.symbols('t r K x a',positive=True)
K=s.Rational(88,7)
p=(1+t)**2
q=K/(1+s.Rational(81,7)*s.exp(-t*s.log(s.Rational(27,5))))
check('power exact',s.simplify(p.diff(t)-2*s.sqrt(p))==0)
check('logistic exact',s.simplify(q.diff(t)-s.log(s.Rational(27,5))*q*(1-q/K))==0)
check('three points and a fourth',all(s.simplify(p.subs(t,i)-q.subs(t,i))==0 for i in range(3)) and q.subs(t,3)<K<p.subs(t,3))
g=[r,r*s.exp((a-1)*x),r*(1-s.exp(x)/k),r*(k*s.exp(-x)-1),r*(s.log(k)-x)]
for i,c in enumerate([0,a-1,1,-1,0]):
    check('log-speed derivative '+str(i),s.simplify(g[i].diff(x,2)-c*g[i].diff(x))==0)
check('nesting',g[1].subs(a,1)==g[0])
check('constant trajectory',all(s.simplify(v.subs(k,s.exp(x)))==0 for v in g[2:]))

result=dict(problem_id="comparison-catalog-intrinsic-tumor-growth-13124857",tool="SymPy",verified=True,checks=checks,source_sha256="8f3ba3f26ffd8a5041dca5cf7613a2e776db0dba9bc262239e57d7a782c97c72")
result["sha256"]=hashlib.sha256(json.dumps(result,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
print(result["sha256"])
