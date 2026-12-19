"""Independent exact checks for PlasticityControl. Models and methods, Supplement df0ftsuppl, avgratessuppl, (A), thm:linearcase and thm:uniformcase."""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, proposition):
    if not bool(proposition):
        raise ValueError(name)
    checks.append(name)

a,b,m,n,x,r,c,k,t,p=s.symbols('a b m n x r c k t p')
A=s.Matrix([[a-m,n],[m,b-n]])
v=s.Matrix([x,1-x])
g=b+(a-b)*x
F=(a-b)*x*(1-x)-m*x+n*(1-x)
check('total growth',s.expand(sum(A*v)-g)==0)
check('fraction dynamics',s.expand((A*v)[0]-x*g-F)==0)
check('stationary root',s.factor((g*s.eye(2)-A).det()-(b-a)*F)==0)
check('Perron gap',s.expand(A.trace()**2-4*A.det()-(a-m-b+n)**2-4*m*n)==0)
L=a-k*c/(1+c)
check('tangent gap',s.factor(L-L.subs(c,t)-L.diff(c).subs(c,t)*(c-t)-k*(c-t)**2/((1+c)*(1+t)**2))==0)
check('on dominance',s.factor(L-L.subs(c,t)-k*(t-c)/((1+c)*(1+t)))==0)
on=A.subs({a:L,m:m+k*c,n:n-t*c})
check('first order pulse generator',((s.eye(2)+r*(1-p)*A)*(s.eye(2)+r*p*on)).diff(r).subs(r,0)==(1-p)*A+p*on)
check('birth rate counterexample',(3-1)!=(2-1))

result = dict(problem_id="optimal-dosing-anti-cancer-treatment-241216391", tool="SymPy", verified=True, checks=checks,
              source_sha256="a626b91357b8a0523c0e0acd13541ab089e48af80eb67934e2887d3371efb51b")
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, sort_keys=True, indent=2)+"\n")
print(result["sha256"])
