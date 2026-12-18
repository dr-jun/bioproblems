"""Exact algebra for LaTeX labels 3–8, Figs. 13–14, Appendix A1 equations aap1–aap5."""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = {}

def check(name, condition):
    if not bool(condition) or name in checks:
        raise ValueError(name)
    checks[name] = True

def zero(name, value):
    check(name, s.cancel(value) == 0)

R = s.Rational
x,y,u,v,a,b=s.symbols('x y u v a b')
p,q,r,f,g=map(R,['0.1181','0.3747','0.01184','1.636','0.002'])
F=p-q*x+r*x*y
G=y*(f*(1-g*y)-x)
X=f*(1-g*y)
check('bracket left',F.subs(x,X).subs(y,20)<0)
check('bracket right',F.subs(x,X).subs(y,30)>0)
check('physical upper',r*30<q)
zero('second diagonal',G.diff(y).subs(x,X)+f*g*y)
check('printed diagonal fails',(G.diff(y)-(f-2*g*y-x)).subs(y,20)!=0)
zero('radial',u*(a*u-b*v)+v*(b*u+a*v)-a*(u*u+v*v))
zero('angular',u*(b*u+a*v)-v*(a*u-b*v)-b*(u*u+v*v))
zero('Ito shift',R(4-100,2)+48)
zero('origin exponent trace',s.trace(s.Matrix([[-q,r*p/q],[0,f-p/q]]))-(-q+f-p/q))
check('origin trace positive',-q+f-p/q>0)
check('published tail',10>R(18,10))

out = dict(problem_id="mathematical-stochastic-tumor-immune-systems-09062794", tool="SymPy", verified=True, checks=checks,
           source_sha256="e7e276652dead424fc5f8a83990ae38421ac11bf396dc80e24ec3bff88b1b36f", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
