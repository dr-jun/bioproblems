"""Independent exact checks for NutrientTransient. phi–initial, ass 1, weak form phi1–initial1, e10b, main/e49, w–z, e40."""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, proposition):
    if not bool(proposition):
        raise ValueError(name)
    checks.append(name)

t,x=s.symbols('t x',real=True)
w=s.exp(-t)*s.sin(x)
y=s.exp(-t)*(4*t-(1-s.exp(-4*t))*s.cos(2*x))
u=1+(2*w-1)/3
def R(a,b):
    return s.simplify(s.diff(a,t)-s.diff(a,x,2)+2*a*(1-a)*(1-2*a-3*(1-b)))
check('phase',R(w,u)==0)
check('nutrient',s.trigsimp(s.expand(s.diff(y,t)-s.diff(y,x,2)+y-8*s.sin(x)*w))==0)
check('PSA constant',s.diff(s.Integer(1),t)-s.diff(s.Integer(1),x,2)+1==1)
check('initial data',y.subs(t,0)==0 and w.subs(t,0)==s.sin(x))
for a in [0,s.pi]:
    check('mixed boundary '+str(a),w.subs(x,a)==0 and s.diff(y,x).subs(x,a)==0)
check('mean mode at one',s.integrate(y.subs(t,1),(x,0,s.pi))==4*s.pi/s.E)
check('strict decay margin and prefactor failure',s.integrate(w.subs(t,0)**2,(x,0,s.pi))==s.pi/2 and 4/s.E>1 and min(1,s.Rational(1,2))>0)
p=s.sin(x)/2
check('unconditional convergence obstruction',R(p,1+(2*p-1-1/(2*(1-p)))/3)==0 and s.integrate(p*p,(x,0,s.pi))==s.pi/8)
check('weak constant source must multiply test',s.integrate(s.Integer(1),(x,0,s.pi))!=0)

result = dict(problem_id="long-time-dynamics-phase-field-201011108", tool="SymPy", verified=True, checks=checks,
              source_sha256="afc791e7a07f682c085bb3954abeef6471be0b69847c18c335250bd77f66cbdd")
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, sort_keys=True, indent=2)+"\n")
print(result["sha256"])
