"""Independent mathematical checks. PMC10864923, Model development, six balance ODEs, circadian renal function and Table 1."""
import hashlib
import json
from pathlib import Path
import sympy as s
from sympy import Rational as Q

checks = []
def check(label, condition):
    if not bool(condition):
        raise ArithmeticError(label)
    checks.append(dict(name=label, ok=True))

def same(label, lhs, rhs):
    check(label, s.simplify(lhs-rhs) == 0)

g,b,e,i,z,c,u,w,d,h,k,l,f,p,t,alpha,beta,gamma,delta,eta,xi=s.symbols('g b e i z c u w d h k l f p t alpha beta gamma delta eta xi',positive=True)
q=k*g*z-l*c
F=f*(1-p*s.cos(s.pi*t/12))
G=alpha*g-beta*b
B=gamma*b-delta*e
E=eta*e-xi*i
v=s.Matrix([u-d*g-G-q,G-B-F*b,B-E,E,w-h*z-q,q-h*c])
same('binder total',v[4]+v[5],w-h*(z+c))
same('potassium total',sum(v[:4])+v[5],u-d*g-F*b-h*c)
same('daily mean',s.integrate(F,(t,0,24))/24,f)
for j,a in enumerate((g,b,e,i,z,c)):
    check('inward '+str(j),s.expand(v[j].subs(a,0)).is_nonnegative)
Z=s.Symbol('Z')
J=s.Matrix([v[j].subs(z,Z-c) for j in (0,1,2,3,5)]).jacobian([g,b,e,i,c])
for j,m in enumerate([-d,-F,0,0,-h]):
    same('loss column '+str(j),sum(J[:,j]),m)
same('positive return coupling',J[0,4],k*g+l)
same('positive binding coupling',J[4,0].subs(Z,z+c),k*z)

report = dict(problem_id="potassium-homeostasis-therapeutic-inte-01002psp413084", tool="sympy-"+s.__version__, verified=True,
              source_sha256="7e3927aa4f9e60bf9162e1e5f4e53ff5b8d2e25c870d43dd3cbba186774d156d", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
