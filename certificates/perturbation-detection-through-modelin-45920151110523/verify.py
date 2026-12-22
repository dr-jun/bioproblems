"""Reproducible checks for PMC5026418 · §§3.4–3.6, Eqs. (4)–(10), Appendix A."""
import hashlib
import json
from pathlib import Path
import sympy as s
Q = s.Rational
checks = {}


def check(name, predicate, value=True):
    if not bool(predicate) or name in checks:
        raise ValueError(name)
    checks[name] = str(value)


def zero(name, expression):
    check(name, s.simplify(expression) == 0, 0)


def zero(name,x):check(name,s.simplify(x)==0 or s.simplify(x).is_zero_matrix,0)
g,a,b,u,v,r=s.symbols('g a b u v r',real=True)
W=s.Matrix([[0,1],[1,0]])
H=s.eye(2)-g*W
R=s.eye(2)+g*W
zero('inverse relation',H*R-(1-g**2)*s.eye(2))
zero('quadratic form',(s.Matrix([[a,b]])*H*s.Matrix([a,b]))[0]-((1-g)*(a+b)**2+(1+g)*(a-b)**2)/2)
L=s.Matrix([[1,2],[3,4]])
x=s.Matrix([u,v])
zero('exchange mean',L*W*R*W*x-L*R*x)
zero('exchange covariance',L*W*R*W*L.T-L*R*L.T)
zero('signed scale mean',r*L*R*x/r-L*R*x)
zero('signed scale variance',r*L*R*(r*L).T/r**2-L*R*L.T)
check('distinct supports',list(W*s.Matrix([1,0]))==[0,1])
check('connected example',R.subs(g,Q(1,2)).is_positive_definite)
check('four different configurations',len({tuple(X) for X in (L,-L,L*W,-L*W)})==4)
zero('direction flip',s.diag(1,-1)*R*s.diag(1,-1)-R.subs(g,-g))


payload = dict(problem_id='perturbation-detection-through-modelin-45920151110523', source_xml_sha256='d3e1e662f4e235cc48dc4683b68f7cc06f4e6554e16c64bc76460cce708a23d5',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n")
