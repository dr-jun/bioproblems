"""Independent exact checks for ProgenitorLikelihood. Equations (1)–(7), Propositions 2.1–2.2, Corollary 2.1, TROUPE."""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, proposition):
    if not bool(proposition):
        raise ValueError(name)
    checks.append(name)

t,a,b,d=s.symbols('t a b d',positive=True)
Q=s.Matrix([[-a,a],[0,0]])
check('no return equality',s.simplify(((Q+s.diag(b,d))*t).exp()[0,0]-s.exp((b-a)*t))==0)
Q=s.Matrix([[-2*a,a,a],[0,0,0],[0,0,0]])
check('potency row sums',Q*s.ones(3,1)==s.zeros(3,1))
check('entrywise one norm',sum(abs(x) for x in Q)==4*a)
check('induced one norm',Q.norm(1)==2*a)
p=((Q-b*s.eye(3))*t).exp()
check('single observed fate',s.simplify(p[0,1]-s.exp(-b*t)*(1-s.exp(-2*a*t))/2)==0)
check('positive penalty increases objective',s.simplify(s.diff(p[0,1]+4*a*d,a)).is_positive)

A,B,C,X,Y=s.symbols('A B C X Y',positive=True)
check('weighted progenitor decay',s.expand((C+1)/A*(-A*X)+C*X-B*Y)==-X-B*Y)
check('root split observation',s.simplify(b*p[0,1]*p[0,2]-b*s.exp(-2*b*t)*(1-s.exp(-2*a*t))**2/4)==0)

result = dict(problem_id="inferring-differentiation-dynamics-uno-20251209693214", tool="SymPy", verified=True, checks=checks,
              source_sha256="f1859aba9920c9259db3657bf271d1104d65286b4b7f88e9594cfb0330aceaca")
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, sort_keys=True, indent=2)+"\n")
print(result["sha256"])
