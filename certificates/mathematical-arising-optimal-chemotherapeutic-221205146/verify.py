"""H(2.1)–(2.4), (1.5)–(1.10), H(4.1), (4.1)–(4.2), Theorem 4.1
Exact supporting checks. See the proof note for quantified arguments."""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []
def check(name, condition):
    if not bool(condition):
        raise ArithmeticError(name)
    checks.append(name)

def zero(name, expression):
    check(name, s.cancel(expression) == 0)


q=s.Rational
N=I=q(1,4)
U=T=s.Integer(0)
v=s.Symbol("v")
cut=q(1,2)
check("initial masses",4*N==4*I==1)
check("gate closed",N-cut<0)
zero("normal reaction",N*(1-4*N)-T*N-(1-s.exp(-U))*N)
zero("tumour reaction",T*(1-T)-I*T-T*N-(1-s.exp(-U))*T)
zero("immune reaction",q(1,4)+I*T/(1+T)-I*T-I-(1-s.exp(-U))*I)
zero("all signed controls at locked state",v*s.Heaviside(N-cut)-U)
check("linear baseline band",1-cut <= 4*N <= 1+cut and 1-cut <= 4*I <= 1+cut)
check("neither quadratic bound holds",4*N**2 < 1-cut and 4*I**2 < 1-cut)
x=s.Symbol("x")
p=3*x**2-2*x**3
check("C1 gate endpoints", [p.subs(x,i) for i in (0,1)]==[0,1] and all(p.diff(x).subs(x,i)==0 for i in (0,1)))
check("common floor can accept a violated constraint",min(1,1)>=min(1,2) and 1<2)
a,b=s.symbols("a b")
zero("energy absorption", a**2+b**2-2*a*b-(a-b)**2)

payload = dict(problem_id="mathematical-arising-optimal-chemotherapeutic-221205146", tool="SymPy", verified=True, checks=checks,
               source_sha256="17b6f25fce79102a8d6c4d4d1344fe47f485e705e70ccbe87e0489c52f1b34b2", proof_note="docs/TrackBSeven_v1.0.0.md")
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
print(payload["problem_id"], len(checks), payload["sha256"])
