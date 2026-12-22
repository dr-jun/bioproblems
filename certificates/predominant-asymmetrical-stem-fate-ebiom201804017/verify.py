"""Reproducible checks for PMC6013780 · Fig. 2, Supplementary Theory Note 1, Figs. S2–S3."""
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


p,q,h,t,R,L,eta=s.symbols("p q h t R L eta",positive=True)
for N in range(2,10):
    A=s.diag(*([p+q]*(N-1)))
    for j in range(N-2):
        A[j,j+1]=-q
        A[j+1,j]=-p
    b=s.eye(N-1)[:,0]
    v=s.Matrix([Q(N-j,N)/L for j in range(1,N)])
    check(f"neutral occupation {N}",(A.subs({p:L,q:L})*v).applyfunc(s.cancel)==b)
    zero(f"mean absorption {N}",sum(v)-Q(N-1,2)/L)
    w=s.Matrix([(q**(N-j)-p**(N-j))*p**(j-1)/(q**N-p**N) for j in range(1,N)])
    check(f"biased Green function {N}",(A*w-b).applyfunc(s.expand).applyfunc(s.cancel)==s.zeros(N-1,1))
    zero(f"mass {N}",q*w[0]+p*w[-1]-1)
    zero(f"fixation {N}",p*w[-1]-(1-q/p)/(1-(q/p)**N))
# N=2, a clone exits with total rate 2L
v=R*(s.exp(eta*t)-s.exp(-2*L*t))/(eta+2*L)
zero("finite age convolution",s.diff(v,t)+2*L*v-R*s.exp(eta*t))
zero("zero age",v.subs(t,0))
zero("missing transient",R*s.exp(eta*t)/(eta+2*L)-v-R*s.exp(-2*L*t)/(eta+2*L))
check("partial distribution N=5",[Q(5-i,10) for i in range(1,5)]==[Q(2,5),Q(3,10),Q(1,5),Q(1,10)])


payload = dict(problem_id='predominant-asymmetrical-stem-fate-ebiom201804017', source_xml_sha256='07fde4ec624c90774f50eda692986c2f02f262fc6c1043fa415c357789a1d05a',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n")
