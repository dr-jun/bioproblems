"""Reproducible checks for PMC5601077 · Methods Eq. (1), Figs. 3–4, S33."""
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


from itertools import product
a,b,c,d,n,x = s.symbols("a b c d n x", positive=True)
w = [Q(1,i) for i in (1,10,30,100)]
def score(a,b,c,d,n):
    return (300*a+30*b+10*c+3*d)/(343*n)
zero("normalize", sum(i*j for i,j in zip(w,(a,b,c,d)))/(n*sum(w))-score(a,b,c,d,n))
zero("saturation", score(n,n,n,n,n)-1)
zero("complement", score(n-a,n-b,n-c,n-d,n)+score(a,b,c,d,n)-1)
zero("extend 30 to 100", score(a,b,c,d,n)-(300*a+30*b+10*c)/(340*n)
     -Q(3,343)*(d/n-(300*a+30*b+10*c)/(340*n)))
zero("distinct marginal counts",score(1,0,0,0,n)-score(0,10,0,0,n))
zero("cell replication",score(x*a,x*b,x*c,x*d,x*n)-score(a,b,c,d,n))
for bits in product(range(2),repeat=4):
    f=score(*bits,s.Integer(1))
    check("vertex "+"".join(map(str,bits)),0<=f<=1 and (f==0)==(not any(bits)) and (f==1)==all(bits),f)
check("Fig 4 errors",88.5 < 100*Q(62-2-5,62) < 89.5,Q(55,62))
check("lowest nonzero step",score(0,0,0,1,s.Integer(1213))==Q(3,416059),Q(3,416059))


payload = dict(problem_id='silico-drug-trials-demonstrate-fphys201700668', source_xml_sha256='86c374b67d0017d353015a8e0cebb5405037bfdec9d1365497dcfa20d4fff132',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n")
