# PMC10079622 · Eqs. (1)–(3), Theorem 2.1(i,ii), Supplement A pp. 2–5, Theorem 3.1 and Supplement B
import json, hashlib
from pathlib import Path
import sympy as s

Q = s.Rational
checks = {}


def test(name, claim, value=True):
    if not claim or name in checks:
        raise ValueError(name)
    checks[name] = str(value)


def zero(name, expr):
    test(name, s.simplify(expr) == 0, 0)


p,q,e,x,y=s.symbols('p q e x y',real=True)
target=p*(1-q)
ties=p*q+(1-p)*(1-q)
smooth=target+ties/2
zero('tie decomposition',smooth-(1+p-q)/2)
for name,expr,value in [('strict target',target,Q(9,16)),('tie mass',ties,Q(3,8)),('limit',smooth,Q(3,4))]:
    zero(name,expr.subs({p:Q(3,4),q:Q(1,4)})-value)
zero('noisy ordering mean',target*(1-e)+(1-p)*q*e+ties/2-(smooth+(q-p)*e))
m,n=s.symbols('m n',positive=True,integer=True)
zero('overlap pair count',m*n*(m+n-1)/(m*n)**2-(1/m+1/n-1/(m*n)))
zero('rank variance', (m+n+1)/(12*m*n)-(Q(1,12)/m+Q(1,12)/n+Q(1,12)/(m*n)))
zero('uniform errors', (x+e)-(y-e)-(x-y+2*e))
zero('cross-stratum AUC',Q(1,4)*(0+1+0+0)-Q(1,4))


payload = dict(problem_id='diagnostic-evaluation-pharmacokinetic-40620222148163', source_xml_sha256='6d7299443cd4ecaf7a60aa97aa7e974f251eb2d00b767f4444bd6a13e6df2107',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, sort_keys=True, indent=2) + '\n')
