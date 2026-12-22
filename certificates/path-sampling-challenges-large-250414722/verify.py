# arXiv:2504.14722 · TIS rate equation (eq:rate), Causes of REPPTIS sampling issues, Fig. S1 · https://arxiv.org/abs/2504.14722
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, expected=0):
    difference = s.factor(value - expected)
    if difference != 0:
        raise AssertionError((name, difference))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

f,w,v,x,y,u,t=s.symbols('f w v x y u t',positive=True)
k=lambda z:f*(z*x+(1-z)*y)
check('memory bias',k(w)-k(v),f*(w-v)*(x-y))
check('omission interval width',k(w).subs(y,1)-k(w).subs(y,0),f*(1-w))
check('correct conditioned weight',(w*u+(1-w)*t)*k(w*u/(w*u+(1-w)*t)),f*(w*u*x+(1-w)*t*y))
check('stale weight error',f*(w*u*x+(1-w)*t*y)-(w*u+(1-w)*t)*k(w),f*w*(1-w)*(u-t)*(x-y))
check('rare route miss, independent draws',(1-R(1,10))**3,R(729,1000))

payload = dict(problem_id='path-sampling-challenges-large-250414722', tool='SymPy', verified=True,
               source_sha256='81dd7946e98d676b728d8d0e3855af1ffea1f03e0173c31f45e20e69aa98599d', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
