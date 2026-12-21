# arXiv:1705.08396 · Stability Analysis, Thm. stab.prop.disc, char.eq.disc, char.eq.distr, Appendix coef.disc1–2 · https://arxiv.org/abs/1705.08396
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

z,a,b,p,c,e,r,u,w,t,d=s.symbols('z a b p c e r u w t d',positive=True)
poly=(z+p)*(z+c*r)*(z+e*r)
check('correct linear coefficient',s.expand(poly).coeff(z),p*(c+e)*r+c*e*r**2)
check('coefficient discrepancy',(c*e*(r-r**2)).subs({c:1,e:1,r:R(1,2)}),R(1,4))
H=t*(t-b)**2+a**2*t**2
check('imaginary-axis test',s.expand_complex((s.I*w)**3+a*(s.I*w)**2+b*s.I*w).as_real_imag()[0]**2+(b*w-w**3)**2,H.subs(t,w**2))
check('frequency monotonicity',s.diff(H,t),3*t**2+2*(a**2-2*b)*t+b**2)
check('gamma operator at zero',((d/(d+z))**3).subs(z,0),1)

payload = dict(problem_id='transit-lifespan-neutrophil-production-implica-170508396', tool='SymPy', verified=True,
               source_sha256='de2074832e9d7fd4dea4793126e4da34b40dddc3084be22322189e15840aa1ba', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
