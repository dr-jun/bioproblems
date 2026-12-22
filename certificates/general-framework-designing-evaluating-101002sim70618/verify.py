# PMC13527659 · Non-inferiority hypothesis and identifiability, (1)–(12) and Appendix A.1 · https://pmc.ncbi.nlm.nih.gov/articles/PMC13527659/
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

X,H,f,d,l,h,r,A,B,u,a,z,Y = s.symbols('X H f d l h r A B u a z Y')
c=1-f
g=lambda t:X+c*(1+t)*H-d
check('interval interpolation',g(l+r*(h-l)),(1-r)*g(l)+r*g(h))
check('boundary discrepancy',g(h).subs(X,d-c*(1+l)*H),c*(h-l)*H)
check('preserve everything',g(h).subs(f,1),X-d)
check('additive cancellation',s.cancel((1+a/Y)*Y),Y+a)
check('fixed sensitivity',s.diff(Y+a,Y),1)
check('different from fixed multiplier',(1-R(1,2))**2*4,1)
check('historical-only spread',s.expand(A+u**2*c**2*(1+h)**2*B-(A+c**2*(1+h)**2*B)),(u-1)*(u+1)*c**2*(1+h)**2*B)
for i,w in [(-1,R(1,2)),(0,-R(1,2))]:
 check('same observations '+str(i),g(i).subs({d:0,f:R(1,2),H:-2,X:R(1,2)}),w)

payload = dict(problem_id='general-framework-designing-evaluating-101002sim70618', tool='SymPy', verified=True,
               source_sha256='3fbdcc6f4e43ecfc0fec8966b241264f793dcd9e326d9832bceef7d63376ca4e', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
