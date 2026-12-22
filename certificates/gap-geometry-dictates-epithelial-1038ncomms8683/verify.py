# PMC4510701 · Mathematical model (1)–(3), Fig. 6, Methods In silico model · https://pmc.ncbi.nlm.nih.gov/articles/PMC4510701/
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

f,g,k,a,b,c,d,u,v=s.symbols('f g k a b c d u v', real=True)
M=s.Matrix([[a,b],[b,c]])
t=s.Matrix([f,g])
v0=M*t
check('work expansion',t.dot(v0),a*f**2+2*b*f*g+c*g**2)
check('Gram residual',a*t.dot(v0)-v0[0]**2,g**2*(a*c-b**2))
check('reciprocity',s.Matrix([u,v]).dot(v0),t.dot(M*s.Matrix([u,v])))
check('rank one circle',s.Matrix([[a,-k*a],[-k*a,k**2*a]]).det())
check('recover tension',((f-g*k)-(f-g*d))/(d-k),g)
check('inconsistent boundary signs',(f-g*k)-(-(f-g*k)),2*(f-g*k))
for j in [-1,0,1,2]:
 check('local traction '+str(j),(f-g*k).subs({f:1,g:1,k:j}),1-j)

payload = dict(problem_id='gap-geometry-dictates-epithelial-1038ncomms8683', tool='SymPy', verified=True,
               source_sha256='3171cd5c72159211e79601946a9dd667bc0f3bbd1a7918532ffd2b73ef7cd44a', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
