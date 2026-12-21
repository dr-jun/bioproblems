# PMC7896326 · Eq. 1, Figs. 3–5, Contact acceleration maps and Underdamped Langevin Inference · https://pmc.ncbi.nlm.nih.gov/articles/PMC7896326/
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

x,v,w,f,g=s.symbols('x v w f g',real=True)
M=s.Matrix([[x,v],[x,w]])
A,B=M*s.Matrix([f,g])
check('position and velocity rank',M.det(),x*(w-v))
check('cohesion recovery',w*A-v*B,f*M.det())
check('friction recovery',x*B-x*A,g*M.det())
check('printed basis singular',s.Matrix([[x,x],[x,x]]).det())
check('printed residual at v=0,1',((A-B).subs({x:1,v:0,w:1,g:1})),-1)
check('Gram determinant',(M.T*M).det(),x**2*(w-v)**2)

payload = dict(problem_id='learning-dynamics-interactions-confine-pnas2016602118', tool='SymPy', verified=True,
               source_sha256='c602a65e56b115df7fb1ac32c3ec0e62684bb2c9df32db03ab6de2e72a47b0c2', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
