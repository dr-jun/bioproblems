# PMC2835777 · Eqs. (1)–(4), Figs. 1–4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC2835777/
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

x,y,m,n,a,b,q,u,h,t,f,z=s.symbols('x y m n a b q u h t f z')
v=s.Matrix([x,y])
g=m*u-a-h
d=n*u-b-h
A=s.Matrix([[g-q,0],[q,d]])
one=s.Matrix([[1,1]])
check('viable balance',(one*A*v)[0],g*x+d*y)
check('second derivative response',s.diff((one*A*A*v)[0],q),x*(d-g))
check('local recovery determinant',one.col_join(one*A).det(),d-g)
check('fraction rate numerator',(A*v)[1]*(x+y)-y*(one*A*v)[0],x*(q*(x+y)+(d-g)*y))
check('common shift leaves fractions',s.expand((d+z)-(g+z)),d-g)
check('mitosis/apoptosis alias at fixed nutrient',(m+z)*u-(a+z*u)-h,g)
e=s.exp((g-q)*t)
w=s.exp(d*t)
for label,y1,rate in [('distinct',y*w+q*x*(e-w)/(g-q-d),d),('resonant',(y+q*x*t)*e,g-q)]:
    check(label+' ODE',s.diff(y1,t)-rate*y1-q*x*e)
    check(label+' initial',y1.subs(t,0),y)
check('transfer multiplier',s.diff((one*A*A*v)[0].subs(q,f*z),z),x*f*(d-g))

payload = dict(problem_id='multiparameter-computational-modeling-85472can083834', tool='SymPy', verified=True,
               source_sha256='bfb8c2a34257b0f9961f356e2ee7f45d6011dc33a82ca11c9dbe7bd35c5b52f0', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
