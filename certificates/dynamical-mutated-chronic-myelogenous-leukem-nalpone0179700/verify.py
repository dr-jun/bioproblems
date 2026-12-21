# PMC5497988 · §3.2.2, Table 2, Figs. 3a–c, Eqs. 4–6, 11–13 · https://pmc.ncbi.nlm.nih.gov/articles/PMC5497988/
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

t,L,x,y,a,b,c,u = s.symbols('t L x y a b c u',positive=True)
w=100/t
v=t/200
M=s.Matrix([[1,w],[v,1]])
check('determinant at every threshold',M.det(),R(1,2))
pt=M.inv()*s.Matrix([L,L])
check('native clone two',pt[0]*t,2*(t-100)*L)
check('native clone three',pt[1]*100,(200-t)*L)
for T in (10,100,150,200,500):
    check('signs of formal intersection '+str(T),s.sign(pt[0].subs(t,T)),s.sign(T-100))
    check('second component '+str(T),s.sign(pt[1].subs(t,T)),s.sign(200-T))
J=-s.diag(a,b)*M
check('mixed trace',J.trace(),-a-b)
check('mixed determinant',J.det(),a*b/2)
check('strong competition determinant',s.det(s.Matrix([[1,2],[5,1]])),-9)
V=x**2/2+x*y+y**2-L*t*x-200*L*y
check('first gradient',s.diff(V,x),x+y-L*t)
check('second gradient',s.diff(V,y),2*(x/2+y-100*L))
check('missing chain factor audit',s.diff(c*x,x)*x*u-(c*x)*c*u,c*(1-c)*x*u)

payload = dict(problem_id='dynamical-mutated-chronic-myelogenous-leukem-nalpone0179700', tool='SymPy', verified=True,
               source_sha256='6fa38322d9928077aebbc39a713c67f8913ac898cbe8b55a256344cb1a61d125', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
