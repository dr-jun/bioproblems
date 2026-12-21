# PMC6327111 · Fig. 5B–E, Methods S1 Eqs. 1–9 and 16–17 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6327111/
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

k,l,h,p,t,S,w,z,u,b,g,r=s.symbols('k l h p t S w z u b g r',positive=True)
M=s.Matrix([[0,w*l/h],[-h,-k-w]])
check('damping equation',M.charpoly(z).as_expr().subs(s.Symbol('z'),z),z**2+(k+w)*z+w*l)
check('underdamped witness',((k+w)**2-4*l*w).subs({w:1,k:1,l:2}),-4)
check('printed damping',((2*k+2*w)**2-4*l*w).subs({w:1,k:1,l:2}),8)
ds=(2*p-1)*l*t
dc=k*(u-b)+h*S-2*h*p*t
check('entropy derivative',h/l*(1-S/t)*ds+(1-1/(2*p))*dc,(1-1/(2*p))*(k*(u-b)+h*S*(1-2*p)))
A=s.Matrix([[-r,0,2*b],[l/2,-g-r,-b],[-h,-h,-k-w]])
f=s.det(z*s.eye(3)-A)
check('TA spatial mode',f,(z+r)*(z+g+r)*(z+k+w)+h*b*(z+2*g+r+l))

payload = dict(problem_id='competition-mitogens-regulates-spermat-jstem201811013', tool='SymPy', verified=True,
               source_sha256='b4886d82f27e9e4ec3b6018765416dd18d6f9facec90e1ba4a83e86cd385b446', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
