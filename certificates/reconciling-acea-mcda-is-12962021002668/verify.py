# PMC7923485 · Methods, MAUT VTO, NR and R (1–2), ACEA VTO and PVTO, Results MCDA and ACEA properties 1–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC7923485/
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

c,h,p,b=s.symbols('c h p b',positive=True)
x=lambda t:2*t-t*t
U=lambda t,v:(3*x(t)+3*x(v)-x(t)*x(v))/5
u=U(c,h)
uc,uh=s.diff(u,c),s.diff(u,h)
check('normalization zero',U(s.Integer(0),s.Integer(0)))
check('normalization one',U(s.Integer(1),s.Integer(1)),1)
check('strict substitutes',s.diff(uc,h),-4*(1-c)*(1-h)/5)
F=lambda z:2/z+z
D=lambda z,P:2/z+P*z
check('MCDA',uh/uc,F(1-c)/F(1-h))
ratio=uh/(p*uc+(1-p)*uc.subs(h,1))
check('ACEA payer',ratio,F(1-c)/D(1-h,p))
check('income sign',s.diff(F(1-c),c),2/(1-c)**2-1)
check('severity sign',s.diff(D(1-h,p),h),2/(1-h)**2-p)
check('indifference derivative',uc*(-uh/uc)+uh)
check('Hessian determinant',s.det(s.hessian(u,(c,h))),4*((2+(1-c)**2)*(2+(1-h)**2)-4*(1-h)**2*(1-c)**2)/25)

payload = dict(problem_id='reconciling-acea-mcda-is-12962021002668', tool='SymPy', verified=True,
               source_sha256='ac936a62924b68cc1efe35bb1fd7ad8cb5265f661263d0973e42f68f93587f67', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
