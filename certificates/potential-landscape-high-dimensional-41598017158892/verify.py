# PMC5693902 · Eqs. (3)–(7), (9)–(18), Figs. 2–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC5693902/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

x,e,r,d,q,u,v=s.symbols('x e r d q u v',positive=True)
D=s.diag(d,1+d**2)
Q=s.Matrix([[0,q],[-q,0]])
G=s.Matrix([u,v])
check('dissipation',G.dot(-(D+Q)*G),-d*u**2-(1+d**2)*v**2)
p=(x**2-1)**2
h=((x/2)**2-1)**2
check('join at origin',(p-h).subs(x,0))
check('join derivative',(p-h).diff(x).subs(x,0))
check('scaled integrand',h.subs(x,2*x),p.subs(x,-x))
check('integral multiplier',s.diff(2*x,x),2)
rho=s.exp(-p/e)
check('stationary flux',rho*p.diff(x)+e*rho.diff(x))
V=s.Matrix([x,r])
norm=lambda z:(z.T*D.inv()*z)[0]
check('action gap',norm(V+(D+Q)*G)-norm(V-(D-Q)*G),4*V.dot(G))

payload = dict(problem_id='potential-landscape-high-dimensional-41598017158892', tool='SymPy', verified=True,
               source_sha256='823cdfb5696265ad65427c2ba8db871eb7684e2540b78b5d1c9a48f9cebf2da8', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
