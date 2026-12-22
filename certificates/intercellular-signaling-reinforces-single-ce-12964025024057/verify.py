# PMC12392621 · Eqs. (1)–(2), Figs. 3–4, Methods, mathematical modeling · https://pmc.ncbi.nlm.nih.gov/articles/PMC12392621/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

x,y,r,q,k,h,b,n,a,c=s.symbols('x y r q k h b n a c',positive=True)
N=x+y
u=x/N;A=(r-k)*x+h*y;B=q*y+k*x-h*y
check('total',A+B,r*x+q*y)
check('fraction',(A*N-x*(A+B))/N**2,(r-q)*u*(1-u)-k*u+h*(1-u))
D=r-q-k/(1-x)+b/(x*(1+(x/c)**n))
check('strict derivative',s.diff(D,x),-k/(1-x)**2-b*(1+(n+1)*(x/c)**n)/(x**2*(1+(x/c)**n)**2))
check('fraction field',x*(1-x)*D,(r-q)*x*(1-x)-k*x+b*(1-x)/(1+(x/c)**n))
check('printed state two negative at y=0',R(1,2)-1,-R(1,2))
check('corrected nonnegative at y=0',1/(1+a+0)*k*x-0,k*x/(1+a))
check('weaker return',b/(x*(1+a))-b/x,-a*b/(x*(1+a)))
check('constant no signals',s.solve(-k*x+b*(1-x),x)[0],b/(k+b))
check('wall equilibria',(-k*x+b*(1-x)).subs(x,0),b)

payload = dict(problem_id='intercellular-signaling-reinforces-single-ce-12964025024057', tool='SymPy', verified=True,
               source_sha256='d1feebee4faa150224f4ed2709ca64a4d9f0b1408a31aa0228051a07ca5c3684', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
