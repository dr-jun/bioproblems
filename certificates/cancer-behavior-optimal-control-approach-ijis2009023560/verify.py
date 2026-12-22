# PMC3256631 · §§3.1–3.2, Eqs. (9)–(30), Figs. 9–11, Conclusions · https://pmc.ncbi.nlm.nih.gov/articles/PMC3256631/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

a,x,h,y,b,q,k,c,g,T,r,m=s.symbols('a x h y b q k c g T r m',positive=True)
B=lambda a:a*(9-a)/(2*(1+a))
C=lambda a:(10-a)/9
A=lambda b,c:b*(9-b-4*c)/(2*(1+b))
F=lambda a:A(B(a),C(a))
check('healthy A',A(R(7,3),0),R(7,3))
check('healthy B',B(R(7,3)),R(7,3))
check('seed step',A(R(7,3),R(1,7)),R(32,15))
check('two-step contraction',F(1+x)-1,x*(20+77*x+112*x*x-17*x**3)/(36*(x+2)*(12+9*x-x*x)))
check('half gap',1+x/2-F(1+x),x*(412+463*x+14*x*x-x**3)/(36*(x+2)*(12+9*x-x*x)))
check('survival A',A(s.Integer(2),1),1)
check('survival B',B(s.Integer(1)),2)
check('survival C',C(s.Integer(1)),1)
check('printed inequality',R(10,5)-R(7,4),R(1,4))
check('corrected inequality',R(7,4)-R(10,9),R(23,36))
check('maximum gap',(m*(m/(2*q))-q*(m/(2*q))**2)-(m*y-q*y**2),q*(y-m/(2*q))**2)
check('angiogenic limit',s.limit(k*T/(2*(k*(c-r*T)+g)),r,c/T,dir='-'),k*T/(2*g))
check('B mismatch',s.diff((T-a*h-c*x-m)*y-q*y**2,y)-((T-a*c-c*x-m)-2*q*y),a*(c-h))
check('host loss sensitivity',s.diff(A(b,x),x),-2*b/(1+b))

payload = dict(problem_id='cancer-behavior-optimal-control-approach-ijis2009023560', tool='SymPy', verified=True,
               source_sha256='edeafc89255d6afbb7472d90aeb78f5227900f127d9080c8df54daa29767d468', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
