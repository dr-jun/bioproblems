# PMC7437879 · Methods, rat and porcine kidney clearance ratios, Discussion · https://pmc.ncbi.nlm.nih.gov/articles/PMC7437879/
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

U,C,T,H,q,m,K,V,G,k,a,x,y=s.symbols('U C T H q m K V G k a x y',positive=True)
check('Table 1 common factors',(q*U/C/m)/(q*T/H/m),U*H/(T*C))
cl=G+V/(K+C)
check('declining clearance',s.diff(cl,C),-V/(K+C)**2)
check('increasing excretion',s.diff(C*cl,C),G+V*K/(K+C)**2)
check('alternative suppression',G+(V/K)/(1+C/K),cl)
check('reciprocal slope',1/(cl.subs(C,y)-G)-1/(cl.subs(C,x)-G),(y-x)/V)
check('history gap',V/(K+C)/(1+a*x)-V/(K+C)/(1+a*y),V*a*(y-x)/((K+C)*(1+a*x)*(1+a*y)))
check('sampling denominator',s.integrate(G*(x+(y-x)*C),(C,0,1))/y,G*(x+y)/(2*y))

payload = dict(problem_id='increasing-metformin-concentrations-it-jdrc2019000816', tool='SymPy', verified=True,
               source_sha256='863b9eadfb4a049d0692f6242bb6f37090cf892d855779baab478ae9755ed2ee', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
