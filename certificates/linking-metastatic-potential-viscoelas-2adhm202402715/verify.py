# PMC11874651 · Fig. 2, Eqs. (1)–(9), Statistical Analysis · https://pmc.ncbi.nlm.nih.gov/articles/PMC11874651/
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

E,A,H,J,p,r,t=s.symbols('E A H J p r t',positive=True)
tau=H*(E+A)/(E*A)
decay=s.exp(-t/tau)
strain=p/E*(1-A/(A+E)*decay)+p*t/J+r*t/E+r*t**2/(2*J)+r*H/E**2*(decay-1)
vel=r/E+(p+r*t)/J+(p*A/(E*(E+A))-r*H/E**2)*decay/tau
check('derivative of (2)',s.diff(strain,t),vel)
check('ODE (4)',s.diff(vel,t)+vel/tau,(1/(E*tau)+1/J)*r+(p+r*t)/(J*tau))
check('initial (7)',strain.subs(t,0),p/(E+A))
check('initial (8)',vel.subs(t,0),r/(E+A)+p*A**2/(H*(E+A)**2)+p/J)
printed=p*decay/(tau*2)+(r*t+p)/E
pt={p:1,r:2,E:1,A:1,H:1,J:2,t:0}
check('printed (9), unit springs',printed.subs(pt),R(5,4))
check('actual initial rate',vel.subs(pt),R(7,4))
check('printed (9) residual',(s.diff(printed,t)+printed/tau-(1/(E*tau)+1/J)*r-(p+r*t)/(J*tau)).subs(pt),R(1,4))
check('no exponential mode slope',(p*A/(E*(E+A))-r*H/E**2).subs(r,p/tau))

payload = dict(problem_id='linking-metastatic-potential-viscoelas-2adhm202402715', tool='SymPy', verified=True,
               source_sha256='14726b9908e675a1d9684cb40dc76d7d812506fd6641862113fb8018073967ec', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
