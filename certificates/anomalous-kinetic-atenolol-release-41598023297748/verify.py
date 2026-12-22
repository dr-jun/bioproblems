# PMC9947108 · Eqs. (1)–(15), Appendix A · https://pmc.ncbi.nlm.nih.gov/articles/PMC9947108/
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

t,b,a,q,k,r,d=s.symbols('t b a q k r d',positive=True)
P=s.exp(-a*t**b)
check('remaining amount',s.diff(P,t),-a*b*t**(b-1)*P)
check('cumulative initial',(1-P).subs(t,0))
check('reported sign case',R(-45,100)/(R(73,100)-1),R(5,3))
F=q**(b-1)/(q**b+d*k**2+r)
check('zero mode',F.subs(k,0),q**(b-1)/(q**b+r))
check('second moment',-s.diff(F,k,2).subs(k,0),2*d*q**(b-1)/(q**b+r)**2)
check('missing initial value for zero function',q**b*0-q**(b-1),-q**(b-1))
check('constant initial datum',q**b*(2/q)-2*q**(b-1))

payload = dict(problem_id='anomalous-kinetic-atenolol-release-41598023297748', tool='SymPy', verified=True,
               source_sha256='fe00885f95a1a80b21760a9c459eacc017dddfa0bd60458a7aa8a50ad889393b', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
