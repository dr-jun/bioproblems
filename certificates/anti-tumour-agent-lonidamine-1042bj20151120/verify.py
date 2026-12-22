# PMC4814305 · Data fitting, Eqs 1–3 and Fig 1A–B · https://pmc-oa-opendata.s3.amazonaws.com/PMC4814305.1/PMC4814305.1.xml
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

x,P,K,D,H,M,I,J=s.symbols('x P K D H M I J',positive=True)
A=(x+K)/(x+K*(1+I/J))
t=M*(P/(P+K)-x/(x+K))*A
q=K*(1+I/J)
b=M*K/(P+K)
check('MPC reduction',t,b*(P-x)/(x+q))
check('PDH balance',(H*x/(x+D)-t)*(x+D)*(x+q),(H+b)*x*x+(H*q+b*(D-P))*x-b*P*D)
check('downhill derivative',s.diff(t,x),-b*(P+q)/(x+q)**2)
check('inhibition derivative',s.diff(t,I),-b*(P-x)*K/J/(x+q)**2)
check('oxidation derivative',s.diff(H*x/(x+D),x),H*D/(x+D)**2)
check('MPC at half',100/(1+I/J).subs(I,J),50)
check('control',100/(1+I/J).subs(I,0),100)

payload = dict(problem_id='anti-tumour-agent-lonidamine-1042bj20151120', tool='SymPy', verified=True,
               source_sha256='8798e9cee556d4434c0b2c3d8836df51200ff0f392b463aa1aa499c54cc2990c', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
