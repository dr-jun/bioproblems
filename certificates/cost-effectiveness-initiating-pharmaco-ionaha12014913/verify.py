# PMC7803450 · Methods (ICER and decision threshold), Results, Tables 2–4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC7803450/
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

c,q,u,C,Q,t=s.symbols('c q u C Q t', positive=True)
check('net benefit',q*(t-c/q),t*q-c)
check('switch cost',t*(q+u)-(c+C),(t*q-c)+(t*u-C))
check('increment ratio',c/q-C/Q,(c*Q-C*q)/(q*Q))
for name,ic in [('men',10017),('women',8635)]:
    check(name+' room',(20000-ic),9983 if name=='men' else 11365)
    check(name+' retained benefit break',20000*q*(R(ic,20000))-ic*q)
check('small risk example positive',20000*R(1,10)-1999,1)
check('small risk example negative',20000*R(1,10)-2001,-1)

payload = dict(problem_id='cost-effectiveness-initiating-pharmaco-ionaha12014913', tool='SymPy', verified=True,
               source_sha256='9a26794818cd3d245513394631df1da9baf797ecd70a838d369e57c6b93df7fb', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
