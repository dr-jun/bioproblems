# PMC12907708 · Statistical analysis (1)–(2), Figs. 3–7 · https://pmc.ncbi.nlm.nih.gov/articles/PMC12907708/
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

x,K,B,T,u,v,s0=s.symbols('x K B T u v s0',positive=True)
F=lambda x:B+x*(T-B)/(K+x)
G=lambda y:K*(y-B)/(T-y)
check('inverse',G(F(x)),x)
check('other inverse',F(G(u)),u)
check('gap',G(v)-G(u),K*(T-B)*(v-u)/((T-u)*(T-v)))
check('slope',s.diff(G(u),u),K*(T-B)/(T-u)**2)
check('zero',G(B))
check('limit',s.limit(F(x),x,s.oo),T)
for q in [R(3,4),R(5,4)]:check('recovery boundary '+str(q),G(F(q*x))/x,q)
check('condition not transferable',G((B+T)/2),K)

payload = dict(problem_id='factor-viii-vitro-bioequivalence-rpth2025103333', tool='SymPy', verified=True,
               source_sha256='f2258fa4149c29f93a05e98bcb07c45d71f102a1d1cfd2b0486c524eb50df5c3', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
