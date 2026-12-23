# PMC4208831 · Modifications and improvements (1)–(3), (5), Figs. 3–6 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4208831/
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

lo,hi,a,V,c,p,q,b,e,m,k,t=s.symbols("L H a V C P Q B E M K T",positive=True)
w=s.exp(a*(V-c))
S=w/(1+w)
A=hi*(1-S)+lo*S
check("switch midpoint",A.subs(V,c),(lo+hi)/2)
check("volume derivative",s.diff(A,V),a*w*(lo-hi)/(1+w)**2)
check("lower asymptote",s.limit(A,V,s.oo),lo)
J=A*b-q*e
check("flux threshold",J.subs(e,A*b/q))
check("joint flux",s.factor(J.subs(q,A)),A*(b-e))
check("return-only contribution",J.subs(b,0),-q*e)
f=m*t/(t+k)
check("half",f.subs(t,k),m/2)
check("rate sensitivity",s.diff(f,t),m*k/(t+k)**2)
check("concavity",s.diff(f,t,2),-2*m*k/(t+k)**3)
check("saturation",s.limit(f,t,s.oo),m)

payload = dict(problem_id='antigen-shedding-targeted-delivery-nalpone0110716', tool='SymPy', verified=True,
               source_sha256='1f51c5ad2ebeea257f4ada128f302387a37c0b56f87a4f2bf647795a7f9bfbec', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
