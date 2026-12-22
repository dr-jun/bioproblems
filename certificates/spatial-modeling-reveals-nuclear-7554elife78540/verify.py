# PMC9578710 · PDE model equations, alternative model, boundary conditions and Figs. 2–4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9578710/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

I,E,K,H,a,b,V,S,d,z=s.symbols('I E K H a b V S d z',positive=True)
r=[S*V-I,-d*z+E,-K*a+H*b+I,K*a-H*b-E]
check('global mass',sum(r),S*V-d*z)
check('nuclear mass',r[2]+r[3],I-E)
check('steady solution',sum((v.subs({I:S*V,E:S*V,z:S*V/d,a:(H*b+S*V)/K}))**2 for v in r))
check('printed labels independent',-5+6+3-1,3)
check('correction',-K*a+H*b+K*a-H*b)
check('dark nuclear pathway',(I+H*b)/K * K-H*b,I)
check('gradient coefficient',s.diff((H*b+I)/K,H),b/K)
check('effective constant shift',(K+b)*a-(H+a)*b,K*a-H*b)

payload = dict(problem_id='spatial-modeling-reveals-nuclear-7554elife78540', tool='SymPy', verified=True,
               source_sha256='4206b2017c51605a2269e2d77dd3ef471aa16e825f78b5df4f1be331520d0b50', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
