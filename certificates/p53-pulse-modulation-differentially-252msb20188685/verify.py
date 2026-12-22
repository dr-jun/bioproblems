# PMC6761572 · Fig. 3 and delayed Hill transcription model in Methods · https://pmc.ncbi.nlm.nih.gov/articles/PMC6761572/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

x,u,v,g,k,y=s.symbols('x u v g k y', positive=True)
a=407**7*s.sqrt(407)
b=490**7
check('Hill sign numerator',135*x**15*(b+x**14)-40*x**14*(a+x**15),x**14*(95*x**15+135*b*x-40*a))
for p,t in [(2,-1),(3,1)]:
 check('sign at '+str(p),s.sign(p*(95*p**7+135*b)**2-1600*407**15),t)
peak=k*(1-u)/(g*(1-u*v))
F=lambda z:u*v*z+k*(1-u)/g
check('peak fixed point',F(peak),peak)
check('contraction',F(y)-peak,u*v*(y-peak))
check('zero duty',peak.subs(u,1))
check('full duty',peak.subs(v,1),k/g)
w=s.Symbol('w')
check('cycle area',k*w/g+(v*peak-k/g)*(1-u)/g+peak*(1-v)/g,k*w/g)

payload = dict(problem_id='p53-pulse-modulation-differentially-252msb20188685', tool='SymPy', verified=True,
               source_sha256='5df034589713c5174208527c66f12b42fba5ea001c20f0abac5c9bcf9db52c4f', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
