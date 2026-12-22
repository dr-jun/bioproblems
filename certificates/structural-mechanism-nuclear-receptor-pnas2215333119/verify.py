# PMC9897460 · Fluorescence anisotropy, binding fits and mutant free energy equations · https://pmc.ncbi.nlm.nih.gov/articles/PMC9897460/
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

K,L,T,c=s.symbols('K L T c',positive=True)
b=K+L+T
D=b**2-4*L*T
root=(b-s.sqrt(D))/2
check('strict discriminant',D,(L-T)**2+K*(K+2*L+2*T))
check('root',root**2-b*root+L*T)
check('rationalized',s.expand((b-s.sqrt(D))*(b+s.sqrt(D))),4*L*T)
check('inverse', (c**2-b*c+T*L).subs(K,(L-c)*(T-c)/c),0)
check('quadratic low',root.subs({L:2,T:3,K:2}),1)
check('other root',((b+s.sqrt(D))/2).subs({L:2,T:3,K:2}),6)
check('saturation',s.limit(root,T,s.oo),L)
check('infinite dissociation constant',s.limit(root,K,s.oo),0)

payload = dict(problem_id='structural-mechanism-nuclear-receptor-pnas2215333119', tool='SymPy', verified=True,
               source_sha256='70c889365c8a01804730c61245d6eb2941702933bd2331a7f3b81729c653b4db', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
