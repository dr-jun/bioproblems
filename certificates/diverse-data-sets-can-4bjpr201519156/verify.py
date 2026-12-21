# PMC4905731 · Eqs. 6–14, 19–21, Fig. 2 and Tables 2, 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4905731/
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

a,b,c,d,S,P,E,C,G,x,y,V,K=s.symbols('a b c d S P E C G x y V K',positive=True)
s1=-a*S*E+b*C
s2=a*S*E-(b+c)*C
s3=c*C-d*P*E-G*P
check('unaccounted sink',s1+s2+s3+G*P,-d*P*E)
check('corrected balance',s1+s2+d*P*E+s3,-G*P)
check('detailed balance',s.factor((a*S*E).subs(S,b*d*P/(a*c))-b*(d*P*E/c)))
check('printed equilibrium mismatch',(b**2*d/(a*c**2)-b*d/(a*c)).subs({a:1,b:2,c:1,d:1}),2)
F=s.Matrix([V*i/(K+i) for i in [x,y]]).jacobian([V,K])
check('joint rank',F.det(),V*x*y*(y-x)/((K+x)**2*(K+y)**2))
check('information determinant',(F.T*F).det(),F.det()**2)

payload = dict(problem_id='diverse-data-sets-can-4bjpr201519156', tool='SymPy', verified=True,
               source_sha256='2d6c2426ede1a9b1a3d1c1d89bbc756f91e19840b53451f9a3c61c1cd50c39f3', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
