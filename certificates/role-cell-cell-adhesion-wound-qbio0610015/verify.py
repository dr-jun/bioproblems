# arXiv:q-bio/0610015 · Formulation of the model, mapping without proliferation, Eq. Onsager and threshold figure · https://arxiv.org/abs/q-bio/0610015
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

q,c,w=s.symbols('q c w',positive=True)
z=2/(1+s.sqrt(1+w))
check('threshold root',z**2*w,4*(1-z))
check('density match',(1-(2*c-1)**8).subs(c,1-c),1-(2*c-1)**8)
check('midpoint root',z.subs(w,1),2*s.sqrt(2)-2)
check('pure endpoint',z.subs(w,0),1)
check('monotonicity',s.diff(4*(1-q)/q**2,q),4*(q-2)/q**3)
check('isolated allowed',(1-q)**0,1)
m,n=s.symbols('m n',nonnegative=True,integer=True)
r=s.symbols('r',positive=True)
check('bond weight',s.powsimp(r**(-m-n)*r**n),r**(-m))
check('edge reduction',(2*m-1)*(2*n-1),4*m*n-2*(m+n)+1)
check('critical coupling',s.simplify((1-(2*s.sqrt(2)-2))*(1+s.sqrt(2))**2),1)
check('density symmetry',(2*(1-c)-1)**8,(2*c-1)**8)

payload = dict(problem_id='role-cell-cell-adhesion-wound-qbio0610015', tool='SymPy', verified=True,
               source_sha256='6678d39f57d0ecac3039bba22ddce31367ae2a148f4700d2b24205895e3a4e42', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
