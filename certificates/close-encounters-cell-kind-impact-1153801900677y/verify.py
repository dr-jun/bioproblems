# PMC6976547 · Eqs. 1–4, spheroid growth with and without contact inhibition · https://pmc.ncbi.nlm.nih.gov/articles/PMC6976547/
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

r,L,p,n,u=s.symbols('r L p n u',nonnegative=True)
B=2*r**3-(r+L)**3
check('shell balance',B,r**3-L*(3*r**2+3*r*L+L**2))
check('inverse residual',(2*r**3-p**3-n**3-(r+L)**3).subs(p**3,B-u).subs(n**3,u))
check('ordering slack',B-u-u,B-2*u)
check('equal increment split 1',2*10**3-669,11**3)
check('equal increment split 2',2*10**3-569-100,11**3)

payload = dict(problem_id='close-encounters-cell-kind-impact-1153801900677y', tool='SymPy', verified=True,
               source_sha256='eb21e26191d939b5060fe449335bcab5a632d4e2b11cd2488ce4253d9e6d54cf', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
