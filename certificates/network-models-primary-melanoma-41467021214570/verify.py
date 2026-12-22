# PMC7900178 · Methods, MEGENA multiscale clustering, Eq. (1) · https://pmc.ncbi.nlm.nih.gov/articles/PMC7900178/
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

a,b,u,v,t=s.symbols('a b u v t',real=True)
check('threshold',(a-t*u)-(b-t*v),(v-u)*(t-(b-a)/(v-u)))
# Three-node path embedded in the four-node path
def path(n):
    return s.Rational(sum(j-i for j in range(n) for i in range(j)),s.binomial(n,2))
check('child mean',path(3),R(4,3))
check('parent mean',path(4),R(5,3))
check('zero resolution ratio',path(3)/path(4),R(4,5))
check('unit resolution comparison 4^4 > 3^5',4**4-3**5,13)
check('tree edges slack',s.Symbol('n')*3-6-(s.Symbol('n')-1),2*s.Symbol('n')-5)

payload = dict(problem_id='network-models-primary-melanoma-41467021214570', tool='SymPy', verified=True,
               source_sha256='9dfd92e7c505865ddc7f700d6b46d5a1a4035a2f7bede2532bd986063a7d86f4', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
