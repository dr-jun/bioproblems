# PMC11489031 · Activity quantification and Dosimetry algorithms, Eqs. (1)–(8) · https://pmc.ncbi.nlm.nih.gov/articles/PMC11489031/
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

A,b,c,p,l,t,k,u=s.symbols('A b c p l t k u',positive=True)
check('decay integral',s.integrate(A*s.exp(-l*t),(t,0,s.oo)),A/l)
check('scale cancels',p/(c*(A+b))*c*A,p*A/(A+b))
check('true voxel recovery',(A+b)/(c*(A+b))*c*A,A)
check('preserve total',p*A/(A+b)+p*b/(A+b),p)
check('two voxel blur',((1-u)*A+u*b)+(u*A+(1-u)*b),A+b)
check('local defect',((1-u)*A+u*b)-A,u*(b-A))
check('relative dose contrast',((c*b-c*A)/(c*A)),(b-A)/A)
check('opposing means',R(3,4)/2+R(1,4)/2,R(1,2))

payload = dict(problem_id='comparison-methods-vivo-activity-i101002mp17174', tool='SymPy', verified=True,
               source_sha256='2bf332fa805301ed7e30177a24683ef9f4c59ba6e54f34b24e9bbdeaead74bdb', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
