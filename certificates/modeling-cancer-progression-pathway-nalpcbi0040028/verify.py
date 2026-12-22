# PMC2242820 · Methods, regularized multitask learning, display equations e001–e002 and immediately following hinge definition · https://pmc.ncbi.nlm.nih.gov/articles/PMC2242820/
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

T,b,v,w,L,M,a,h=s.symbols('T b v w L M a h',positive=True)
check('misclassified margin -1: printed',s.Min(1-(-1),0),0)
check('misclassified margin -1: hinge',s.Max(1-(-1),0),2)
check('printed ray, correct label',s.Min(1-(1+b),0),-b)
check('printed ray, opposite label',s.Min(1+(1+b),0))
check('hinge ray, correct label',s.Max(1-(1+b),0))
check('hinge ray, opposite label',s.Max(1+(1+b),0),2+b)
D=L+M*T; best=M*a/D
def penalty(x):
    return D*x*x-2*M*a*x+M*h
check('profile optimum',s.diff(penalty(w),w).subs(w,best))
check('profile curvature',s.diff(penalty(w),w,2),2*D)
check('exact cost difference',penalty(w)-penalty(best),D*(w-best)**2)
check('reduced regularizer',penalty(best),M*h-M**2*a**2/D)
check('two tasks paper penalty',best.subs({L:1,M:2000,T:2}),2000*a/4001)
check('flat bias at balanced zero features',s.Max(1-R(1,3),0)+s.Max(1+R(1,3),0),2)

payload = dict(problem_id='modeling-cancer-progression-pathway-nalpcbi0040028', tool='SymPy', verified=True,
               source_sha256='eabc8ccc1a5c2ad851ba4161773d53477ad70a66165b4fb0f5015189463607d0', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
