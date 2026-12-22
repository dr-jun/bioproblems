# PMC13824067 · Fig 4B–G, Fig 5, Wright–Fisher variance and statistical analysis · https://pmc-oa-opendata.s3.amazonaws.com/PMC13824067.1/PMC13824067.1.xml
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

p=s.Symbol("p")
for n in [1,2,6,8,13]:
    w=[s.binomial(n,i)*p**i*(1-p)**(n-i) for i in range(n+1)]
    check(f"mass {n}",sum(w),1)
    check(f"mean {n}",sum(R(i,n)*x for i,x in enumerate(w)),p)
    check(f"variance {n}",sum((R(i,n)-p)**2*x for i,x in enumerate(w)),p*(1-p)/n)
    M=s.Matrix([ [x.subs(p,R(i,n)) for x in w] for i in range(n+1)])
    H=s.Matrix([R(i*(n-i),n*n) for i in range(n+1)])
    check(f"seven rounds {n}",(M**7*H-R(n-1,n)**7*H).norm())

payload = dict(problem_id='somatic-variant-tracking-reveals-oligoclonal-13619026003096', tool='SymPy', verified=True,
               source_sha256='27ab149cd34334f3597368a4048c3757d6e35523339008242d6aa2466c2d56cd', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
