# PMC8126291 · Determination of MGR and TDT, Fig. 1 and survival results · https://pmc.ncbi.nlm.nih.gov/articles/PMC8126291/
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

from math import comb
t,m,D=s.symbols('t m D',positive=True)
month=R('30.4375')
check('days in average month',month,R(487,16))
check('exact threshold',month*(D+R(39,10)*t/month-D)/t,R(39,10))
check('volume factor',(D+m*t/month)**3/D**3,(1+m*t/(D*month))**3)
check('fast absolute example',month*(105-100)/month,5)
check('slow absolute example',month*(12-10)/month,2)
assert R(105,100)**3<R(12,10)**3
# Table 2. Columns are PD, SD, PR/CR. Fisher uses fixed margins.
for tag,low,high,n,printed in [('discovery',(4,9,15),(21,1,3),53,284),
                                ('confirmation',(23,13,39),(32,3,11),121,51),
                                ('validation',(18,23,53),(30,11,23),158,37)]:
    N=sum(low)+sum(high);P=low[0]+high[0];H=sum(high);a=high[0]
    check(tag+' available responses',N,n)
    coeff={k:comb(H,k)*comb(N-H,P-k) for k in range(max(0,H+P-N),min(H,P)+1)}
    check(tag+' Vandermonde',sum(coeff.values()),comb(N,P))
    fisher=R(sum(v for v in coeff.values() if v<=coeff[a]),comb(N,P))
    def score(lam):
        return sum((k-a)*c*lam**k for k,c in coeff.items())
    lo=R(2*printed-1,20);hi=R(2*printed+1,20)
    assert score(lo)<0<score(hi)
    if tag!='validation':
        assert fisher<R(1,10000)
    else:
        assert R(355,10**6)<fisher<R(365,10**6)
    checks.append(dict(name=tag+' exact test',ok=True,p_exact=str(fisher),p=str(s.N(fisher,8)),
                       or_bracket=[str(lo),str(hi)],cross_product=str(R(a*(N-H-P+a),(H-a)*(P-a)))))

payload = dict(problem_id='pretreatment-metastatic-growth-rate-jitc2021002350', tool='SymPy', verified=True,
               source_sha256='9b954a44691a802adb57905c9a7a3d0126b3d190fc6cc3ef3a7f3d15bc3906c7', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
