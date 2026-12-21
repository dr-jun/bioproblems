# arXiv:1808.04073 · Quick guide to equations and assumptions, Results transition paths and flux paragraphs · https://arxiv.org/abs/1808.04073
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

a,b,c=s.symbols('a b c',positive=True)
check('combinations not probabilities',s.binomial(3,2),3)
check('normalization',sum(i/(a+b+c) for i in [a,b,c]),1)
for name,w,p in [('forward',[22157,262270,23813],[719,8509,773]),('reverse',[218300,93693,202450],[4243,1821,3935])]:
 for i in range(3):
  check(name+str(i),s.floor(R(10000*w[i],sum(w))+R(1,2)),p[i])
check('competing transition',s.integrate(a*s.exp(-(a+b+c)*s.Symbol('z')),(s.Symbol('z'),0,s.oo)),a/(a+b+c))

payload = dict(problem_id='quantification-underlying-mechanisms-relations-180804073', tool='SymPy', verified=True,
               source_sha256='0cf7b2bac2c4788a774175050be855854921d6e46add25428a1da8105c72b26a', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
