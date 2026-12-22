# PMC6785383 · Appendix (A1)–(A3), Fig. 2 and Table 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6785383/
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

A,E,k,t,T,c=s.symbols('A E k t T c',positive=True)
C=(A+E)/k+(c-(A+E)/k)*s.exp(-k*t)
end=C.subs(t,T)
Y=E/k+(end-E/k)*s.exp(-k*(t-T))
check('A1 on',s.diff(C,t),A+E-k*C)
check('A1 off',s.diff(Y,t),E-k*Y)
check('initial',C.subs(t,0),c)
check('continuity',Y.subs(t,T),end)
check('excess half',Y.subs(t,T+s.log(2)/k)-E/k,(end-E/k)/2)
check('printed residual at k=2',s.exp(-2*2*s.log(2))-R(1,2),-R(7,16))
check('shift ratio',s.exp(-k*(2*t))/s.exp(-k*t),s.exp(-k*t))

payload = dict(problem_id='pharmacokinetics-omega-fatty-acids-jclnu201903040', tool='SymPy', verified=True,
               source_sha256='d85c137e4dc774b8220ec6b3dcb1c63d6dbb0fcc9bc89dfc50c6bd8cdbbac707', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
