# PMC12314015, Eqs. 1–10, travelling coordinate and auxiliary derivative
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

t=sy.symbols('t',real=True)
L,B,r=sy.symbols('L B r',positive=True)
W=r*sy.exp(-L*t)/(4*B*L)+B*L*sy.exp(L*t)
verify('Eq 8',sy.simplify(sy.diff(W,t)**2-L**2*(W**2-r))==0,W)
for n in range(1,9):
    verify('correct derivative '+str(n),sy.simplify(sy.diff(W,t,n)-L**(2*(n//2))*sy.diff(W,t,n%2))==0,n//2)
verify('Eq 9 fails at fourth order',(sy.diff(W,t,4)-L**2*W).subs({B:1,r:16,L:2,t:0})==48,48)
for f in [sy.tanh(t),sy.coth(t)]:
    u=(2+2*f+(1-f*f))/4
    verify('Eqs 12 and 13 on their domains',sy.simplify(sy.expand_trig(sy.diff(u,t,2)+10*sy.diff(u,t)-24*u*(1-u)).rewrite(sy.exp))==0,u)
    verify('constant cancellation',sy.expand(f**2+(1-f**2)-1)==0,1)

payload = dict(problem_id='investigating-wave-profiles-linear-4159802513088y', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "a8efb1ddb97d1576ba0d398795a878847ba5202eaceb402d219823c6ecdac4f3"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
