# PMC5093908, Eqs. 1–4, Differential survival in S and non-S RBCs and Figs. S1–S2
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

p,x,y,r,A,B=sy.symbols('p x y r A B',positive=True)
z=lambda x:x/(x+r*(1-x))
inv=r*y/(1-y+r*y)
verify('inverse',sy.cancel(z(inv)-y)==0,inv)
for h in [R(3,10),R(1,2),R(7,10),0,1]:
    verify('target '+str(h),sy.cancel(z(inv.subs(y,h))-h)==0,sy.factor(inv.subs(y,h)))
ratio=(1-1/A)/(1-1/B)
verify('Eq 4 exponent',sy.cancel(ratio-(A-1)*B/((B-1)*A))==0,ratio)
verify('opposite exponent',ratio.subs({A:2,B:4})==R(2,3) and R(1,3)*R(2,4)==R(1,6),R(1,6))
a=sy.exp(1/R('14.94')); b=sy.exp(1/R('4.76'))
for n,f,lo,hi in [('with age zero',ratio,R('.3416'),R('.3418')),('printed',(A-1)*A/((B-1)*B),R('.2565'),R('.2568'))]:
    w=sy.N(f.subs({A:a,B:b}),24)
    verify(n,lo<w<hi,w)
L=lambda m:(sy.pi*m*sy.coth(sy.pi*m)+1)/2
for i,j in [(0,241),(1,192)]:
    val=sy.N((L(R('2.25'))-i)/(L(R('10.33'))-i),24)
    verify('first age '+str(i),R(j,1000)<val<R(j+1,1000),val)

payload = dict(problem_id='mathematical-modeling-erythrocyte-chim-101002ajh24449', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "0c6d115d0e307051abf0110e13278e364dbfabfc2b496906dfedc31b07d20e26"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
