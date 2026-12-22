# arXiv:2502.17455v1 · Assumptions 1–2, our_system, partial_derivatives_4, steady_recurrence_existence_3 and paragraph after F_H_0 · https://arxiv.org/abs/2502.17455v1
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

r,a,b,g,m,K,S,T,L,u,c=s.symbols('r a b g m K S T L u c',positive=True)
F=r*(K-S)*(g+m+b*S)*(1+S)
H=K*(a*(g+b*S)+m)
check('cubic curvature',F.diff(S,2),2*r*(b*(K-1)-g-m-3*b*S))
check('convex witness',F.diff(S,2).subs({g:1,m:1,r:1,K:100,b:1,S:1}),188)
check('strict logarithmic test',(F/H).diff(S)/(F/H),-1/(K-S)+1/(1+S)+b*m*(1-a)/((g+m+b*S)*(a*(g+b*S)+m)))
trans=u*S*T*(L-T)/(K*L)
check('stem transfer Jacobian',(-trans).diff(T),-u*S*(L-2*T)/(K*L))
check('printed sign counterexample',(-trans).diff(T).subs({u:1,S:1,L:4,K:2,T:1}),-R(1,4))
check('transfer conservation',(r*T*(1-T/L)+trans)+(r*S*(1-S/K)-trans),r*T*(1-T/L)+r*S*(1-S/K))
check('threshold at origin',(F/H).subs(S,0),r*(g+m)/(a*g+m))
check('capacity zero',(F/H).subs(S,K))

payload = dict(problem_id='simplified-immunotherapy-glioblastoma-multifor-250217455', tool='SymPy', verified=True,
               source_sha256='fb37b0d21eb862dc3c1c0edf955ef9d797f50f92a5b3985b8290a7ecc3642cce', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
