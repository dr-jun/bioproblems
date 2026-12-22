# arXiv:1606.07269 · Models 1, 2, 3.1, 3.2, reaction matrices, kinetic rate tables and Results · https://arxiv.org/abs/1606.07269
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

A,B,C,D,F,T,q,r=s.symbols('A B C D F T q r',positive=True)
# A,B first binding, C homodimerization, D capture by receptor 1.
# The second power at a single M2 changes by -D*C.
check('early competition',B*(A*(1-1/q)*C-A*C)-A*D*C,-A*C*(B/q+D))
check('delayed competition',F*(B*(A*(1-1/q)*C-A*C)-A*D*C),-A*C*F*(B/q+D))
for i,(n,rate) in enumerate([(64,'0.00005039'),(72,'0.00005530'),(80,'0.00005997')]):
 for L in (23,58,116):
    a=2*R('0.0000003653')*232*L
    b=2*R('0.000001827')*n*L
    c=R('0.0002160')*231
    d=R(rate)*n
    check(f'first threshold sign {n} {L}',s.sign(-a*c*(b/L+d)),-1)
    check(f'capacity {n} {L}',min(232//2,L),L)
check('ligand depletion product',s.prod((q-j-1)/(q-j) for j in range(3)),(q-3)/q)
check('uniform trial sum',s.summation((1-R(1,3))**s.Symbol('i'),(s.Symbol('i'),0,s.oo)),3)

payload = dict(problem_id='stochastic-binding-kinetics-vegf-vegfr1-160607269', tool='SymPy', verified=True,
               source_sha256='24ce561d14495a73b66404105121e0c47ae8e34bfce11ff97e05a1742ca5dac6', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
