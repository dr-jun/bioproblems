"""Algebraic verification. Eqs. (1)–(6), Table 1, P1/P2 and Fig. 10"""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = {}
Q = s.Rational

def check(name, value):
    if not bool(value) or name in checks:
        raise ValueError(name)
    checks[name] = True

def zero(name, expr):
    check(name, s.cancel(expr) == 0)

S,A,D,L,T,p,q,U,V,v,d,e,t,z,h,n=s.symbols('S A D L T p q U V v d e t z h n')
F=s.Matrix([(p*(2-S)-1)*U*S,2*(1-p)*U*S+(q*(2-A-L)-1)*V*A,
            2*(1-q)*V*A-d*D,(t*(2-A-L)-1)*v*L,2*(1-t)*v*L-e*T])
point={S:Q(1,2),A:1,D:Q(1,2),L:0,T:0,p:Q(2,3),q:Q(1,2),U:Q(3,4),V:Q(1,2),d:1}
check('all five balances',F.subs(point)==s.zeros(5,1))
check('printed value',Q(1,2)/(2*(1-Q(1,2)))!=1)
zero('feedback substitution',1/(1+2*Q(1,2))-Q(1,2))
zero('healthy correction',F[2].subs(A,d*D/(2*(1-q)*V)))
zero('coexistence factor',F[1].subs(L,2-1/t-A)-2*(1-p)*U*S-(q/t-1)*V*A)
Y=s.Matrix([S,A,D,L,T])
a,b,c,f=s.symbols('a b c f')
J=F.jacobian(Y)
J[:,2]+=F.jacobian([p,q,U,V])*s.Matrix([a,b,c,f])
pt={S:0,A:0,D:0,L:2-1/t,T:2*(1-t)*v*(2-1/t)/e}
check('boundary',F.subs(pt).applyfunc(s.cancel)==s.zeros(5,1))
zero('boundary spectrum',(z*s.eye(5)-J.subs(pt)).det()-(z-(2*p-1)*U)*(z-(q/t-1)*V)*(z+d)*(z-(1-2*t)*v)*(z+e))
zero('healthy invasion',J[3,3].subs(L,0)-v*(t*(2-A)-1))
zero('activation threshold',F[0].subs(S,2-1/p))

out = dict(problem_id='feedback-regulation-stem-cell-acute-s1291801805612', tool='SymPy', checks=checks, verified=True,
           source_sha256='fe994104b1ae648925e3c75f94a3a683a6e6312ec973408d6e3e6aaa2d61a108', script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out['sha256'] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(out, sort_keys=True, indent=2)+'\n')
