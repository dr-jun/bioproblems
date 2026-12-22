# PMC4432648 · Eqs. (14)–(20), Analytical results, Fig. 2–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4432648/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

b,d,S,q,H=s.symbols('b d S q H',positive=True)
L=b+d
x,m=s.symbols('x m')
f=b*(1-x-m)-S*x*m
g=L*x*(1-x-m)-S*x*m
J=s.Matrix([f,g]).jacobian([x,m])+s.Matrix([[0,S*x*q],[(S*m-H*L*(1-x-m))*q,0]])
st={x:b/L,m:d/(L+S)}
M=J.subs(st).applyfunc(s.factor)
P=d+(L-d*H)*q+S*d*(H-1)*q**2/(L+S)
check('vacancy factor',g-f,(L*x-b)*(1-x-m))
check('mixed x',f.subs(st))
check('mixed m',g.subs(st))
check('mixed trace',M.trace(),-L*(S+b)/(L+S)-b*(L+S)/L)
check('mixed determinant',M.det(),S*b/L*P)
check('x saturation',J.subs({x:1,m:0}).det(),S*(b-L+L*q))
check('m saturation',J.subs({x:0,m:1}).det(),S*b*(q-1))
D=s.sqrt(L*(S+b)*S*d)
Ht=(2*S*d+L*(S+L)+2*D)/(d*(S+L))
Q=(D-S*d)/(S*b)
check('rationalized critical wave',Q,d*(L+S)/(D+S*d))
check('threshold double root',P.subs(H,Ht),d*(q/Q-1)**2)
check('critical drift',s.diff(P,H),d*q*(S*q/(L+S)-1))
check('transversality factor',1-S*Q/(L+S),D/(D+S*d))
check('origin',P.subs(q,0),d)
check('unit range',P.subs(H,1),d+b*q)
check('degenerate mixed state',s.limit(P,d,0),b*q)

payload = dict(problem_id='pigment-cell-movement-is-not-1038ncomms7971', tool='SymPy', verified=True,
               source_sha256='cfb87cdf7c67cf4501ccbf498178505d6bc6206f8b2d3f2c3228a96c3fd077f1', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
