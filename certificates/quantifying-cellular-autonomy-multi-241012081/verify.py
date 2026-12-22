# 2410.12081 · LaTeX Pchem1, Pmech, Pchem2, PCIL and Fig. 3
# https://arxiv.org/src/2410.12081
import hashlib, json
from pathlib import Path
import sympy as s
R=s.Rational
checks=[]
def eq(label,lhs,rhs=0):
    if s.simplify(lhs-rhs) != 0:
        raise AssertionError((label,lhs,rhs))
    checks.append(dict(name=label,ok=True,value=str(lhs)))
def test(label,prop,value=True):
    if not prop:
        raise AssertionError(label)
    checks.append(dict(name=label,ok=True,value=str(value)))

E,T,n,h,b,g,v,c,q,L,a,D=s.symbols('E T n h b g v c q L a D',positive=True)
A=E**3*n*T/(E+h)
M=b*E**2*T
X=g**2*D*a**3*T/c
C=q*T
eq('ratio',A/M,n*E/(b*(E+h)))
eq('saturation',s.limit(A/M,E,s.oo),n/b)
eq('density sign',s.diff(A/M,h),-E*n/(b*(E+h)**2))
eq('flow sign',s.diff(A/M,E),n*h/(b*(E+h)**2))
eq('switch',(A-M).subs(n,b*(E+h)/E))
eq('inactive density',s.cancel((A/M).subs(h,0)),n/b)
eq('exo-flow',X/M,g**2*D*a**3/(c*b*E**2))
eq('exo-contact',X/C,g**2*D*a**3/(c*q))
eq('switch composition',X/M,(X/C)*(C/M))
eq('flow vanishes',s.limit(A,E,0,dir='+'))
eq('sensitivity',s.diff(X/C,c),-X/(c*C))
test('scale ambiguity',R(3,2)>1 and R(3,2)*R(1,2)**2<1)

payload=dict(problem_id='quantifying-cellular-autonomy-multi-241012081', tool='SymPy', verified=True,
             source_sha256='5b93d5003659e5b6efb595a058921395a52b8ed64d734138f43e326c70a7b456',checks=checks)
payload['sha256']=hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload,indent=2)+'\n')
