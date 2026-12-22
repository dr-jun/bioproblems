# 2306.07250 · LaTeX MCTprediction, Fig. mct_sim_comp and RFOT fits
# https://arxiv.org/src/2306.07250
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

x,g,A=s.symbols('x g A',positive=True)
c=s.symbols('c',real=True)
L=s.log(A)+g*(s.log(x)-s.log(1-c*x))
eq('Angell slope',L.diff(x),g/(x*(1-c*x)))
eq('curvature',L.diff(x,2),g*(2*c*x-1)/(x*(1-c*x))**2)
eq('transition',L.diff(x,2).subs(x,1/(2*c)))
for y,a in [(R(1,4),-1),(R(3,4),1)]:
    test('sign '+str(y),a*L.diff(x,2).subs({c:1,x:y,g:R(3,2)})>0)
u,v,t,w=s.symbols('u v t w',positive=True)
C=(u*w-v*t)/(w-t)
B=(v-u)/(w-t)
eq('recover lower critical intercept',C+B*t,u)
eq('recover second point',C+B*w,v)
h=s.symbols('h',positive=True)
eq('three-point affine invariant',(v-u)*(h-t)-(C+B*h-u)*(w-t))
eq('3/2 time scaling',s.Pow(4,-R(3,2)),R(1,8))

payload=dict(problem_id='structure-dynamics-feedback-mechanism-230607250', tool='SymPy', verified=True,
             source_sha256='4d4d2f74bad99db7f0b97bad61df4e92c5f29f7f01486767b6604b76e53fc3e7',checks=checks)
payload['sha256']=hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload,indent=2)+'\n')
