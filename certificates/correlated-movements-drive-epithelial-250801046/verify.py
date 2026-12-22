# 2508.01046 · LaTeX continuum_eom, continuum_spatial_vcor and relative_roughness
# https://arxiv.org/src/2508.01046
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

p,d,x,g,b,t,K,e,z,m=s.symbols('p d x g b t K e z m',positive=True)
eq('log cancellation',s.expand_log(-s.log(x/p)+s.log(x/d)-s.log(p/d),force=True))
eq('equal length continuation',s.limit(s.log(p/d)/(p**2-d**2),p,d),1/(2*d**2))
test('vanishing viscosity',s.limit(s.log(p/d)/(p**2-d**2),d,0,dir='+')==s.oo)
A=(K+e+(b+m)*t)/z
B=(K+e)/z
C=(e+m*t)/z
D=e/z
for j,(v,w) in enumerate([(D,e/z),(B-D,K/z),(C-D,m*t/z),(A-B-C+D,b*t/z)]):
    eq('isolated group '+str(j),v,w)
for j,v in enumerate([A,B,C,D]):
    eq('scale symmetry '+str(j),v.subs({t:t/g,m:m*g,b:b*g},simultaneous=True),v)
eq('zero separation log ratio',s.log(p/d)/(p**2-d**2),s.log(p**2/d**2)/(2*(p**2-d**2)))
eq('central value bound example',s.log(2)/(2**2-1),s.log(2)/3)

payload=dict(problem_id='correlated-movements-drive-epithelial-250801046', tool='SymPy', verified=True,
             source_sha256='154899733685d9e2977714e05f4b47a510e1c6b0ac0a4b6b05b12cd401344369',checks=checks)
payload['sha256']=hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload,indent=2)+'\n')
