# PMC10192714 · Fluorescence correlation spectroscopy Eq. (1), Figs. 3–4
# https://pmc-oa-opendata.s3.amazonaws.com/PMC10192714.1/PMC10192714.1.xml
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

a,b,u,v=s.symbols('a b u v',positive=True)
M=lambda j:a*u**j+b*v**j
d=M(0)*M(2)-M(1)**2
eq('Hankel determinant',d,a*b*(u-v)**2)
eq('recover sum',M(0)*M(3)-M(1)*M(2),(u+v)*d)
eq('recover product',M(1)*M(3)-M(2)**2,u*v*d)
eq('recover fast weight',(M(1)-v*M(0))/(u-v),a)
eq('recover slow weight',(u*M(0)-M(1))/(u-v),b)
eq('coalescence',d.subs(u,v))
eq('absent component',d.subs(a,0))
t,D,w=s.symbols('t D w',positive=True)
g=1/(1+t/D)/s.sqrt(1+t/(w**2*D))
eq('diffusion tail',s.limit(g*t**R(3,2),t,s.oo),w*D**R(3,2))
eq('diffusion correction',s.limit(t*(g*t**R(3,2)/(w*D**R(3,2))-1),t,s.oo),-D*(1+w**2/2))
for j in range(4):eq('lag '+str(j),a*s.exp(-j/u)+b*s.exp(-j/v),M(j).subs({u:s.exp(-1/u),v:s.exp(-1/v)},simultaneous=True))

payload=dict(problem_id='dynamical-organization-core-pluripoten-ell20231125015', tool='SymPy', verified=True,
             source_sha256='345992a6753325ebb49d31e91d73f9491835c35a1c30f19249002f95c399bcc0',checks=checks)
payload['sha256']=hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload,indent=2)+'\n')
