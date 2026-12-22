# PMC13038671 · Dermal model Eqs. (1)–(5), Figs. 5–7, Tables 2–4
# https://pmc-oa-opendata.s3.amazonaws.com/PMC13038671.1/PMC13038671.1.xml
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

a,b,c,p,q,r,s1,w,k,L=s.symbols('a b c p q r s1 w k L',positive=True)
f=p*q*(r*a-b)/(p+r*q)
eq('series interface coefficient',p*q/(p+r*q),1/(1/q+r/p))
eq('equilibrium',f.subs(b,r*a))
eq('equal diffusivities slope',f.subs({p:q,r:1}),q*(a-b)/2)
eq('thickness and loss matching',k*L*c-(q/L)*c,c*(k*L**2-q)/L)
g=w*(s1*b-c)
out=k*c
res=s.Matrix([-f,f-g,g-out,out])
eq('all layers and sink',sum(res))
eq('printed literal example', (f+g+out).subs({a:1,b:0,c:0,p:1,q:1,r:1}),R(1,2))
eq('stable weighted decay',a*res[0]+b/r*res[1]+c/(r*s1)*res[2],
   -p*q*(r*a-b)**2/((p+r*q)*r)-w*(s1*b-c)**2/(r*s1)-k*c**2/(r*s1))
for i,v in enumerate([a,b,c]):test('boundary nonnegative '+str(i),res[i].subs(v,0).is_nonnegative==True)
for name,obs,y,ratio,aa in [('AUC24','90.9','263.8','2.90','2.90'),('AUC168','5233.7','5546.5','1.06','1.06'),
    ('peak','52.5','49.1','.94','1.07'),('time','144','155.3','1.08','1.08')]:
    z=R(y)/R(obs)
    test(name+' table',abs(z-R(ratio))<=R(1,200) and abs(max(z,1/z)-R(aa))<=R(1,200),z)
test('early prediction outside twofold',R('263.8')>2*R('90.9'))

payload=dict(problem_id='simulation-application-enhancing-precl-1334602501974x', tool='SymPy', verified=True,
             source_sha256='cdb3766c7761415b8fc2fb0ae4c1415e6cb731fba62c521450c0360c497e9ecb',checks=checks)
payload['sha256']=hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload,indent=2)+'\n')
