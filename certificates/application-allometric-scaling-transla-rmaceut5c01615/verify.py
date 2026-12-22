# PMC13231417 · Eq. (1), translation system, Translational Model Parameters and Model Prediction vs. Observed Data tables
# https://pmc-oa-opendata.s3.amazonaws.com/PMC13231417.1/PMC13231417.1.xml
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

k,b,d,V,U,Q,M,x,y,r,j,z,s0=s.symbols('k b d V U Q M x y r j z s0',positive=True)
X=b*M-d*x/V-Q*(x/V-y/U)
Y=Q*(x/V-y/U)
eq('total antibody',X+Y,b*M-d*x/V)
eq('mass and precursor balance',X+Y+b/k*(-k*M),-d*x/V)
G=s.factor(b*(z+Q/U)/((z+k)*((V*z+d+Q)*(z+Q/U)-Q**2/U)))
eq('integrated central transfer',G.subs(z,0),b/(k*d))
eq('one compartment',G.subs(Q,0),b/((z+k)*(z*V+d)))
eq('two-pool extra centroid',(-s.diff(G,z)/G).subs(z,0),1/k+(V+U)/d)
eq('one-pool centroid',s.cancel(-s.diff(G.subs(Q,0),z)/G.subs(Q,0)).subs(z,0),1/k+V/d)
eq('repeated root pulse',s.limit((s.exp(-k*j)-s.exp(-r*j))/(r-k),r,k),j*s.exp(-k*j))
eq('141 AUC per input exponent',R('-.43')-R('-.14')-R('.79'),R('-1.08'))
eq('142 AUC per input exponent',R('-.59')-R('-.042')-R('.80'),R('-1.348'))
eq('one kg power law',s0*s.Integer(1)**r,s0)
for code,obs,pred,within in [('141 area','.28','.078 .33',[False,True]),
        ('141 peak','6.96','2.13 8.00',[False,True]),('142 area','.0013','.0035 .0012',[False,True]),
        ('142 peak','1.93','3.63 1.45',[True,True]),('1944 area','.42','.28',[True]),('1944 peak','3.02','2.23',[True])]:
    for i,(q,inside) in enumerate(zip(pred.split(),within)):
        factor=max(R(q)/R(obs),R(obs)/R(q))
        test(code+' column '+str(i),bool(factor<=2)==inside,factor)
eq('142 mouse peak direction',R('3.63')/R('1.93'),R(363,193))
eq('1944 area display',R('.42')/R('.28'),R(3,2))
eq('1944 peak display',R('3.02')/R('2.23'),R(302,223))

payload=dict(problem_id='application-allometric-scaling-transla-rmaceut5c01615', tool='SymPy', verified=True,
             source_sha256='d2ec95ec491753bad24b7ae4e71de616a6a8fe749f679a18bd0807e776832e0b',checks=checks)
payload['sha256']=hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload,indent=2)+'\n')
