# PMC13621226 · General weights and corrected sandwich, Methods and Table 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC13621226/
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

t=s.symbols("t",nonnegative=True)
e,H,L,d0,d1,x=s.symbols("e H L d0 d1 x",real=True)
u=s.exp(-t)
for i,d in enumerate([d0,d1]):
    S=u*(1+x*d*(u-1))
    f=u*(1+x*d*(2*u-1))
    check("survival derivative "+str(i),s.diff(S,t)+f)
    check("normalization "+str(i),s.integrate(f,(t,0,s.oo)),1)
    check("centered event residual "+str(i),s.integrate(u*(f-S),(t,0,s.oo)),x*d/3)
I=e*(1-e)
C=H*((1-e)*d1+e*d0)/6
B=I*((L/e-H/e**2)*e*d1-(L/(1-e)+H/(1-e)**2)*(1-e)*d0)/6
tilt=L*I*(d1-d0)/6
check("estimated score derivative",B,tilt-C)
gap=(B**2+2*B*C)/I/(H/4)**2
check("sandwich contrast",gap,(tilt**2-C**2)/I/(H/4)**2)
point={e:R(1,4),d0:-R(3,4),d1:R(1,4)}
check("orthogonal witness",C.subs(point))
for key,h,l,val in [("ATE",1,0,0),("ATT",e,1,R(4,3)),("ATO",I,1-2*e,R(16,27))]:
    check(key+" corrected minus uncorrected",gap.subs({H:h,L:l}).subs(point),val)

payload = dict(problem_id='conservativeness-robust-variance-estim-101002pst70130', tool='SymPy', verified=True,
               source_sha256='2c8a38ea8837d2e1a742252ca150d867ba7b0f2ace75ae2f37006fe42a88477f', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
