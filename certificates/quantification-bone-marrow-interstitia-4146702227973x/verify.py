# PMC8770570 · Fig. 3, Supplementary Fig. 13, calibration and depth correction (1)–(6) · https://pmc.ncbi.nlm.nih.gov/articles/PMC8770570/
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

K,C,a,b,Rr,h,A,B,G,H,x,y=s.symbols('K C a b Rr h A B G H x y',positive=True)
F=lambda r:K*(r-a)/(b-r)
check('calibration inverse',F((K*a+C*b)/(K+C)),C)
check('upper difference',F(Rr+h)-F(Rr),K*(b-a)*h/((b-Rr)*(b-Rr-h)))
check('curvature',s.diff(F(Rr),Rr,2),2*K*(b-a)/(b-Rr)**3)
ratio=(A+x*B)/(G+x*H)
z=(ratio-A/G)/(B/H-ratio)
check('ratio channel',z*G/H,x)
check('red factor exception',(z*B/A).subs({A:1,B:2,G:1,H:1,x:1}),2)
check('sequential attenuation',s.exp(-(x+y))*s.exp(x)*s.exp(y),1)
check('reference occupancy',x/(K+x)/(y/(K+y))*(1/K+1/x)/(1/K+1/y),1)

payload = dict(problem_id='quantification-bone-marrow-interstitia-4146702227973x', tool='SymPy', verified=True,
               source_sha256='64dcf4cb305dad6f6125e85d31d27db1c38adb2e388e814ccb19ae59d8248b07', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
