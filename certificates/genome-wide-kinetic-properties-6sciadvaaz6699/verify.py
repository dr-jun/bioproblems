"""Independent exact checks for AllelicBurst. Methods, intrinsic noise and b,f displays, turnover Eqs. (1)–(2), Nanog calibration."""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, proposition):
    if not bool(proposition):
        raise ValueError(name)
    checks.append(name)

m,h,g,r,j,i,t,x,y,u,v=s.symbols('m h g r j i t x y u v',positive=True)
b=m*h-1
f=m*g/b
check('size frequency product',s.cancel(b*f-m*g)==0)
check('Poisson obstruction',b.subs(h,1/m)==0 and (m*g).is_positive)
check('normalization cancels',s.factor((x*t/u-y*t/v)**2/(2*t**2)-(x/u-y/v)**2/2)==0)
check('frequency sensitivity',s.factor(f.diff(h)+g*m**2/b**2)==0)
obs=lambda r,i,j:1/(i*(1+r*j))
z=obs(r,i,j)
check('turnover inversion',s.cancel((1-z*i)/(z*i*j)-r)==0)
R=s.Rational
check('indistinguishable calibrations',obs(1,R(1,2),1)==obs(1,R(2,3),R(1,2)) and obs(3,R(1,2),1)==obs(4,R(2,3),R(1,2)))
check('Nanog ratio within rounding',abs(1/R('3.436867')-R('0.290963'))<R(1,10**6))
check('nonnegative rate inversion',s.simplify(1-1/(1+1/r)-1/(1+r))==0)

result = dict(problem_id="genome-wide-kinetic-properties-6sciadvaaz6699", tool="SymPy", verified=True, checks=checks,
              source_sha256="19d93399fa8b53cd404d58186642c668390148777bcabfae061430a7029a0118")
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, sort_keys=True, indent=2)+"\n")
print(result["sha256"])
