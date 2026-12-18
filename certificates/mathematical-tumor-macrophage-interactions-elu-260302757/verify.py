"""Exact algebra for Model, thm2.1 through thm2.1_e, tre0, sec:sec3_2, Fig_bif1–2 and tab:table1."""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = {}

def check(name, condition):
    if not bool(condition) or name in checks:
        raise ValueError(name)
    checks[name] = True

def zero(name, value):
    check(name, s.cancel(value) == 0)

R = s.Rational
y,z,M,k=s.symbols('y z M k',positive=True)
d=R(56,1000)
A=R(431,1000)*(1-y/100)
t=y/(2*(1+y))
g=R(1,10)*(1+y/(2*(10+y)))
U=(d+3*t/2)/(d+t)**2
D=d*(11+A)*U-A
K=s.cancel(A*(d*1000+M*g)/(M*D))
a=M*k/(d+t)
b=M*k*t/(d+t)**2
n=M*(k+g)/d
j=M/d*(g+k*(t/(d+t))**2)
zero('sum',n-a-b-j)
zero('effective kill',a+b/2-M*k*U)
zero('M2',M*g+t*b-d*j)
zero('M3',t*a-(t+d)*b)
zero('equation',d*(A*(1000+j+b/2)-11*(a+b/2))-M*D*(K-k))
zero('extinction',K.subs(y,0)-431*(M+560)/(110000*M))
def signs(f):
 num,den=s.cancel(f.subs(y,100*z/(1+z))).as_numer_denom()
 check('denominator '+str(len(checks)),den.is_positive)
 return [1 if v.is_positive else -1 if v.is_negative else 0 for v in s.Poly(num,z).all_coeffs()]
check('positive slope weight',signs(D)==[1]*4)
check('one change',signs(K.diff(y))==[-1]*4+[1]*5)
check('decreasing supply threshold',s.cancel(K.diff(M)).subs(y,1).is_negative)
check('M2 at fixed polarization',s.factor(j.diff(y)).is_positive)
check('baseline region',K.subs({y:0,M:R(2,5)})>R(2,5))

out = dict(problem_id="mathematical-tumor-macrophage-interactions-elu-260302757", tool="SymPy", verified=True, checks=checks,
           source_sha256="8e984ac508583ecc96e463c467031b041754ca03bb04b44d52147e93699b9f8d", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
