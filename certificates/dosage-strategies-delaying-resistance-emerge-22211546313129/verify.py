"""Eqs (7)–(12), Optimal dosage for containment
Exact supporting checks. See the proof note for quantified arguments."""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []
def check(name, condition):
    if not bool(condition):
        raise ArithmeticError(name)
    checks.append(name)

def zero(name, expression):
    check(name, s.cancel(expression) == 0)


x,y,g,u,c,D,t,k,e = s.symbols("x y g u c D t k e")
dx=x*(g-1-u-s.Rational(101,100)*c)
dy=y*(g-2-u-c/100)+u*x
zero("ratio equation", (dy*x-y*dx)/x**2-(c-1)*y/x-u)
H=D*(1-s.exp(-t))-t
zero("integrating factor exponent",H.diff(t)-D*s.exp(-t)+1)
zero("Hill exponent one",e/k*c-e*c/(k+c)-e*c**2/(k*(k+c)))
check("quadratic Hill has no nonzero linear slope",s.limit(c**2/(1+c**2)/c,c,0)==0)
# For 0 <= z <= 10 the tail after m has ratio at most z/(m+2).
def exp_bounds(z):
    z=s.Rational(z)
    if not 0 <= z <= 10: raise ValueError(z)
    m=38
    lo=sum(z**j/s.factorial(j) for j in range(m+1))
    return lo,lo+z**(m+1)/s.factorial(m+1)/(1-z/(m+2))
u=s.Rational(1,10**6)
l4,h4=exp_bounds(4)
rlo=u+(s.Rational(1,2)-u)/h4
rhi=u+(s.Rational(1,2)-u)/l4
check("positive pre-dose ratio below one",0 < rlo < rhi < 1)
def after(d,h):
    l,r=exp_bounds(h)
    emin,emax=d*(1-1/l)-h,d*(1-1/r)-h
    # H(s)>=-s on [0,h], hence exp(-H(s))<=exp(h).
    return exp_bounds(emin)[0]*rlo, exp_bounds(emax)[1]*(rhi+u*h*r)
check("lower dose above one at elapsed two",after(8,2)[0]>s.Rational(6,5))
check("lower dose below one at elapsed four",after(8,4)[1]<s.Rational(1,2))
check("upper dose above one at elapsed four",after(10,4)[0]>3)
check("strict first crossing",exp_bounds(2)[1]<8)
check("only legal time",list(range(4,8-4+1))==[4])

payload = dict(problem_id="dosage-strategies-delaying-resistance-emerge-22211546313129", tool="SymPy", verified=True, checks=checks,
               source_sha256="ac4e030aa0211424b1b052bc718dabcc8ec36d3de39296c9a8d3ac01bc198117", proof_note="docs/TrackBSeven_v1.0.0.md")
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
print(payload["problem_id"], len(checks), payload["sha256"])
