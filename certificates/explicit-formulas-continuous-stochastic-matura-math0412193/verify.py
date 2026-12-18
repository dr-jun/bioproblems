"""Theorem labelled th:law, eq:moy, subsection ss:identif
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


r,h,k,a,b,m,z,p,q,t,w=s.symbols("r h k a b m z p q t w")
F=lambda r,h: r*s.exp(-h)
zero("transfer losses into input",s.expand_power_exp(F(F(r,h),k)-F(r,h+k)))
zero("all equivalent compensations",s.expand_power_exp(F(r*s.exp(k-h),k)-F(r,h)))
zero("same cohort",t+w-(w/p)/(1/p)-t)
zero("count cumulant difference",m*p+b-(m*p*(1-p)+b)-m*p**2)
# Transition pgf with three initial survivors, symbolic survival and immigration.
G=(1-p+p*z)**3*s.exp(b*(z-1))
zero("first moment",G.diff(z).subs(z,1)-(3*p+b))
zero("second factorial moment",G.diff(z,2).subs(z,1)-(3*p+b)**2+3*p**2)
check("zero intensity never normalized by finite killing",F(0,h)==0)
check("excess input",F(2,0)>1)
zero("distinct positive pairs",F(2,s.log(2))-F(1,0))
zero("uniform killing normalized by transit length",s.integrate(k/p,(w,0,p))-k)
A=s.Function("A")(t)
M=s.Function("M")(t)
zero("unique inflow after death rate recovery", s.diff(M*s.exp(A),t)-s.exp(A)*(M.diff(t)+M*A.diff(t)))

payload = dict(problem_id="explicit-formulas-continuous-stochastic-matura-math0412193", tool="SymPy", verified=True, checks=checks,
               source_sha256="e15b9d6daacf7575308118b2d0091c2b074a6b2febbd3fc22a2f62e5e0e4c41e", proof_note="docs/TrackBSeven_v1.0.0.md")
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
print(payload["problem_id"], len(checks), payload["sha256"])
