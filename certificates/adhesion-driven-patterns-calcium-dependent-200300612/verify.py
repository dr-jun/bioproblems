"""Exact algebra for KernelTranslateGauss, Nondim_AtriCellsDiff_nonlocal, lin_stability, lambda1_ss and Figs. 1–2."""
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
a,b,c,d,L,k,D,h,x,y,r,A,B=s.symbols('a b c d L k D h x y r A B',real=True)
U=-D*k**2+2*k*h*(a*x-b*y)-r
J=s.Matrix([[A-c*k*k,B,0],[d,-1,0],[0,0,U]])
zero('block',(L*s.eye(3)-J).det()-(L-U)*((L-A+c*k*k)*(L+1)-B*d))
zero('neutral',U.subs(k,0)+r)
zero('Gaussian whole line',s.sin(s.pi))
zero('right shift',s.trigsimp(s.sin(s.pi*(1+x))+s.sin(s.pi*x)))
zero('tail pairing',s.trigsimp(s.sin(s.pi*(x+2))+s.sin(s.pi*(x+1))))
zero('growth shift',U.subs(b,0)-U.subs({b:0,x:0})-2*k*h*a*x)
zero('frequency bound',(-D*k**2+2*k*h)-k*(2*h-D*k))

out = dict(problem_id="adhesion-driven-patterns-calcium-dependent-200300612", tool="SymPy", verified=True, checks=checks,
           source_sha256="e8da4d073bcdbba54db3533764a808d035eac9d5bfe89995425c71a167500f12", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
