"""Algebraic verification. exactForwardSingleStage, MILP, stoMILP, moreEffectiveConc and nestedEulerApprox"""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = {}
Q = s.Rational

def check(name, value):
    if not bool(value) or name in checks:
        raise ValueError(name)
    checks[name] = True

def zero(name, expr):
    check(name, s.cancel(expr) == 0)

r,h,a,b,w,e,z,y,u,v,L,B=s.symbols('r h a b w e z y u v L B',positive=True)
zero('pk_increment',z+h*(-a*z+u/h/v)-((1-a*h)*z+u/v))
zero('pd_difference',(z+h*(a*(L-z)-w))-(y+h*(a*(L-y)-e))-((1-a*h)*(z-y)-h*(w-e)))
zero('error_iteration',(1+L*h)*(B/L*((1+L*h)**2-1))+h*B-B/L*((1+L*h)**3-1))
zero('stability_boundary',(1-2)**2-1)
zero('absolute_population',s.exp(s.log(100)-s.log(Q(1,2)))-200)
zero('corrected_allocation',s.exp(s.log(100)+s.log(Q(1,2)))-50)
check('chance_counterexample',2*60>100 and 60*Q(1,2)<=100)
check('conservative_exclusion',80+20==100 and 80>50)
zero('equal_scenario',s.log(60)+h*(a*(s.log(60)-s.log(60))-0)-s.log(60))
zero('bilinear_gap',Q(1,2)**2-Q(1,4))

out = dict(problem_id='combination-chemotherapy-optimization-discrete-211102000', tool='SymPy', checks=checks, verified=True,
           source_sha256='d7db0efa6e90980be7610497b6e19268d69b9a1de19ef4fa4fb8f6334ed88137', script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out['sha256'] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(out, sort_keys=True, indent=2)+'\n')
