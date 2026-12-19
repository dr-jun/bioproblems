"""Algebraic verification. Sections 2–3, logitmodel, bayesian_hierarchical, dose-regimen toxicity model and final selection"""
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

x,y,t,a,b,c,u,v,w=s.symbols('x y t a b c u v w',positive=True)
f=lambda z:z/(1+z)
zero('pairwise_excess',(x-t)**2-(y-t)**2-(x-y)*(x+y-2*t))
zero('logistic_order',f(y)-f(x)-(y-x)/((1+x)*(1+y)))
zero('first_event_cdf',a+(b-a)+(c-b)+(1-c)-1)
zero('shared_peak_indicator',1-(1-u)*(1-v)-(u+(1-u)*v))
for i,m in enumerate([Q(1),Q(1,100)]):
    check('cdf_crossing_'+str(i), (-1)**i*(f(4*m)-(f(m)+f(9*m))/2)>0)
zero('two_way_sampling_variance',a/w+b/v+c/(v*w)-(v*a+w*b+c)/(v*w))

out = dict(problem_id='bayesian-dose-regimen-assessment-early-201111480', tool='SymPy', checks=checks, verified=True,
           source_sha256='bbe5059c31aac8374aabfe863d5149b2c2b7df20e38369b2681eb1043b6fa794', script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out['sha256'] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(out, sort_keys=True, indent=2)+'\n')
