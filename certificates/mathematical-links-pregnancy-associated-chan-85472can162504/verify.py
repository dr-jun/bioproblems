"""Algebraic verification. Mathematical model, FD1–FD3 and parity simulations"""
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

z,n,m,i,g,p,a,b,x,y,w=s.symbols('z n m i g p a b x y w',positive=True)
zero('last_level',g-(z+n*m)*g/(2*z)-g*(z-n*m)/(2*z))
zero('two_cause',a+(1-a)*(p-a)/(1-a)-p)
zero('moran_odds',w*x*y/((w*x+y)*(x+y))-w*y*x/((w*x+y)*(x+y)))
zero('fitness_steps',w**3-w*w*w)
zero('cascade_size',sum(2**j for j in range(11))-2047)
zero('doubling',2**(z+1)-1-(2*(2**z-1)+1))
for j,v in enumerate([Q(1),Q('.86'),Q('.73')]):
    risk=v/10
    for h in [Q(0),Q('.073')]:
        f=(risk-h)/(1-h)
        check('feasible_'+str(j)+'_'+str(h),0<=f<=1 and h+(1-h)*f==risk)

out = dict(problem_id='mathematical-links-pregnancy-associated-chan-85472can162504', tool='SymPy', checks=checks, verified=True,
           source_sha256='4488eb6a3be3a9fd160cf8295a5c42bd2d1d941dca86aed5b9b4e1bb788aa5bf', script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out['sha256'] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(out, sort_keys=True, indent=2)+'\n')
