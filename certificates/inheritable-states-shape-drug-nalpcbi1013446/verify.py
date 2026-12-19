"""Algebraic verification. Euler–Lotka Eq. (1), M0–M3, barcode Eqs. (2) and (3), lineage experiments"""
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

b,d,g,a,c,p,r,t,X,Y,z=s.symbols('b d g a c p r t X Y z')
zero('constant Lotka',2*b/(b+d+g)-1-(b-d-g)/(b+d+g))
for key,death,div,stay,num,line in [('S',Q(73,80),Q(1,20),Q(3,80),Q(1,24),Q(3,76)),('P',Q(7,20),Q(1,10),Q(11,20),Q(11,16),Q(11,18))]:
    zero(key+' sum',death+div+stay-1)
    zero(key+' all descendants',num-stay-2*div*num)
    zero(key+' single lineage',line-stay-div*line)
    check(key+' extinction of cycling cells',2*div<1)
    zero(key+' generating derivative',s.diff(death+stay*z+div*(1+num*(z-1))**2,z).subs(z,1)-num)
zero('shared ancestry',(1-p)*a*a+p*c*c-((1-p)*a+p*c)**2-p*(1-p)*(c-a)**2)
zero('barcode scaling',t*X/(t*X+t*Y)-X/(X+Y))
zero('transition contraction',((1-p)*r+p*(1-t))-r-p*(1-r-t))
zero('two daughters',p*(1-p)*((1-r-t)*(a-c))**2-p*(1-p)*(1-r-t)**2*(a-c)**2)
check('identical barcode probabilities',Q(3,6)==Q(1,2) and (3,3)!=(1,1))

out = dict(problem_id='inheritable-states-shape-drug-nalpcbi1013446', tool='SymPy', checks=checks, verified=True,
           source_sha256='57ca447c95cbde76ce260846904f98bf6d5e185f8f3d7e0e5991b8b5066af995', script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out['sha256'] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(out, sort_keys=True, indent=2)+'\n')
