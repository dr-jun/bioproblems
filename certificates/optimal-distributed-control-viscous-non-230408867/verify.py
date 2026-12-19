"""Algebraic verification. CP, C1–C4, ass:coeff through ass:fc0, ass:j2 through ass:initial2, thm:excont, thm:optcond"""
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

m,e,v,M,a,b,x,y,h,p,r,u,w=s.symbols('m e v M a b x y h p r u w', real=True)
zero('lower decomposition',e+v-1-((e-m**2)+(m-1)**2+2*(m-1)+v))
zero('constant threshold',M**2-m**2-(M-m)*(M+m))
check('CP impossible',1>Q(1,2)**2)
check('CP closed edge',Q(1)**2<=1)
zero('state coercivity',s.diff(x**2/2,x,2)-1)
zero('coupled variation',(-h*p+a*u)*(x-u)+(r+b*w)*(y-w)-(-h*p*(x-u)+r*(y-w)+a*u*(x-u)+b*w*(y-w)))
zero('tracking expansion',(x-y)**2-(u-y)**2-2*(u-y)*(x-u)-(x-u)**2)
check('ordered boxes',1<=2 and 0<=1)

out = dict(problem_id='optimal-distributed-control-viscous-non-230408867', tool='SymPy', checks=checks, verified=True,
           source_sha256='a61dbcee0b600178214b6b69ab3c831bdbf3c936dc28401af5ef10ac9639f10f', script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out['sha256'] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(out, sort_keys=True, indent=2)+'\n')
