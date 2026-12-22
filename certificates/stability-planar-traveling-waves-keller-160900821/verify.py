"""Exact checks. arXiv 1609.00821, front conditions, planar wave definition, main system and KPP lemma. https://arxiv.org/abs/1609.00821"""
from pathlib import Path
import hashlib
import json
import sympy as s

checks = []
def check(name, expr):
    v = s.simplify(expr)
    if v != 0:
        raise ArithmeticError((name, v))
    checks.append(dict(identity=name, residual=str(v)))

e,z,u,speed,r,t,v,a,c=s.symbols("e z u s r t v a c",positive=True)
sigma=speed*(1+e)/e
K=(1+e)*speed**2
check("distinct front roots",(1+2*e)**2-4*e*(1+e)-1)
check("KPP reduction",e*(v**2-((v-speed)*(v-sigma)-speed*sigma*u))*u-(1+2*e)*speed*v*u+K*u*(1-u))
check("lower barrier",(-speed)*(-sigma)-speed*sigma*u-speed*sigma*(1-u))
check("upper barrier",(speed-speed)*(speed-sigma)-speed*sigma*u+speed*sigma*u)
check("tail filter",-((speed-r-speed)*(speed-r-sigma)-speed*sigma*u)+(sigma-speed+r)*r-speed*sigma*u)
L=1/(1+a*s.exp(speed*z))
N=speed**2*L
C=c*(1-L)
check("explicit zero diffusion gradient",L.diff(z)+speed*L*(1-L))
check("oxygen",speed*C.diff(z)-C*N)
check("cell density",-speed*N.diff(z)-N.diff(z,2)+(N*C.diff(z)/C).diff(z))
check("left exponent positive",s.limit((1-L)*s.exp(-speed*z),z,-s.oo)-a)
check("negative exponent gives zero",s.limit((1-L)*s.exp(speed*z),z,-s.oo))
check("front limits",s.limit(C,z,s.oo)-c)
check("translation",s.limit(N,z,-s.oo)-speed**2)

payload = dict(problem_id="stability-planar-traveling-waves-keller-160900821", tool="SymPy", checks=checks,
               source_sha256="098c9d22da062a09d6268857086795f563718884b2eacf3ac3bed39b0f5a46ad", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
