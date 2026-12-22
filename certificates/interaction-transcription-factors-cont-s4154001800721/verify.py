"""Exact checks. PMC6127332, Table/model equations for WUS–HAM and CLV3, Methods diffusion, Figs. 1–4. https://pmc.ncbi.nlm.nih.gov/articles/PMC6127332/"""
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

w,v,h,j,k,q,r,g,d,t,x,y=s.symbols('w v h j k q r g d t x y',positive=True)
C=lambda w,h:k*w/(1+k*w+q*r*h*w)
f=q*r*w*v*(j-h)+w-v
check("monomer gradient reversal",(C(w,h)-C(v,j))*(1+k*w+q*r*h*w)*(1+k*v+q*r*j*v)-k*f)
check("signal elasticity",C(w,h).diff(w)-k/(1+k*w+q*r*h*w)**2)
check("repression",C(w,h).diff(h)+k*q*r*w*w/(1+k*w+q*r*h*w)**2)
check("dimer saturation",s.limit(C(w,h),w,s.oo)-k/(k+q*r*h))
check("mass action",((g+d)*r*h*w-t*h*w).subs(r,t/(g+d)))
check("sign reversal example",f.subs({w:1,v:2,j:2,h:1,q:1,r:1})-1)
check("no HAM reversal lost",f.subs({w:1,v:2,j:0,h:0})+1)
check("printed diffusion imbalance",(d*y-x)+(d*x-y)-(d-1)*(x+y))
check("repaired exchange",d*(y-x)+d*(x-y))
check("repaired dissipation",x*d*(y-x)+y*d*(x-y)+d*(y-x)**2)
check("local steady source map",s.cancel(g*w+d*h*w+0-(g+d*h)*w))

payload = dict(problem_id="interaction-transcription-factors-cont-s4154001800721", tool="SymPy", checks=checks,
               source_sha256="df0fd5a417f45d0b5a43f65ca33de6404448786d3e3f4c2b0d0ddfaf5e7dd06a", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
