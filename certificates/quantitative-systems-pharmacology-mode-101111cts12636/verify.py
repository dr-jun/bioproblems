"""Exact checks. PMC6662387, CTS-12-343-s001.docx, supplementary equations (1)–(9), especially (5),(7). https://pmc.ncbi.nlm.nih.gov/articles/PMC6662387/"""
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

a,b,E,M,U,V,i,j,g,r,q,D,t,z,k,h,y,p=s.symbols("a b E M U V i j g r q D t z k h y p",positive=True)
x=a*(1-q); w=b*q
dE=D+g*E-i*E+j*U-x*E+w*M
dU=i*E-j*U
dM=r*M-i*M+j*V+x*M-w*M
dV=i*M-j*V
res=dE+dU+dM+dV-D-g*E-r*M
check("published conversion leak",res-x*(M-E))
check("zero-memory invariant",dM.subs({M:0,V:0}))
check("corrected conversion",res-x*M+x*E)
check("positive new memory",(dM-x*M+x*E).subs({M:0,V:0})-x*E)
check("frozen exchange zero mode",s.Matrix([[-x,w],[x,-w]]).det())
check("frozen exchange decay",s.Matrix([[-x,w],[x,-w]]).charpoly(z).as_expr().subs(s.Symbol("z"),z)-z*(z+x+w))
B=p*s.exp(g*t-k*s.Function('I')(t))
check("cumulative activation exposure",s.diff(B,t)/B-g+k*s.diff(s.Function('I')(t),t))
check("constant signal convolution",s.limit((s.exp(-h*t)-s.exp(-y*t))/(y-h),y,h)-t*s.exp(-h*t))

payload = dict(problem_id="quantitative-systems-pharmacology-mode-101111cts12636", tool="SymPy", checks=checks,
               source_sha256="adc46b2e92e90e5e4a0787a93835992c03de33c20f5e3515626b9830d31fa7c1", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
