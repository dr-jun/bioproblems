"""Exact checks. arXiv:1901.07016, nondimensional Atri system, analysis of 3D model, matrices M₁ and M₂, Hill tension, Appendix Table 1. https://arxiv.org/abs/1901.07016"""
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

a,b,j,k,l,u,w,c,t=s.symbols("a b j k l u w c t",real=True)
M=s.Matrix([[a,l,j],[t,-1,0],[k,0,-1]])
D=-a-l*t-j*k
check("full characteristic",(w*s.eye(3)-M).det()-(1+w)*(w*w+(1-a)*w+D))
check("effective plane",(w*s.eye(2)-s.Matrix([[a,1],[l*t+j*k,-1]])).det()-w*w-(1-a)*w-D)
check("missing product",(-a-l*t)-D-j*k)
B=s.Rational(111,1000)
K=s.Rational(1,7)
A=s.Rational(40,7)
T=10*c/(1+10*c)
H=1/(1+c*c)
J=u*(B+c)/(1+c)
F=H*J-A*c/(K+c)+l*T
aa=H*J.diff(c)-A*K/(K+c)**2
det=-aa-l*T.diff(c)-J*H.diff(c)
check("fold condition",F.diff(c)+det)
U=(1+c*c)*(1+c)**2/(1-B)*(1+A*K/(K+c)**2)
L=(A*c/(K+c)-H*J.subs(u,U))/T
check("trace curve",aa.subs(u,U)-1)
check("steady-state curve",F.subs({l:L,u:U}))
pt={c:1,u:s.Rational(13000,889),l:s.Rational(36707,35560)}
check("admissible equilibrium",F.subs(pt))
check("trace zero",aa.subs(pt)-1)
check("positive true determinant",det.subs(pt)-s.Rational(29105,9779))
check("negative printed determinant",(-aa-l*T.diff(c)).subs(pt)+1+s.Rational(36707,35560)*10/121)
check("nonzero crossing",int((aa.diff(c).subs(pt))==0))
check("fixed relaxation mode",((w*s.eye(3)-M).det()).subs(w,-1))

payload = dict(problem_id="simple-mechanochemical-model-calcium-190107016", tool="SymPy", checks=checks,
               source_sha256="816b88b530152f59c1d7d100edc303941284cb5afe6682208805c21204b78ed3", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
