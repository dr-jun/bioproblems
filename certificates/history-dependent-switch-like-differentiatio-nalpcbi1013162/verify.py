"""Exact checks. PMC12176289, reduced model (1)–(3), Figs. 3–4, Methods. https://pmc.ncbi.nlm.nih.gov/articles/PMC12176289/"""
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

x,F,C=s.symbols('x F C')
K=s.Rational(27,20)
H=10*x**3/(K**3+x**3)
U=C+F+H-(4+C/2)*x
B=(4*x-F-H)/(1-x/2)
L=H.diff(x)
check("fold identity",U.subs(C,B))
check("curvature",H.diff(x,2)-60*K**3*x*(K**3-2*x**3)/(K**3+x**3)**3)
check("global damping",int(not ((L.subs(x,K/2**s.Rational(1,3)))**3<343)))
M=s.Matrix([[-1,2],[1,L-6-C/2]])
check("det",M.det()+U.diff(x))
check("trace",M.trace()-U.diff(x)+3)
for k,ff in enumerate([0,s.Rational(1,10),s.Rational(1,4)]):
    P=s.Poly(s.cancel(B.diff(x).subs(F,ff)).as_numer_denom()[0],x)
    check(f"fold count {ff}",P.count_roots(0,2)-2)
    # Explicit rational brackets, monotone H throughout.
    for j,(v,c) in enumerate([[(782728,2464),(1602959,763)],[(770962,2300),(1659957,220)],[(754203,2058),(1776593,-842)]][k]):
        l,r=s.Rational(v,10**6),s.Rational(v+1,10**6)
        check(f"fold {j} at F={ff}",P.count_roots(l,r)-1)
        vals=[(4*z-ff-H.subs(x,y))/(1-w/2) for z in (l,r) for y in (l,r) for w in (l,r)]
        check(f"threshold in [{c}/1000,{c+1}/1000] at F={ff}",int(not (min(vals)>s.Rational(c,1000) and max(vals)<s.Rational(c+1,1000))))
check("N=2 negative",int(not U.subs({x:2,F:s.Rational(1,4)})<0))
check("tail slope",int(not L.subs(x,2)<4))

payload = dict(problem_id="history-dependent-switch-like-differentiatio-nalpcbi1013162", tool="SymPy", checks=checks,
               source_sha256="f267952e154e38707dce4af975216f53fb85a2b306b40548f17604bf6ae854f3", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
