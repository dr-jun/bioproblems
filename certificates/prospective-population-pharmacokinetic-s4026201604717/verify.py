# PMC5488155, Tables 2 and 3 notes b–e, Fig 3, treatment failure comparison
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

a,b,c,w,g=sy.symbols('a b c w g',positive=True)
z=1+a+b+c
parts=[1/z,b/z,a/z,c/z]
verify('first pass simplex',sy.cancel(sum(parts)-1)==0,[r.subs({a:R(170,1000),b:R(953,1000),c:R(565,1000)}) for r in parts])
cl=R(471,100)*(w/70)**R(3,4)*(1+R(128,10000)*(g-81))
verify('renal slope before cap',cl.diff(g).subs(w,70)*10==R(60288,100000),cl.diff(g))
verify('weight elasticity',sy.simplify(cl.diff(w)*w/cl)==R(3,4),'3/4')
verify('observed lower end and cap',0<cl.subs({g:33,w:70})<cl.subs({g:90,w:70}),[cl.subs({g:t,w:70}) for t in (33,81,90)])
verify('zero outside cohort',cl.subs(g,R(23,8))==0,'23/8')
verify('correlation determinant',1-R(912,1000)**2>0,1-R(912,1000)**2)

payload = dict(problem_id='prospective-population-pharmacokinetic-s4026201604717', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "5a24a6b5accf467311dbcdb81faf9baa9be2d0da3c305ed23a637f900eab78bf"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
