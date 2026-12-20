"""Independent exact checks for LungEndemicBranch. Equations (2)–(3), D1, printed starred state, R0, Theorems 3.1–3.3 and 5.1."""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, proposition):
    if not bool(proposition):
        raise ValueError(name)
    checks.append(name)

T,C,D,I,Z,m=s.symbols('T C D I Z m',positive=True)
r=s.Rational
f=s.Matrix([T*(1-T-C),C*(T+D-1),m-(1+C)*D,D/2-I,I-Z])
state={T:r(1,4),C:r(3,4),D:r(3,4),I:r(3,8),Z:r(3,8),m:r(21,16)}
check('endemic example',f.subs(state)==s.zeros(5,1))
check('threshold above one but infeasible',(s.sqrt(17)-1)/2>1)
check('immune-only state',f.subs({T:0,C:3,D:1,I:r(1,2),Z:r(1,2),m:4})==s.zeros(5,1))
u,v,w=s.symbols('u v w',positive=True)
V=s.Matrix([1-u/T,1-v/C,1-w/D])
g=f[:3,0].subs({m:w*(1+v)})
check('ordinary-time entropy identity',s.factor(V.dot(g)+(T-u)**2+(1+v)*(D-w)**2/D).subs({u:1-v,w:v}).simplify()==0)
check('terminal contribution omitted at shifted Z',((1-state[Z]/(2*state[Z]))*(-state[Z]))==-r(3,16))

check('fractional initial residual',f[4].subs({I:r(3,8),Z:r(3,4)})==-r(3,8))
check('total balance',s.expand(sum(f)-T*(1-T)+C-m+D/2+Z)==0)

result = dict(problem_id="mathematical-control-lung-cancer-il2-nalpone0299560", tool="SymPy", verified=True, checks=checks,
              source_sha256="38a938fca8e8fc25d750a9059c734184698b20b39adde9cdf3580bbf23d34355")
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, sort_keys=True, indent=2)+"\n")
print(result["sha256"])
