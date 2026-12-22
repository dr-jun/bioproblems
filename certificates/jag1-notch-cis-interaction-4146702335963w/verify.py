"""Independent mathematical checks. PMC9867774, Methods, cell interaction model and Eqs. (1)–(6), delayed Dll1 and Ptf1a variants."""
import hashlib
import json
from pathlib import Path
import sympy as s
from sympy import Rational as Q

checks = []
def check(label, condition):
    if not bool(condition):
        raise ArithmeticError(label)
    checks.append(dict(name=label, ok=True))

def same(label, lhs, rhs):
    check(label, s.simplify(lhs-rhs) == 0)

N,D,J,K,a,b=s.symbols('N D J K a b',positive=True)
B=N+D+K
X=(B-s.sqrt(B**2-4*N*D))/2
same('mass balance',K*X,(N-X)*(D-X))
same('error from linearization',X-N*D/B,X**2/B)
same('tight binding comparable concentrations',s.limit(X.subs(D,N),K,0,dir='+'),N)
same('asymptotic excess receptor',s.limit(X,N,s.oo),D)
same('asymptotic relative small complex error',s.limit(X/B,N,s.oo),0)
F=lambda d:N*d/(N+d)
same('asymmetry factor',F(D)-F(J),N**2*(D-J)/((N+D)*(N+J)))
same('equal totals and different affinity-independent contributions',F(N),N/2)
same('sign of cis dose curvature',s.diff(F(D),D,2),-2*N**2/(N+D)**3)
same('two-ligand gap',F(D)+F(J)-F(D+J),D*J*N*(D+J+2*N)/((D+N)*(J+N)*(D+J+N)))

report = dict(problem_id="jag1-notch-cis-interaction-4146702335963w", tool="sympy-"+s.__version__, verified=True,
              source_sha256="6394e7b8e5044f912ec8b556830c16c7d75c7eb936c0ab43086545c5e6eacdea", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
