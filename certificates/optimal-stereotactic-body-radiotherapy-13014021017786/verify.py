# PMC8058965, Calculated values, Table 1, Fig 1a, recommendations for 3–5 fractions
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

D,n=sy.symbols('D n',positive=True)
bed=D*(1+D/(10*n))
for N in [3,4,5]:
    for L in (R(444,5),100):
        root=sy.sqrt(25*N**2+10*N*L)-5*N
        verify('positive class threshold',root>0 and sy.simplify(bed.subs({D:root,n:N})-L)==0,(N,L,root))
verify('published example',bed.subs({D:42,n:3})==R(504,5),'42/3')
verify('fixed total',sy.simplify(bed-bed.subs(n,n+1)-D**2/(10*n*(n+1)))==0,'strict decrease')
weights=[R(x,602) for x in (259,163,180)]
for j,rates in enumerate([[814,677,500],[649,395,287],[541,333,240],[464,280,111]]):
    bands=[(w*R(x,1000),w*R(x,1000)+1-w) for w,x in zip(weights,rates)]
    verify('illustrative completions, not event counts',max(a for a,b in bands)<min(b for a,b in bands),bands)

payload = dict(problem_id='optimal-stereotactic-body-radiotherapy-13014021017786', verified=True, tool='SymPy', checks=[])
payload["checks"].extend(checks)
payload["source_sha256"] = "6bf203eb55df3f29de631da8d7edb91c998739dbf765a311c903ad883d699cac"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
