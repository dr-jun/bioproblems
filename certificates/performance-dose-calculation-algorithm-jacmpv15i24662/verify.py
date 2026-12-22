"""Reproducible checks for PMC5875463 · Eq. (1), Tables 1–2, Figs. 1–5."""
import hashlib
import json
from pathlib import Path
import sympy as s
Q = s.Rational
checks = {}


def check(name, predicate, value=True):
    if not bool(predicate) or name in checks:
        raise ValueError(name)
    checks[name] = str(value)


def zero(name, expression):
    check(name, s.simplify(expression) == 0, 0)


v,a,b,z=s.symbols('v a b z',positive=True)
ci=v**2/(a*b)
zero('invariance',(z*v)**2/((z*a)*(z*b))-ci)
zero('upper gap',1-ci-((a-v)*b+v*(b-v))/(a*b))
zero('fixed coverage',ci.subs(v,a)-a/b)
zero('fixed purity',ci.subs(v,b)-b/a)
size=[42,151,256,1004]
ga3=[989,955,994,996]
ga2=[926,836,944,952]
check('strict GAI decrease',all(y<x for x,y in zip(ga3,ga2)))
check('GAI extrema',[min(ga3),max(ga3),min(ga2),max(ga2)]==[955,996,836,952])
for tag,vals in [('GA3',ga3),('GA2',ga2)]:
    check('smallest pass rate '+tag,size[vals.index(min(vals))]==151)
for tag,vals in [('D95',[-40,-111,-36,-18]),('D50',[-73,-119,-44,-18]),('CI',[3,13,5,1])]:
    check('maximal magnitude '+tag,size[list(map(abs,vals)).index(max(map(abs,vals)))]==151)
check('D5 differs',max([102,94,16,2])==102)
for tag,m,M in [('D2cm',8,65),('D95',50,183),('D50',39,191),('D5',14,80),('V30',3,16),('CI',3,25)]:
    check(tag+' upper vs mean',m<M)
for tag,a,b in [('D2cm',8,112),('D95',50,205),('D50',39,253),('D5',14,189),('V30',3,12),('cord',1,4),('CI',3,16)]:
    check(tag+' mean AAA < PBC',a<b)
# Positive examples matching all three D50 summary statistics; adverse pairing remains possible.
X=[2,191]+[Q(390-2-191,8)]*8
Y=[583,78]+[Q(2530-583-78,8)]*8
check('AAA summaries',(min(X),max(X),sum(X))==(2,191,390))
check('PBC summaries',(min(Y),max(Y),sum(Y))==(78,583,2530))
check('opposing pair',X[1]>Y[1] and all(x<y for x,y in zip(sorted(X),sorted(Y))))


payload = dict(problem_id='performance-dose-calculation-algorithm-jacmpv15i24662', source_xml_sha256='6517ee0e6cfe7766c0caf5785755af720082b6d4a6217ced4510b4d31e2ecd6b',
               tool="SymPy", checks=checks, verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n")
