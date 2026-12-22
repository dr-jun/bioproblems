"""Independent mathematical checks. PMC12325628, Tables 1–2, Pearson formula, Figs. 7–8."""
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

rows=[['38', '3.86', '2437', '4.23', '5', '2415', '25.44', '1.0'], ['39', '3.54', '1060', '2.34', '17', '795', '28.30', '0.155'], ['43', '3.68', '2183', '5.26', '11', '2127', '18.51', '0.837'], ['49', '3.59', '2056', '3.26', '28', '1642', '32.48', '0.533'], ['58', '3.45', '2081', '4.18', '32', '1883', '26.86', '0.301'], ['59', '3.52', '1713', '3.63', '19', '1070', '16.40', '0.318'], ['67', '3.35', '804', '2.28', '47', '248', '6.22', '0.0256'], ['70', '3.37', '1352', '2.25', '40', '626', '17.31', '0.044'], ['78', '3.36', '1070', '2.32', '51', '303', '9.63', '0.0']]
V=s.Matrix([[Q(c) for c in row] for row in rows])
P=s.eye(9)-s.ones(9)/9
check('center projection',P*P==P and P.T==P)
y=P*V[:,7]
expected=[953576,884944,841222,-831510,924660,475331]
printed=[84,94,81,-92,95,82]
slopes=[205074391,54865,27870720,-1877865,41627,1959702]
for j in range(6):
    x=P*V[:,j+1]
    a=x.dot(x);b=y.dot(y);c=x.dot(y)
    rho=c/s.sqrt(a*b)
    err=[Q(15,1000),0,Q(15,1000),0,0,Q(15,1000)][j]
    delta=2*err/s.sqrt(a)+Q(3,1000)/s.sqrt(b)
    check('correlation '+str(j),abs(10**6*rho-expected[j])<Q(1,2))
    check('printed incompatible under rounding '+str(j),abs(rho-Q(printed[j],100))>delta+Q(1,200))
    check('slope '+str(j),abs(10**8*c/a-slopes[j])<Q(1,2))
    same('residual orthogonality '+str(j),x.dot(y-c*x/a),0)
    same('variance explained '+str(j),1-(y-c*x/a).dot(y-c*x/a)/b,rho**2)
    angle=s.acos(abs(rho))
    tail=(10*angle-Q(15,2)*s.sin(2*angle)+Q(3,2)*s.sin(4*angle)-s.sin(6*angle)/6)/(5*s.pi)
    ref=[67824,1517443,4480085,5459734,358815,195957738][j]
    check('two-sided null '+str(j),abs(10**9*tail.evalf(25)-ref)<1)

report = dict(problem_id="influence-aging-dermal-elastin-41598025143932", tool="sympy-"+s.__version__, verified=True,
              source_sha256="1bc0d908db234427396666d1949c4c1301695888ed1ca63a4c011b8a4a057914", checks=checks)
report["sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(report, indent=2)+"\n")
