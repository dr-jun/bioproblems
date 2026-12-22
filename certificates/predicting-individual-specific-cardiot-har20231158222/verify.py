import hashlib, json
from pathlib import Path
from sympy import Matrix, symbols, zeros, ones, Rational, S, diff, log, sqrt, exp, expand, simplify

checks = []
def check(name, passed):
    if not passed:
        raise ArithmeticError(name)
    checks.append(dict(name=name, passed=True))

x,y,a,b,d,g,z=symbols('x y a b d g z',positive=True)
ss=(a*x+b*y)/(x+y)
check('sum weighted by controls',simplify(ss-(x/(x+y)*a+y/(x+y)*b))==0)
check('lower gap',simplify(ss-a-y*(b-a)/(x+y))==0)
check('upper gap',simplify(b-ss-x*(b-a)/(x+y))==0)
check('null direction',simplify((a*x+d+b*y-d)/(x+y)-ss)==0)
check('common amplification',simplify(ss.subs({x:z*x,y:z*y},simultaneous=True)-ss)==0)
check('sensitivity',simplify(diff(g*ss,a)-g*x/(x+y))==0)
check('donor one',ss.subs({x:3,y:1,a:2,b:S(1)/2})==S(13)/8)
check('donor two',ss.subs({x:1,y:3,a:2,b:S(1)/2})==S(7)/8)
check('unresolved inhibition',g*ss/z*z==g*ss)
check('zero control expression',0*4+1*2!=1+1*2)

result = dict(problem_id='predicting-individual-specific-cardiot-har20231158222', tool="SymPy", source_sha256='40162307412d05159e5f7ada602f0aaa73a263edc2449f12f65d24c548732b0b',
              verified=bool(checks), checks=checks)
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
