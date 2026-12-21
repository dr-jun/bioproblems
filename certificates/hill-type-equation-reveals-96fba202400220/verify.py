# PMC12312522 · Eqs. 1–18, 21–36 and MDM2 example · https://pmc.ncbi.nlm.nih.gov/articles/PMC12312522/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, expected=0):
    difference = s.factor(value - expected)
    if difference != 0:
        raise AssertionError((name, difference))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

a,b,T,h,u,v,z,t=s.symbols("alpha mu T Delta m0 p0 drive t",positive=True)
M=z+(u-z)*s.exp(-a*t)
P=z+(v-z)*s.exp(-b*t)+b*(u-z)*(s.exp(-a*t)-s.exp(-b*t))/(b-a)
check('m transfer',s.diff(M,t),a*(z-M))
check('p transfer',s.diff(P,t),b*(M-P))
check('resonant limit',s.limit(P,b,a),z+(v-z+a*t*(u-z))*s.exp(-a*t))
check('initial m',M.subs(t,0),u)
check('initial protein',P.subs(t,0),v)
l=s.log(2)
rise=s.expand(P.subs({a:l,b:2*l,u:R(1,3),v:R(7,15),z:1}))
fall=s.expand(P.subs({a:l,b:2*l,u:R(2,3),v:R(8,15),z:0}))
for j,(f,x0,x1,xp) in enumerate([(rise,R(7,15),R(8,15),R(4,9)),(fall,R(8,15),R(7,15),R(5,9))]):
    check('start '+str(j),f.subs(t,0),x0)
    check('switch '+str(j),f.subs(t,1),x1)
    tp=s.log(R(6,5))/l
    check('extremum '+str(j),s.simplify(f.subs(t,tp)),xp)
    check('stationary '+str(j),s.simplify(f.diff(t).subs(t,tp)))
check('cycle mean increment',s.integrate(rise+fall,(t,0,1))/2,R(1,2))
check('first pulse decay derivative',s.simplify(P.subs({a:l,b:2*l,u:0,v:0,z:1}).diff(t).subs(t,1)),l/2)

payload = dict(problem_id='hill-type-equation-reveals-96fba202400220', tool='SymPy', verified=True,
               source_sha256='0f257d685ecf1c7e9be1df8f1081c025df11d99fcb45bc8f8bf65a9b1d75762d', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
