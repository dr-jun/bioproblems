# PMC7451992 · Eqs. (1)–(14), capillary filtration and hypertrophy parameters, dapagliflozin simulations
# https://pmc-oa-opendata.s3.amazonaws.com/PMC7451992.1/PMC7451992.1.xml
import hashlib, json
from pathlib import Path
import sympy as s
R=s.Rational
checks=[]
def eq(label,lhs,rhs=0):
    if s.simplify(lhs-rhs) != 0:
        raise AssertionError((label,lhs,rhs))
    checks.append(dict(name=label,ok=True,value=str(lhs)))
def test(label,prop,value=True):
    if not prop:
        raise AssertionError(label)
    checks.append(dict(name=label,ok=True,value=str(value)))

V,t,k,D,h,u,v,z=s.symbols('V t k D h u v z',positive=True)
lo=199*s.exp(-R('1.55')*(V-12))+R('.079')
hi=R('.01')*s.exp(V/4)+R('.72')
l=lo.subs(V,15);r=hi.subs(V,15)
eq('lower printed at 12',lo.subs(V,12),R('199.079'))
test('left limit',R('1.97')<l<2,l.evalf(18))
test('right value',1<r<R('1.2'),r.evalf(18))
test('slope signs',s.diff(lo,V).is_negative and s.diff(hi,V).is_positive)
eq('constant pressure matching',hi.subs(V,15)-(lo-l+r).subs(V,15))
# A monotone C1 continuation preserving both right value and right slope.
w=s.diff(hi,V).subs(V,15)
fixed=r+w/R('1.55')*(1-s.exp(-R('1.55')*(V-15)))
eq('matched pressure',fixed.subs(V,15),r)
eq('matched derivative',s.diff(fixed,V).subs(V,15),w)
test('strict rise',s.diff(fixed,V).is_positive)
test('predicted filtration jump',R('6.67')*(l-r)>5,(R('6.67')*(l-r)).evalf(15))
phi=k*(h-u-v)
eq('fall criterion',phi-k*((h-z)-(u-t)-v),k*(z-t))
y=D-(D-u)*s.exp(-k*h*t/D)
eq('upper relaxation',s.diff(y,t),k*h*(D-y)/D)
eq('starts at u',y.subs(t,0),u)
eq('limit at cap',s.limit(y,t,s.oo),D)
eq('protein pressure secant',(R('1.629')*u+R('.2935')*u**2-R('1.629')*v-R('.2935')*v**2)/(u-v),R('1.629')+R('.2935')*(u+v))

payload=dict(problem_id='cardiac-renal-function-interactions-nalpcbi1008074', tool='SymPy', verified=True,
             source_sha256='8a03cf74a84af2b459c6388d9a02a4b057481c12e2c51100f361b25a3a3567e5',checks=checks)
payload['sha256']=hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload,indent=2)+'\n')
