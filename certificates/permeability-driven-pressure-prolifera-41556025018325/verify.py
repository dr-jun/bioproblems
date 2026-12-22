# PMC12807866 · Methods, morphological features, Fig. 2, Supplementary Information (21), pp. 4–5
# https://pmc-oa-opendata.s3.amazonaws.com/PMC12807866.1/PMC12807866.1.xml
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

v,a,k,r,t,u,b=s.symbols('v a k r t u b',positive=True)
def old(v,a):return 36*s.pi*v/a**3
def iso(v,a):return 36*s.pi*v**2/a**3
eq('printed squared scaling',old(v*k**3,a*k**2)/old(v,a),1/k**3)
eq('repaired invariant',iso(v*k**3,a*k**2),iso(v,a))
eq('ball',iso(4*s.pi*r**3/3,4*s.pi*r**2),1)
eq('occupancy invariant',v*k**3/(a*k**3),v/a)
eq('replication law',iso(2*v,2*a),iso(v,a)/2)
for intercept in ['.0055','.055']:
    f=lambda x:2*(R('.68')*R(x)-R(intercept))
    z=f('.30')/f('.14')
    eq(intercept+' common factor',z,(R('.68')*R('.30')-R(intercept))/(R('.68')*R('.14')-R(intercept)))
    test('nominal ratio '+intercept,abs(z-R('2.9'))>R('.6'),z)
    lo,hi=f('.28')/f('.16'),f('.32')/f('.12')
    test('interval '+intercept,lo<z<hi,(lo,hi))
    test('overlap with stated experimental range '+intercept,bool(hi>=R('3.4'))==(intercept=='.055'))
eq('literal extrapolation',2*(R('.68')*v-R('.0055')),R('1.36')*v-R('.011'))
eq('target time constant',s.diff(u+(v-u)*s.exp(-t/b),t)*b,u-(u+(v-u)*s.exp(-t/b)))
eq('radius conversion',s.diff(s.sqrt(v/s.pi),v),1/(2*s.sqrt(s.pi*v)))

payload=dict(problem_id='permeability-driven-pressure-prolifera-41556025018325', tool='SymPy', verified=True,
             source_sha256='e627a3d0a9890f9a753e452c3c8a454e9b1e55ebe1c6b3f5bdf8f70fe1a6be16',checks=checks)
payload['sha256']=hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload,indent=2)+'\n')
