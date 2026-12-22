# PMC9289454 · Final population model, displayed V/F and CL/F, Tables 3–4 and Fig. 5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9289454/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, target=0):
    if s.simplify(value-target) != 0:
        raise AssertionError((name,value,target))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

x,y,z=s.symbols('x y z',positive=True)
q=x**-22*y**-35*z**-22
for var,n in [(x,22),(y,35),(z,22)]:
    check('log clearance elasticity '+str(var),s.diff(q,var)*var/q/100,-R(n,100))
check('age PTH exchange',q.xreplace({x:2*x,z:z/2}),q)
lo=[R(24,54),R(40,94),R(934,15684)];hi=[R(84,54),R(177,94),R(68727,15684)]
rows=[(1,1,1),(lo[0],1,1),(1,lo[1],1),(1,1,lo[2]),(*lo[:2],1),(1,*lo[1:]),(lo[0],1,lo[2]),(hi[0],1,1),(1,hi[1],1),(1,1,hi[2]),tuple(lo),tuple(hi)]
for j,row in enumerate(rows):
    M=q.subs(dict(zip([x,y,z],row)))
    floor=s.integer_nthroot(int(1000**100/M),100)[0]
    check(f'fixed-input AUC per mille lower {j} {floor}',int(bool(floor**100*M<=1000**100<(floor+1)**100*M)),1)

payload = dict(problem_id='population-pharmacokinetic-modelling-n-147dddts362607', tool='SymPy', verified=True,
               source_sha256='14b079623439323dfdcfbaf62e881249a5ac79e4acf63917b82d9cb50ee732cd', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
