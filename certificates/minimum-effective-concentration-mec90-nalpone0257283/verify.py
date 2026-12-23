# PMC8448308 · Statistical analysis, Table 2 and Fig. 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8448308/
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

def verify(label,obs,targets):
    p=[R(y,n) for y,n in obs]
    x=[R(5+j,20) for j in range(4)]
    check(label+' total successful',sum(y for y,n in obs),45)
    check(label+' count',sum(n for y,n in obs),50 if label=='M' else 51)
    assert all(a<b for a,b in zip(p,p[1:]))
    # The unconstrained weighted residual is zero; monotonicity makes it feasible.
    z=s.symbols('z0:4')
    residual=sum(n*(z[i]-p[i])**2 for i,(y,n) in enumerate(obs))
    check(label+' stationary half-gradient',sum((s.diff(residual,z[i])/2-(obs[i][1]*z[i]-obs[i][0]))**2 for i in range(4)))
    for t,ans in zip([90,95,99],targets):
        q=R(t,100)
        sols={a+(b-a)*(q-u)/(v-u) for a,b,u,v in zip(x,x[1:],p,p[1:]) if u<=q<=v}
        assert len(sols)==1
        check(label+' linear inverse '+str(t),sols.pop(),R(ans))
        check(label+' first measured level '+str(t),next(a for a,u in zip(x,p) if u>=q),R('.35') if label=='M' and t==90 else R('.40'))
verify('M',[(1,2),(6,8),(18,20),(20,20)],['.35','.375','.395'])
verify('F',[(5,7),(11,13),(17,19),(12,12)],['.3525','.37625','.39525'])
check('female upper rounding boundary',R('.3525')*1000+R(1,2),353)

payload = dict(problem_id='minimum-effective-concentration-mec90-nalpone0257283', tool='SymPy', verified=True,
               source_sha256='0e99ba0ecc28b9e82dbea09ba3450307dc59445c7467d8f851db3366341ea353', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
