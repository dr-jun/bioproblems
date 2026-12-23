# PMC9618213 · Methods ICUR, Results Table 2, Figs 2–4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9618213/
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

def asint(x):
    return int(bool(x))

for name,q,c,delta,icers in [
    ('3%',(1286,1230,1092),(7714,3217,2781),(56,138,194),(8030,316,2543)),
    ('0%',(1925,1831,1599),(10748,3329,2875),(94,233,326),(7893,196,2415))]:
    for i,(a,b) in enumerate([(0,1),(1,2),(0,2)]):
        cost=c[a]-c[b]
        eff=R(q[a]-q[b],100)
        check(name+' pair delta '+str(i),eff-R(delta[i],100),-R(1,100) if name=='0%' and i==1 else 0)
        check(name+' literal rounded ICUR '+str(i),s.floor(cost/eff+R(1,2)),icers[i])
        check(name+' pair threshold robust '+str(i),asint((cost+1)<476*(eff-R('.01'))),asint(i==1))
    t12=R(100*(c[0]-c[1]),q[0]-q[1])
    t23=R(100*(c[1]-c[2]),q[1]-q[2])
    check(name+' switch order',asint(t23<476<t12),1)
    for k in [476,952,2856]:
        m=[k*R(j,100)-i for i,j in zip(c,q)]
        check(name+' best '+str(k),m.index(max(m)),1)
check('zero discount rounding contradiction',asint(R('195.5')*R('2.325')>R('454.5')),1)

payload = dict(problem_id='cost-utility-caspofungin-fluconazole-12913022086623', tool='SymPy', verified=True,
               source_sha256='b7904f65bfdb238e5632412214213c39a3ca5774a1219a92f68403f8a7179709', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
