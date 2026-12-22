# PMC9138677 · Methods (1), CI and DRI classification, Figs. 6–7 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9138677/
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

T,T0,H,X,Y,u,v=s.symbols('T T0 H X Y u v',positive=True)
h=(T-T0)/(H-T0)
ci=h+Y/X
check('Eq1 isolate drug',X*(ci-h),Y)
check('affine unit invariance',(u*T+v-u*T0-v)/(u*H+v-u*T0-v),h)
check('positive dose reduction',1/(ci-h),X/Y)
check('thermal sensitivity',s.diff(h,T),1/(H-T0))
check('parallel baseline sensitivity',s.diff(h,T0),(T-H)/(H-T0)**2)
check('strict diagonal overlap',R(1,2)+R(7,10),R(6,5))
check('DRI two antagonistic',R(4,5)+R(1,2),R(13,10))
check('DRI two synergistic',R(1,5)+R(1,2),R(7,10))

payload = dict(problem_id='hyperthermia-enhances-efficacy-chemoth-90biom12050651', tool='SymPy', verified=True,
               source_sha256='227b624be396ba5232cb0be477b611adeedf3c98d99555cb8145352f120eb292', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
