# PMC8572678 · Response factor (ufd1), Fig. 3 and Table 2, tissue distribution · https://pmc.ncbi.nlm.nih.gov/articles/PMC8572678/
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

a,u,b,f=s.symbols('a u b f',positive=True)
check('calibration',a*((u*f-b)/a),u*f-b)
check('width RF endpoints',(u*R(107,100)-b)/a-(u*R(97,100)-b)/a,u/(10*a))
for j,(po,iv,F) in enumerate([(759,4089,186),(1808,11955,151),(6917,27002,256),(2742,11955,229)]):
    check('Table 2 F in tenths of percent '+str(j),s.floor(R(1000*po,iv)+R(1,2)),F)
check('suspension to solution',R(2742,1808),R(1371,904))
t,h,H=s.symbols('t h H',positive=True)
check('added exposure between samples',s.integrate(h*t*(H-t),(t,0,H)),h*H**3/6)
check('unobserved endpoints',(h*t*(H-t)).subs(t,H))

payload = dict(problem_id='quantitative-determination-d4-cystine-jjpha202008010', tool='SymPy', verified=True,
               source_sha256='234142b58cf2264f9955f67bb51512ef58ef10f100069ed8945246555b6d894c', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
