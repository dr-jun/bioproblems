# PMC8169959 · Fig. 1D and Methods, apparent permeability · https://pmc.ncbi.nlm.nih.gov/articles/PMC8169959/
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

a,q,i,j,t,p,k,l=s.symbols('a q i j t p k l',positive=True)
P=lambda q,i,j,a:j*q/(i*a)
check('inverse',P(q,i,p*i*a/q,a),p)
check('calibration',P(q,k*i,k*j,a),P(q,i,j,a))
check('nonidentification',P(q,i,j,a),P(q*k,i,j/k,a))
check('serial decomposition',1/(1/(p/t)+1/(p/(1-t))),p)
check('case 1',1/(1/R(2)+1/R(2)),1)
check('case 2',1/(1/R(4)+1/R(4,3)),1)
check('fraction bound',P(q,i,j,a)*a/q,j/i)
check('flow weighting',(q*i*p+k*j*l)/(q*i+k*j)-(p+l)/2,(q*i-k*j)*(p-l)/(2*(q*i+k*j)))

payload = dict(problem_id='colorectal-cancer-chip-model-isci2021102509', tool='SymPy', verified=True,
               source_sha256='9b03bd03f2db8ae1ff161b827018c2cc6a8fecbcdd5e5f82fe3ce0269a588a18', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
