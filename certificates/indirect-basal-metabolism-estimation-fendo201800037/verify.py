# PMC5818467 · Results and Discussion, optimized rhTSH formula and regression · https://pmc.ncbi.nlm.nih.gov/articles/PMC5818467/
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

z,h,q=s.symbols('z h q',positive=True)
r=R(7,10000)
M=s.exp(R(58,10)-r*z)
F=180/M
check('target at stated scaling',F*M/R(18,10),100)
check('positive derivative',s.diff(F,z),r*F)
check('relative change',s.simplify(F.subs(z,z+h)/F),s.exp(r*h))
check('second derivative',s.diff(F,z,2),r*r*F)
check('residual shift',F*M*s.exp(q)/R(18,10),100*s.exp(q))
check('competing quadratic response',M*(F/R(18,10))**2,10000/M)
check('coincidence condition',M.subs(z,(R(58,10)-s.log(100))/r),100)

payload = dict(problem_id='indirect-basal-metabolism-estimation-fendo201800037', tool='SymPy', verified=True,
               source_sha256='894305203c24bd86fc904ebcdd1180971ce8f79adc700da93bb64eb1dda4ba2f', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
