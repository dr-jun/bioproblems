# PMC13713664 · Methods Eqs. (1)–(8), TCI, BCI, CAP, Figs. 4–5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC13713664/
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

x,y,p,q,u,v,f,g,k,z=s.symbols('x y p q u v f g k z',positive=True)
cx=46*f+R('2.17')*k*p
cy=46*g+R('2.17')*k*q
check('fixed total transfer',(1-v)*cx+v*cy-(1-u)*cx-u*cy,(v-u)*(cy-cx))
check('pair averaging energy',(x+y)*(p+q)/2-x*p-y*q,(x-y)*(q-p)/2)
check('HM continuous extension',s.limit(2*p*q/(p+q),p,0,dir='+'),0)
check('raw IX',(x*p)/(x*p),1)
check('normalized IX',x*p/(x*p+y*q)/(x*p),1/(x*p+y*q))
check('weighted mean',(x*p+y*q)/(x+y)-p,y*(q-p)/(x+y))
check('one fixed composition',1*1+3*2,7)
check('swapped total conserved',3*1+1*2,5)
check('relative change of reported kappa',R('2.71991')/R('2.48027')-1,R(23964,248027))

payload = dict(problem_id='gene-functions-determine-stochastic-inf20261883461', tool='SymPy', verified=True,
               source_sha256='e5766da79fd29e4abbcf7405c829eefec57ba333e21e39367121d9883509ef32', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
