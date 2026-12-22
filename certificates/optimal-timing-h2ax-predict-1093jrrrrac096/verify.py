# PMC10036098 · Clonogenic assay, Table 1, Figs. 4–5, reported 12 h regression equations · https://pmc.ncbi.nlm.nih.gov/articles/PMC10036098/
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

D,a,b,x=s.symbols('D a b x')
for name,A,B,val in [('B16F0',-23,89,-310),('EMT6',130,35,-400),('HeLa S3',230,56,-684)]:
 law=-(A*D+B*D**2)/1000
 check(name+' 2 Gy',law.subs(D,2),R(val,1000))
 for i in [0,10,50,150,500,2000,4000]:
  check(name+' '+str(i)+' mGy',law.subs(D,R(i,1000)),-R(A*i,10**6)-R(B*i*i,10**9))
check('B16F0 turnover',s.diff((23*D-89*D**2)/1000,D).subs(D,R(23,178)))
for k,l,h,m,n,t in [('foci',-23,24,-89,80,R(28,33)),('intensity',-55,59,-169,175,R(58,57))]:
 check(k+' common prediction',l*t+h,m*t+n)
 check(k+' departure at unity',(m+n)-(l+h),-10 if k=='foci' else 2)
check('different residuals for equal early value',2*s.exp(-s.log(2))-2*s.exp(-s.log(4)),R(1,2))

payload = dict(problem_id='optimal-timing-h2ax-predict-1093jrrrrac096', tool='SymPy', verified=True,
               source_sha256='59e67b58bf388aa52a4820a6c5e3df3247f6afa161ba59b8187aff7fa412daa2', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
