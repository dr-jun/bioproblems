# PMC13270446 · Equation (1), Table 3, Supporting Information Tables S6–S7
# https://pmc-oa-opendata.s3.amazonaws.com/PMC13270446.1/PMC13270446.1.xml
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

def seq(txt):return [R(v) for v in txt.split()]
for name,txt in [('healthy area','3326.41 3035.92 2773.45 2530.74 2310.07 2135.13 2039.78 1970.11 1919.79'),
 ('healthy peak','599.65 538.35 477.52 418.68 364.68 324.65 297.98 280.40 268.62'),
 ('obese area','3255.44 2952.8 2687.42 2453.92 2250.84 2090.47 2008.03 1945.58 1899.82'),
 ('obese peak','458.05 402.94 350.59 303.31 262.54 233.34 214.44 202.46 195.62')]:
    y=seq(txt)
    test('S6 ages 10 to 18 '+name,all(a>b for a,b in zip(y,y[1:])),(y[0],y[-1]))
for i,(area,peak,printedA,printedP) in enumerate(zip(seq('3112.24 2424.12 2014.28 2986.12 2553.6 1965.01'),
      seq('546.21 374.47 274.43 409.66 296.58 210.58'),seq('.56 .71 .86 1.28 1.50 1.95'),
      seq('.41 .60 .82 1.23 1.70 2.40'))):
    adultA,adultP=(1730,226) if i<3 else (3830,505)
    for j,(pred,obs,val) in enumerate([(area,adultA,printedA),(peak,adultP,printedP)]):
        test('S7 inverted '+str((i,j)),abs(obs/pred-val)<=R(1,200) and abs(pred/obs-val)>R(1,200),
             (pred/obs,obs/pred))
    test('adult 10 reference, two endpoints cannot be matched by one proportional multiplier '+str(i),
         1730*peak!=226*area,(1730/area,226/peak))
eq('obese group II relative area S6',R('2553.6')/1730,R(6384,4325))
test('obese group II vs text 1.38',abs(R('2553.6')/1730-R('1.38'))>R(9,100))
test('healthy age 10 peak',abs(R('599.65')/226-R('2.65'))<R(1,200))
eq('relative dispersion at adult 10 peak',R(4600,226),R(2300,113))
x,y=s.symbols('x y',positive=True)
eq('proportional minimax midpoint',2*x/(x+y)-1,1-2*y/(x+y))

payload=dict(problem_id='age-driven-physiologically-based-csptsci5c00772', tool='SymPy', verified=True,
             source_sha256='d7278625baa4a777e87eae647a8b6765980daf7778648bcd3afaaa046700e0e4',checks=checks)
payload['sha256']=hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload,indent=2)+'\n')
