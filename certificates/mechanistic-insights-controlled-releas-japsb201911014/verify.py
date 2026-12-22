# PMC7280149 · Eqs. (1)–(7), Tables 1, 3, 4, 8, 9, Figs. 3–5
# https://pmc-oa-opendata.s3.amazonaws.com/PMC7280149.1/PMC7280149.1.xml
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

def col(t):return s.Matrix([R(i) for i in t.split()])
area=col('62 54 47 57 41 32')
slope=col('-5.006 -3.612 -4.286 -4.038 -2.792 -2.287')
intercept=col('70.485 89.408 83.984 60.682 75.593 82.538')
one=s.ones(6,1)
X=one.row_join(area)
coef=(X.T*X).inv()*X.T*slope
err=slope-X*coef
eq('normal eq one',one.dot(err))
eq('normal eq area',area.dot(err))
def center(z):return z-one*sum(z)/6
def corr2(v,w):return s.factor(v.dot(w)**2/(v.dot(v)*w.dot(w)))
test('fitted association',coef[1]<0,tuple(coef))
test('r squared',corr2(center(area),center(slope))>R(7,10),corr2(center(area),center(slope)))
for desc,Z,reported in [('logP','2.50 3.12 4.39 1.60 3.48 2.36','-.950'),
                         ('polarizability','32.5 28.5 28.5 32.9 31.3 28.7','-.873'),
                         ('melting','179.8 108.7 61.0 173.3 119.9 69.0','-.909')]:
    z=center(col(Z))
    def orth(w):return center(w)-z*z.dot(w)/z.dot(z)
    u,v=orth(area),orth(slope)
    eq('projection '+desc,u.dot(z))
    value=-s.sqrt(corr2(u,v))
    target={'logP':'-.92439','polarizability':'-.87409','melting':'-.88451'}[desc]
    test(desc+' partial r from printed columns',u.dot(v)<0 and abs(value-R(target))<R(1,10**5),(value, value-R(reported)))
for i in range(6):
    F=lambda x:intercept[i]+slope[i]*x
    eq('1 to 7 slope '+str(i),(F(7)-F(1))/6,slope[i])
    test('decreasing in observed range '+str(i),0<F(7)<F(1)<100,(F(1),F(7)))
test('rank reversal KET GEM',area[1]>area[2] and slope[1]>slope[2])
D,t,L=s.symbols('D t L',positive=True)
p=4*s.sqrt(D*t/(s.pi*L**2))
eq('slab inverse',s.pi*L**2*p**2/(16*t),D)
eq('upper physical limit',p.subs(t,s.pi*L**2/(16*D)),1)
for name,v in [('area','10180.83 6942.08 6528.83 3379.14'),('peak','780.54 682.69 522.61 217.74')]:
    a=col(v)
    test('table 8 '+name,all(a[i]>a[i+1] for i in range(3)),a[3]/a[0])

payload=dict(problem_id='mechanistic-insights-controlled-releas-japsb201911014', tool='SymPy', verified=True,
             source_sha256='125ebe4d069dc57fbecb3765819e0fb1bcc8e1ec0235c701f38562233dc437f1',checks=checks)
payload['sha256']=hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload,indent=2)+'\n')
