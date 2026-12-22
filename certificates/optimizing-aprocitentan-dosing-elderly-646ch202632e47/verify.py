# PMC13747884 · Circadian model and dosing-time objective, model-predicted SBP profiles and sensitivity analysis
# https://pmc-oa-opendata.s3.amazonaws.com/PMC13747884.1/PMC13747884.1.xml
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

x,y,t,c,h,w=s.symbols('x y t c h w',positive=True)
H=lambda x:x**h/(c**h+x**h)
eq('half maximum',H(c),R(1,2))
eq('dose elasticity',x*s.diff(H(x),x),h*H(x)*(1-H(x)))
eq('log-slope cap',R(1,4)-w*(1-w),(w-R(1,2))**2)
eq('perturbed objective',R('.7')*x+R('.3')*y-(R('.7')*w+R('.3')*c),
    (7*(x-w)+3*(y-c))/10)
eq('day sample count',24/R('.1'),240)
for i in [1,2,3]:
    f=s.cos(2*s.pi*i*(t-x)/24)
    eq('24h harmonic '+str(i),s.trigsimp(f.subs(t,t+24)),f)
g=s.sin(10*s.pi*t)**2
test('all grid nodes including duplicate endpoint',all(g.subs(t,R(i,10))==0 for i in range(241)))
eq('off grid',g.subs(t,R(1,20)),1)
eq('periodic interpolation term',s.trigsimp(g.subs(t,t+24)),g)
eq('horizon nearest clock error',R(24,240)/2,R('0.05'))
for name,lip in [('sd',1),('range',2)]:
    eq(name+' objective bound',R('0.05')*(R('.7')+R('.3')*lip),R('.05') if lip==1 else R('.065'))

payload=dict(problem_id='optimizing-aprocitentan-dosing-elderly-646ch202632e47', tool='SymPy', verified=True,
             source_sha256='4504a90f15382de7058707b39f661691b2387957b2f7519d57ebe54c1e93c794',checks=checks)
payload['sha256']=hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload,indent=2)+'\n')
