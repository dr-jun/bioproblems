# 1609.08696 · Eqs c1–c2, cond1–cond3, Fig example and proof:calc · https://arxiv.org/src/1609.08696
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

a,b,c,h,t=s.symbols('a b c h t',real=True)
z=(1+c-b*h)**2+(a+h+b*c)**2
w=(1+c+a*h)**2+(b-h+a*c)**2
check("two local frames",z-w,(b*b-a*a)*(c*c+h*h-1))
check("expanded contact condition",z,2+a*a+b*b+2*(1+a*b)*c+2*(a-b)*h+(1+b*b)*(c*c+h*h-1))
check("projection",s.expand_trig(s.cos(t-s.atan(a)))*s.sqrt(1+a*a),s.cos(t)+a*s.sin(t))
check("two saturated projections",h*(a+h+b*c)-(a*h+c)-c*(b*h-c),h*h+c*c-c)
check("stationary square",z.subs({a:0,b:0,c:0,h:1}),2)
check("anisotropic threshold squared",s.Integer(2)**2-z.subs({a:0,b:0,c:0,h:1}),2)
P=[(R(12,13),-R(5,13)),(R(24,25),-R(7,25)),(R(24,25),R(7,25)),(R(12,13),R(5,13))]
for i,(x,y) in enumerate(P):
 check('unit ray '+str(i),x*x+y*y,1)
for j in (0,1):
 X,Y=(sum(P[(j+i)%4][k]*(1 if i<2 else -1) for i in range(4)) for k in range(2))
 assert X*X+Y*Y<4
 check('moving split '+str(j),X*X+Y*Y,4*((R(5,13)+R(7,25))**2 if j==0 else (R(24,25)-R(12,13))**2))

payload = dict(problem_id='vertex-stability-topological-transitio-160908696', tool='SymPy', verified=True,
               source_sha256='00094094c79399cf26aa41e0299fe554a39c0cc6140ded2ba37245ae0abf71aa', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
