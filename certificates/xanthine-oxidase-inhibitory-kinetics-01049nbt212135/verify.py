# PMC10288352 · Eqs. (1)–(3), Fig. 2a–b and inhibition analysis · https://pmc.ncbi.nlm.nih.gov/articles/PMC10288352/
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

x,i,j,m,v,k,h,z=s.symbols('x i j m v k h z',positive=True)
Y=lambda i:(m*x*(1+i/k)+1+i/h)/v
cross=-k/(h*m)
check('pencil',Y(i)-Y(j),(i-j)*(h*m*x+k)/(h*k*v))
check('cross',Y(i).subs(x,cross),(1-k/h)/v)
xi=-(1+i/h)/(m*(1+i/k))
check('zero',Y(i).subs(x,xi))
check('abscissa derivative',s.diff(xi,i),k*(h-k)/(m*h*(i+k)**2))
ic=(m+z)/(m/k+z/h)
check('IC50',Y(ic).subs(x,1/z),2*Y(0).subs(x,1/z))
check('IC50 orientation',ic.diff(z),h*k*m*(h-k)/(h*m+k*z)**2)
check('central Ki ratio',R('10.6')/R('57.24'),R(5,27))
check('bounds',R('57.24')-R('.23')-R('10.6')-R('.08'),R('46.33'))
I=R('22.97');r=h*(I-k)/(k*(h-I))
check('required substrate ratio',ic.subs(z,m*r),I)
for dose in ['0','5.21','10.42','20.83','41.67']:
 check('Fig2 line '+dose,Y(R(dose)).subs({x:cross}).subs({h:R('57.24'),k:R('10.6')}),R(22,27)/v)

payload = dict(problem_id='xanthine-oxidase-inhibitory-kinetics-01049nbt212135', tool='SymPy', verified=True,
               source_sha256='228ef6bf611f85c0785592a0cf8a07fb9949310fbcccd010d41dcc00ecb5262d', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
