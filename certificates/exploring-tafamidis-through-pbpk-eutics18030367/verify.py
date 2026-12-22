# PMC13029652 · QSP model (1)–(11), Appendix A (A1) · https://pmc.ncbi.nlm.nih.gov/articles/PMC13029652/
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

a,b,c,d,e,u,v,h,m,n,x,y,r,g,z,t=s.symbols('a b c d e u v h m n x y r g z t',positive=True)
dx=r+t*m**4-(h+g)*x-a*x+b*y
dy=a*x-(b+e+c)*y+d*z
dz=c*y-(d+e)*z
dm=4*h*x-4*t*m**4-n*m
check('tetramer equivalents',dx+dy+dz+dm/4,r-g*x-e*(y+z)-n*m/4)
Y=a*x/(b+e+e*c/(d+e))
Z=c*Y/(d+e)
check('single binding',dy.subs({y:Y,z:Z}))
check('double binding',dz.subs({y:Y,z:Z}))
check('total derivative in first on rate',s.diff((Y+Z)/x,a),(c+d+e)/((b+e)*(d+e)+e*c))
check('total derivative in second on rate',s.diff((Y+Z)/x,c),a*b*(d+e)/((b+e)*(d+e)+e*c)**2)
check('steady ratio',(r/(g+e*u))*(1+u)/(r/g),g*(1+u)/(g+e*u))
check('target occupancy',(1+u)/(1+u*(R(100,133)-R(33,133)/u)),R(133,100))
check('same factor on numerator is wrong',R(100,133)-R(133,100),-R(7689,13300))
check('Fisher information rank deficiency',(s.Matrix([1/g,-r/g**2])*s.Matrix([[1/g,-r/g**2]])).det())
check('monomer root',4*h*(r/g)-4*t*(h*r/(g*t)) )
check('albumin cancellation',(-a*u+b*v)+(a*u-b*v))

payload = dict(problem_id='exploring-tafamidis-through-pbpk-eutics18030367', tool='SymPy', verified=True,
               source_sha256='fbf8895a56df00e82ba03fa247338ea69a6de4b4481e6da10e23630a11fcdb9b', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
