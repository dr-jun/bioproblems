"""Algebraic verification. Results, Methods: long-run growth, Supplementary Note 1, eq:cphicurve"""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = {}
Q = s.Rational

def check(name, value):
    if not bool(value) or name in checks:
        raise ValueError(name)
    checks[name] = True

def zero(name, expr):
    check(name, s.cancel(expr) == 0)

a,b,m,n,d,u,v,f,y,z,L,T,c,h,k=s.symbols('a b m n d u v f y z L T c h k')
M=s.Matrix([[L-d*f-m-u*f,m+u*f],[n-v*f,T-n+v*f]])
P=(d*f-a)*(n-b-v*f)-b*(m+u*f)
zero('determinant',(z*s.eye(2)-M).det()-P.subs({a:L-z,b:T-z}))
zero('concavity',P.diff(f,2)+2*d*v)
R=d*(n-b)+a*v-b*u
zero('vertex',P.diff(f).subs(f,R/(2*d*v)))
zero('peak gap',P.subs(f,R/(2*d*v))-P-d*v*(f-R/(2*d*v))**2)
zero('ordering',(1+y)/(k+y)-(1+c)/(k+c)-(y-c)*(k-1)/((k+c)*(k+y)))
zero('mean effect',(f*c/(k+c))/(f*c/(1+c))-(1+c)/(k+c))
zero('matched scale',f*(z/(f-z))/(1+z/(f-z))-z)
zero('infinite dose',s.limit(c/(c+k),c,s.oo)-1)
zero('flat induction',s.limit(c/(c+k),k,0)-1)
zero('linear induction',s.limit(k*c/(c+k),k,s.oo)-c)
def test(dose,frac,km,kn,dm,dn,level):
    pars={a:Q(4,100)-level,b:Q(1,1000)-level,m:Q(4,100000),n:Q(4,10000),
          d:Q(8,100)*dose/(1+dose),u:dm*dose/(km+dose),v:dn*dose/(kn+dose),f:frac}
    assert pars[d]*frac>pars[a]
    return P.subs(pars)
for label,c1,f1,km,kn,dm,dn in [('low',Q(10),Q(1),Q(100),Q(1),Q(4,1000),0),('intermittent',Q(1000),Q(3,4),Q(1),Q(1,10),0,Q(4,10000))]:
    for j in range(600,1000):
        level=Q(j,10**6)
        if test(c1,f1,km,kn,dm,dn,level)>0 and test(Q(1000),Q(1),km,kn,dm,dn,level)<0:
            break
    else:
        raise AssertionError(label)
    check(label+' strict spectral separation',test(c1,f1,km,kn,dm,dn,level)>0>test(Q(1000),Q(1),km,kn,dm,dn,level))

out = dict(problem_id='sharp-transitions-optimal-therapy-261100295', tool='SymPy', checks=checks, verified=True,
           source_sha256='5b95b1af0e86c9ce041d4bfc0fa827612c7ac4557edcedef64b85eb4c64b9feb', script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out['sha256'] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(out, sort_keys=True, indent=2)+'\n')
