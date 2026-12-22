# 2601.08975 · LaTeX Cpbl, xjssp1, fj1, Gionp2 and papab, Appendix parameter tables
# https://arxiv.org/src/2601.08975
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

o,x,c,z=s.symbols('o x c z',positive=True)
d=4*(1-z**2)*c+z**2*o**2
eq('rationalisation',(o-s.sqrt(d))/(1-z**2),(o**2-4*c)/(o+s.sqrt(d)))
eq('unit charge',(o**2-4*c)/(o+s.sqrt(d.subs(z,1))),(o**2-4*c)/(2*o))
eq('boundary',d.subs(c,o**2/4),o**2)
eq('residue',s.limit(o+s.sqrt(d),c,o**2/4),2*o)
p=s.symbols('p',real=True)
def coeff(g,h,j):
    D=g*h+g*j+h*j
    return [(h+j)/D,h/D,j/D,-g/D]
na=coeff(s.Integer(1),1,R(1,10))
ka=coeff(s.Integer(60),30,6)
K=96485/(R('8.314')*R('310.15')*1000)
for j,(a,b,l,h) in enumerate(zip(na,ka,[3403,4084,20422,R('0.07299')],[3404,4085,20423,R('0.07300')])):
    f=4*149*(147*s.exp(-3*K*a*p)+3*s.exp(2*K*b*p))-300**2
    eq('baseline '+str(j),f.subs(p,0),-600)
    test('convex '+str(j),f.diff(p,2).is_positive)
    for q,sg in [(l,-1),(h,1)]:
        v=f.subs(p,q).evalf(36)
        test('sign '+str(j)+' at '+str(q),sg*v>0,v)

payload=dict(problem_id='stability-robustness-generalized-pump-leak-260108975', tool='SymPy', verified=True,
             source_sha256='3ecb8508182bb42846f8b6e8b8b164f9885c20c3d22616f9fcc3d637d6a85e7f',checks=checks)
payload['sha256']=hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload,indent=2)+'\n')
