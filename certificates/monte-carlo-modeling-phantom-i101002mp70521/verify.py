# PMC13246582 · Eqs. (2)–(4), Figs. 3, 5, Tables 1–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC13246582/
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

import sympy as s
R=s.Rational
a,b=s.symbols("a b")
def poly(row):
 return sum(R(z)*f for z,f in zip(row.split(),[1,a,b,a*a,a*b,b*b,a**3,a*a*b]))
N=poly('.0044 -.0821 .0052 .026 .0618 .0000826 .0137 -.0012')
D=poly('.014 .31 .01 -3.0163 .392 .000313 3.7495 1.5731')
M=poly('-134.2864 616.9572 33.1654 -140.6713 8.3889 -.4317')
H=poly('-187.3125 -1200 43.8513 8690 544.1843 -.3401')
def der(n,d,z):return s.expand(n.diff(z)*d-d.diff(z)*n)
def positive(P,x0,x1,y0,y1,depth=0):
    # Tensor Bernstein coefficients on a rational box.
    from math import comb
    u,v=s.symbols('u v')
    Q=s.Poly(P.subs({a:x0+(x1-x0)*u,b:y0+(y1-y0)*v}),u,v)
    m,n=Q.degree_list()
    c=[sum(z*R(comb(i,k),comb(m,k))*R(comb(j,l),comb(n,l)) for (k,l),z in Q.terms() if k<=i and l<=j) for i in range(m+1) for j in range(n+1)]
    if min(c)>0:return 1
    if depth>=12 or max(c)<0:raise ValueError((x0,x1,y0,y1,min(c),max(c)))
    if depth%2:
        h=(y0+y1)*R(1,2)
        return positive(P,x0,x1,y0,h,depth+1)+positive(P,x0,x1,h,y1,depth+1)
    h=(x0+x1)*R(1,2)
    return positive(P,x0,h,y0,y1,depth+1)+positive(P,h,x1,y0,y1,depth+1)
phantoms=[['0.11', '6.89', '2.430', '2.632'], ['0.11', '10.88', '2.301', '2.299'], ['0.11', '20.35', '2.013', '2.103'], ['0.4', '6.89', '1.036', '1.034'], ['0.4', '10.88', '1.000', '1.000'], ['0.4', '20.35', '0.890', '0.906'], ['0.61', '6.89', '0.721', '0.743'], ['0.61', '10.88', '0.711', '0.765'], ['0.30', '20.35', '1.087', '1.103']]
for num,den,lo,hi,left,right in [(N,D,R('.01'),1,2,40),(M,H,R('.05'),R('.7'),5,25)]:
    tag='Eq. 3' if left==2 else 'Eq. 4'
    for label,expr in [('numerator',num),('denominator',den),('negative absorption derivative numerator',-der(num,den,a))]:
        check(tag+' positive Bernstein coefficients: '+label,positive(expr,lo,hi,left,right),1)
    Q=der(num,den,b)
    A,B,C=s.Poly(Q.subs(b,b+left),b).all_coeffs()
    def roots(P,l=lo,h=hi):
        return s.Poly(P,a).count_roots(l,h)
    end=Q.subs(b,right)
    if left==2:
        assert C.subs(a,lo)>0 and roots(C)==0
        assert A.subs(a,R('.04'))<0 and roots(A,lo,R('.04'))==0
        assert B.subs(a,R('.04'))>0 and roots(B,R('.04'),hi)==0
        assert end.subs(a,lo)<0 and end.subs(a,hi)>0
        assert roots(end,R('.0368'),R('.0369'))==1
        check(tag+' right boundary switches',roots(end),1)
    else:
        assert A.subs(a,lo)<0 and B.subs(a,lo)<0 and roots(A)==roots(B)==0
        assert end.subs(a,lo)<0 and roots(end)==0
        assert C.subs(a,lo)<0 and C.subs(a,hi)>0 and roots(C,R('.524'),R('.525'))==1
        check(tag+' left boundary switches',roots(C),1)
    check(tag+' derivative identity',s.diff(num/den,b)*den**2,Q)
for x in ['.01','.1','.3','.5','.7','1']:
    delta=[(N/D).subs({a:R(x),b:r}) for r in [2,5,10,15,20,30,40]]
    check('Table 1 scatter increases a='+x,sum(1 for u,v in zip(delta,delta[1:]) if v>u),2 if x=='.01' else 6)
for j,(x,y,mc,obs) in enumerate(phantoms,1):
    fit=(M/H).subs({a:R(x),b:R(y)})/(M/H).subs({a:R('.4'),b:R('10.88')})
    check('phantom '+str(j)+' normalized fit in thousandths',s.floor(1000*fit+R(1,2)),[2443,2329,2058,1035,1000,896,717,706,1099][j-1])
    assert abs(fit/R(obs)-1)<R('.08')
    assert abs(R(mc)/R(obs)-1)<R('.08')

payload = dict(problem_id='monte-carlo-modeling-phantom-i101002mp70521', tool='SymPy', verified=True,
               source_sha256='a3e194906a1352c7147bd3485eeebbc0f0a85691f211534189754bac98f7a878', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
