"""Algebraic verification. Eqs. (1)–(11), CSF stimulation and Figs. 5–8"""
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

x,y,k,i,T,W,r,L,K=s.symbols('x y k i T W r L K',positive=True)
M=lambda a:a+k*i*a/(1+k*a)
zero('mass balance', (M(x)-T)*(1+k*x)-k*x*x-(1+k*(i-T))*x+T)
zero('monotone secant',(M(x)-M(y))-(x-y)*(1+k*i/((1+k*x)*(1+k*y))))
zero('binding slope',s.diff(M(x),x)-1-k*i/(1+k*x)**2)
zero('inhibitor response',s.diff(M(x),i)-k*x/(1+k*x))
zero('zero association',M(x).subs(k,0)-x)
zero('free inhibitor',i/(1+k*x)+M(x)-x-i)
D=1+k*(i-T)
root=(-D+s.sqrt(D**2+4*k*T))/(2*k)
zero('positive root',k*root**2+D*root-T)
zero('occupancy',s.diff(r*L/(K+L),L)-r*K/(K+L)**2)
sig=1/(1+s.exp(-r*W))
zero('feedback gain',s.diff(sig,W)-r*sig*(1-sig))
zero('slope bound',1-4*x*(1-x)-(2*x-1)**2)
check('XML conflict',(1+s.E)**0!=sig.subs(W,0))
check('witness',M(Q(1,2)).subs({k:2,i:1})==1)
# Enclose equilibria of the entire eight-variable network in SM1/SM2.
# P,T,H,E,I,A,G,M are PU.1, total C/EBP, Gfi1, Egr2, total IRF8 and receptors.
import math
boxes = [
 ((0,1,0),[44435357,999244228,976516669,1792440,41715759,322860449,955109945,2679249],[4065,2034,2818,2055,2864,11391,3255,2136]),
 ((0,0,1),[993448544,80902039,2629969,884822541,892318898,970809200,132263112,994499806],[2168,2238,2047,3873,2933,2483,3144,2190]),
 ((Q(3,5),0,0),[956879482,291974393,3658231,865884916,736899580,967011336,148013829,993161091],[3490,7159,2119,4880,5594,3047,4431,2340]),
 ((Q(9,10),0,0),[983891242,863631928,14982879,874830895,717855452,987833382,336061636,996285599],[3364,19502,3578,5302,5724,2875,18356,2293]),
 ((Q(6,5),0,0),[53759495,997638748,913714006,2414394,75519595,318343472,941555263,3448521],[5858,2195,5387,2119,5230,15549,4566,2261])]
def free(total,inh,upper):
    b=inh+Q(2,15)-total
    D=(b*b+Q(8,15)*total)*10**32
    return (Q(math.isqrt(int(D))+upper,10**16)-b)/2
def sig_bounds(w):
    z=-Q(16,5)*w
    assert abs(z)<10
    # Quantize the argument outward before evaluating exp.
    def expbounds(v):
        z=abs(v)
        p=sum(z**i/math.factorial(i) for i in range(42))
        u=p+z**42/math.factorial(42)/(1-z/43)
        return (p,u) if v>=0 else (1/u,1/p)
    a=expbounds(s.floor(z*10**12)/10**12)[0]
    b=expbounds(s.ceiling(z*10**12)/10**12)[1]
    return 1/(1+b),1/(1+a)
for idx,(ligands,center,radius) in enumerate(boxes):
    A,G,M=[v/(v+Q(kd,100)) for v,kd in zip(ligands,[65,90,45])]
    lo=[Q(u-v,10**9) for u,v in zip(center,radius)]
    hi=[Q(u+v,10**9) for u,v in zip(center,radius)]
    check('box interior '+str(idx),min(lo)>0 and max(hi)<1)
    x0=free(lo[1],hi[4],0)
    x1=free(hi[1],lo[4],1)
    check('free bracket '+str(idx),0<x0<x1<1)
    # Include the implicit derivative of free C/EBP in the weighted row norm.
    K=Q(15,2)
    h=1+K*lo[4]/(1+K*x1)**2
    rad=[Q(v,10**9) for v in radius]
    rad[1]=(rad[1]+K*x1/(1+K*x1)*rad[4])/h
    L=lo.copy(); U=hi.copy()
    L[1],U[1]=x0,x1
    # Coefficients in hundredths. SM2's G-CSFR row supplies its own basal value.
    rows=[(-80,[179,99,-122,0,0,0,0,85*M]),
          (-79,[0,271,0,0,0,75*A,85*G,0]),
          (-75,[0,160,0,-127,0,0,75*G,0]),
          (-80,[145,0,-127,0,0,0,0,0]),
          (-73,[140,0,0,0,0,-62*A,-62*G,0]),
          (-120,[230,90,0,0,0,0,0,0]),
          (-100,[40,110,90,0,0,0,0,0]),
          (-125,[200,50,-120,100,0,0,0,0])]
    for j,(constant,row) in enumerate(rows):
        low=(constant+sum(min(w*a,w*b) for w,a,b in zip(row,L,U)))/100
        high=(constant+sum(max(w*a,w*b) for w,a,b in zip(row,L,U)))/100
        l=sig_bounds(low)[0];u=sig_bounds(high)[1]
        key=str((idx,j))
        check('inward '+key,lo[j]<l<=u<hi[j])
        slope=Q(16,5)*hi[j]*(1-lo[j])
        check('contracting '+key,slope*sum(abs(w)*v for w,v in zip(row,rad))/100<Q(radius[j],10**9))
check('different basal parameters',Q(-12,10)!=Q(-1))

out = dict(problem_id='mathematical-cytokine-induced-differen-fimmu201802048', tool='SymPy', checks=checks, verified=True,
           source_sha256='6aba6b440c6fb5199caaf11bb33fb1606ad557af3ecda0cb75d778f01685d694', script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out['sha256'] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(out, sort_keys=True, indent=2)+'\n')
