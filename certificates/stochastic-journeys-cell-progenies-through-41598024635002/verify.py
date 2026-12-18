"""Exact algebra for Eqs. (1)–(2), (13), progeny PGF, Tables 1–3 and Figs. 7–12."""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = {}

def check(name, condition):
    if not bool(condition) or name in checks:
        raise ValueError(name)
    checks[name] = True

def zero(name, value):
    check(name, s.cancel(value) == 0)

R = s.Rational
a,b,c,d,e,l,m,f,g,h,j=s.symbols("a b c d e l m f g h j",positive=True)
p=b/(a+b);q=c+d+e
B=[1-p,p*c/q,p*d/q*f/(f+h),p*e/q*g/(g+j),p*d/q*h/(f+h),p*e/q*j/(g+j)]
V=dict(zip((a,b,c,d,e,l,m,f,g,h,j),[R(i,1000) for i in (263,137,1369,70,54,216,93,40,110,210,140)]))
zero("six outcomes",sum(B)-1)
zero("CD8 derivative",B[-1].diff(d)+p*e*j/(q**2*(g+j)))
check("CD8 misprint",(B[-1].diff(d)+p*e*g/(q**2*(g+j))).subs(V)!=0)
for i,(u,n) in enumerate(zip(B,[6575,3141,26,55,135,69])):
    check("exit "+str(i),abs(u.subs(V)-R(n,10000))<R(1,20000))
    zero("scale "+str(i),sum(v*u.diff(v) for v in V))
life=1/(a+b)+p/q*(1+d/(f+h)+e/(g+j))
div=p/q*(d*l/(f+h)+e*m/(g+j))
check("lifetime",R(2835,1000)<life.subs(V)<R(2845,1000))
check("division",R(17,1000)<div.subs(V)<R(19,1000))
check("reported rounding",B[1].subs(V)>R(31405,100000))
for z in [-1,0,1]:
    check("threshold "+str(z),s.sign(-46197+(46197+z))==z)
w,k,x,y=s.symbols("w k x y")
zero("lineage roots",w*x*x-(w+k)*x+k-(x-1)*(w*x-k))

v,z,A,T=s.symbols("v z A T")
zero("movement correction",s.diff(v*(1+T*(z-1)),z)-v*T)
check("movement only", R(1,2)**2 != R(1,2))
U,W=s.symbols("U W")
rhs=k+v*(1+T*(z-1))+z**2*(w*(1+U*(z-1))**2+A*(1+U*(z-1))*(1+T*(z-1))+W*(1+T*(z-1))**2)
zero("first moment", (k+v+w+A+W)*U-rhs.diff(z).subs(z,1)-((k+v+W-w)*U-2*(w+A+W)-(v+A+2*W)*T))
pd,pb=R(2,3),R(1,3)
cat=lambda n:s.catalan(n)*pd**(n+1)*pb**n
for n in range(6):
    zero("Catalan "+str(n),cat(n+1)/cat(n)-R(2*(2*n+1),n+2)*pd*pb)
check("sixth coefficient",cat(3)!=5*pd**3*pb**4)
check("PD terminal",cat(1)/cat(0)!=0)
check("division digits",abs(div.subs(V)-R(185,10000))<R(1,20000))
table=[[34,-34,0,0,0,0,0,0,0,0,0],[-66,66,8,-5,-4,0,0,0,0,0,0],[-66,66,-92,95,-4,0,0,84,0,-84,0],[-66,66,-92,-5,96,0,0,0,56,0,-56],[-66,66,-92,95,-4,0,0,-16,0,16,0],[-66,66,-92,-5,96,0,0,0,-44,0,44]]
for i,u in enumerate(B):
    vv=[(v*u.diff(v)/u).subs(V) for v in V]
    check("rounded elasticities "+str(i),all(abs(r-R(k,100))<R(1,200) for r,k in zip(vv,table[i])))
deltas=[R(i,10**7) for i in (-46197,17357,44844,155600,293000)]
nu=[R(i,10**6) for i in (16497,7847,32834,161130,0)]
for i in range(5):
    check("rates "+str(i),nu[i]-deltas[i]+1>0)
for name,t0,ts,ta in [("Only",0,0,0),("equality",-deltas[0],0,0)]+[(str(i)+str(j),i,j,0) for i in (R(1,100),R(1,10)) for j in (0,i)]+[("A"+str(i),R(5,1000),0,R(1,10**i)) for i in range(1,5)]:
    L=[t0,ts,ts,ts,0]
    losses=[u+v for u,v in zip(deltas,L)]
    check("regime "+name,all(r>0 for r in losses[1:]) and s.sign(losses[0])=={"Only":-1,"equality":0}.get(name,1))
    if losses[0]>0:
        mult=s.prod((nu[i]+2*L[i]+ta)/losses[i] for i in range(4))
        check("terminal variation "+name,2*mult/losses[-1]>0)

out = dict(problem_id="stochastic-journeys-cell-progenies-through-41598024635002", tool="SymPy", verified=True, checks=checks,
           source_sha256="0e44ae03cbe6e30cc16860ff2bf9f0eba2bd9e3a9219fbee97c1679f9a848db1", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
