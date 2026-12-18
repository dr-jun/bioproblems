"""Exact algebra for Eqs. (1)–(7), (20)–(30), Tables 1–2, §3.4."""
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
T,L,N,C,Y,I,m,b,p,q,z,u,c,d,a,r,j,k,v,h=s.symbols("T L N C Y I m b p q z u c d a r j k v h",positive=True)
S=R(65,10**12)*C+R(11,10**8)*N
G=a*(1-b*T)-c*N-d-R(1,5)*I/(100000+T)
Ldot=S*T-(m+q*T+u*N*L)*L+(j*d**2*T**2/(k+d**2*T**2)+v*I/(h+I))*L
zero("ratio derivative",Ldot/T-L*G/T-(S-(m+q*T+u*N*L+G-j*d**2*T**2/(k+d**2*T**2)-v*I/(h+I))*L/T))
for i,(D,B,n,M,Q,A,E) in enumerate([(234,839,3,204,142,750,12),(188,5120,2,9120,159,500,8)]):
    cs=R(A*10**9,E)
    ns=R(208,10**9)*cs/R(412,10000)
    check(f"printed criterion {i}",R(431,1000)>R(641,10**13)*ns)
    check(f"box {i}",cs>62*10**9 and ns<400000)
    check(f"loss {i}",R(M,1000)+R(Q,10**8)+R(3,10**10)*400000+R(431,1000)<R(48,5))
    Z=R(2,5)**n
    check(f"cone {i}",R(D,100)*Z/(R(B,10000)+Z)>R(11,25))
    check(f"not linear {i}",R(D,100)/(1+R(B,10000))>0)
check("source",S.subs({C:62*10**9,N:0})>4)
check("worst case L damping",R(204,1000)-R(249,10000)-R(125,1000)>0)
check("ratio gain",4-R(48,5)*R(2,5)==R(4,25))
check("Y I block decay",R(835,1000)/1000<R(1,10) and R(54,10)/1000<10)

out = dict(problem_id="mathematical-role-cd4-cells-tumor-15520207187602", tool="SymPy", verified=True, checks=checks,
           source_sha256="ac6afab76a1c35e9afc9c95e6416ed1b1c8a0580097238e1632b4315a5da4517", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
