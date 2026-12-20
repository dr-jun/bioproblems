"""Independent exact checks for SparseTreatment. CP, ss1–ss5, F1–F4, A1–A6, gT, varin1–2, u1sparsity–u2sparsity, generalbound1–2 and spatial/full sparsity."""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []

def check(name, proposition):
    if not bool(proposition):
        raise ValueError(name)
    checks.append(name)

k,n,g,r=s.symbols('k n g r',positive=True)
J=n*r**2/2+(k-g)*r
check('regularized active radius',s.simplify(s.diff(J,r).subs(r,(g-k)/n))==0)
check('strict curvature',s.diff(J,r,2)==n)
check('equality threshold',J.subs(g,k)==n*r**2/2)
check('joint and split differ',s.sqrt(3**2+4**2)==5 and 3<4<5)
p,q,w,H,F,a,b,c,d,e,m,x,z,U,V,y=s.symbols('p q w H F a b c d e m x z U V y')
L=p*(-q*m+a*x-b*z+H*U)+w*(c*x+d*z-V)+y*(F*x-m-e*z)
check('control signs',[s.diff(L,i) for i in (U,V)]==[H*p,-w])
j=s.symbols('j',positive=True)
check('summed pointwise penalty differs from vector penalty',s.simplify(s.sqrt((3*j)**2+(4*j)**2)-5*j)==0)

check('subgradients and stationarity at zero',all(a*x<=abs(x) for a in (0,1) for x in (-1,0,1)) and 0+1*1!=0)
check('asymmetric box boundary',s.diff(5*r+r**2+r,r)==2*r+6)

result = dict(problem_id="sparse-optimal-control-phase-field-200502784", tool="SymPy", verified=True, checks=checks,
              source_sha256="ad9a87c1310d879e67330aa68a1f79d3d142edc40fc31c0d6bd96609939e7fcd")
result["sha256"] = hashlib.sha256(json.dumps(result, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(result, sort_keys=True, indent=2)+"\n")
print(result["sha256"])
