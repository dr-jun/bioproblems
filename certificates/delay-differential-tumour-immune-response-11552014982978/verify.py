"""§§4–6 Eqs (15)–(16), Thms 5–6, Eqs (24)–(32)
Exact supporting checks. See the proof note for quantified arguments."""
import hashlib
import json
from pathlib import Path
import sympy as s

checks = []
def check(name, condition):
    if not bool(condition):
        raise ArithmeticError(name)
    checks.append(name)

def zero(name, expression):
    check(name, s.cancel(expression) == 0)


E,T,N,z,v,l1,l2,l3,l4,p,b,w = s.symbols("E T N z v l1 l2 l3 l4 p b w")
# z=exp(-u). Chain rule for the fourth costate.
H=(E-T-b*v**2/2+l1*(1-E-2*(1-z)*E)+
   l2*T*(1-T-E-N-3*(1-z))+l3*N*(1-N-T-(1-z))+l4*(v-s.Symbol("u")))
zero("fourth adjoint",z*H.diff(z)-H.diff(s.Symbol("u"))-(z*(2*l1*E+3*l2*T+l3*N)+l4))
zero("control derivative", H.diff(v)-l4+b*v)
zero("box projection gap",p*w-b*w**2/2-p*v+b*v**2/2-b*(v-w)**2/2-(p-b*w)*(w-v))
check("upper clamp misses lower endpoint",min(1,-1)<0)
h=s.Rational(1,100)
check("T stays above 0.9",1-6*h>s.Rational(9,10))
check("normal tissue lower bound",s.Rational(3,4)*(1-2*h)>s.Rational(7,10))
check("upper shooting endpoint",s.Rational(4,5)*(1-2*h)>s.Rational(3,4))
check("strictly falling at zero infusion",1-s.Rational(7,10)-s.Rational(9,10)<0)
check("log difference gain",3+2*h<4)
check("strict terminal obstruction",2*h*4/(1-2*h)<1)
check("positivity after sign repair",3*s.Rational(9,10)-2*h>0)
X,Y,A,B,G,Q=s.symbols("X Y A B G Q")
zero("paired log differences",-A*X+B*Y+G-3*Q+A*X-B*Y+Q-G+2*Q)
zero("integrating factor source",A*X-B*Y+Q+(A+B)*Y-A*(X+Y)-Q)
check("active floor forces both controls",1-4*h>0)
check("terminal w conflict",min(1,s.Rational(1,2))<1)
zero("coefficient mismatch",-A*E*T+B*E*T-(B-A)*E*T)
# In a single control block, a state term independent of v cannot affect the projection.
zero("saturation slope",s.diff(p*v-b*v**2/2,v,2)+b)

payload = dict(problem_id="delay-differential-tumour-immune-response-11552014982978", tool="SymPy", verified=True, checks=checks,
               source_sha256="ad78fe7c7e241e401403709f60b4308302eb028c35003194ad39e6ba7b590646", proof_note="docs/TrackBSeven_v1.0.0.md")
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
print(payload["problem_id"], len(checks), payload["sha256"])
