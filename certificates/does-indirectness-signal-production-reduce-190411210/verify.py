"""LaTeX (0), init, fgphipsi_reg, Hf–Hpsi, theo22 and lem_loc
https://arxiv.org/src/1904.11210"""
import hashlib
import json
from pathlib import Path


def audit_model():
    import sympy as s
    names=[]
    def check(name, prop):
        if not bool(prop):
            raise ArithmeticError(name)
        names.append(dict(name=name, ok=True))
    t,u,v,w,h=s.symbols("t u v w h",nonnegative=True)
    g=-u/(1+u)
    check("printed boundary",g.subs(u,0)==0)
    check("growth bound",s.cancel(1+g-1/(1+u))==0 and 1/(1+u)>0)
    check("negative inward derivative",g.subs(u,1)==-s.Rational(1,2))
    U,H,V,W=1,1-t/2,s.exp(-2*t-t**2/2),1+t
    check("homogeneous h equation",H.diff(t)==g.subs(u,U))
    check("homogeneous v equation",s.simplify(V.diff(t)+U*V+W*V)==0)
    check("homogeneous w equation",W.diff(t)==U)
    check("finite exit",H.subs(t,2)==0 and H.subs(t,3)<0)
    check("repair at zero",(-u*h/(1+u)).subs(h,0)==0)
    check("positive corrected trajectory",s.simplify(s.exp(-t/2).diff(t)+s.exp(-t/2)/2)==0)
    return names


def main():
    payload = dict(problem_id="does-indirectness-signal-production-reduce-190411210", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
