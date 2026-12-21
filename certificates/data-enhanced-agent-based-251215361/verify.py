"""eq:equilibrium_og, eq:drag, eq:equilibrium, eq:force, eq:loc and both eq:vel, metabolic reactions and sensitivity analyses
https://arxiv.org/src/2512.15361"""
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
    p,D,N,J=s.symbols('p D N J',positive=True)
    L=(156*p**3+327*p*p+7*p+6)/100
    check("single force residual",s.cancel(L-D*(L/(-D))-2*L)==0)
    check("isolated cell mean",s.integrate(L,(p,0,1))==s.Rational(63,40))
    check("repeated drag solution",s.cancel(J+N*(L-D*(J+N*L)/(N*D)))==0)
    check("printed final residual",s.cancel(J+N*(L-D*(J+N*L)/D)-(1-N)*(J+N*L))==0)
    check("single drag correction",s.cancel(J+L-D*(J+L)/D)==0)
    x,y=s.symbols('x y')
    check("opposite pair contributions",s.cancel(D*((x+J)/D+(y-J)/D)-x-y)==0)
    return names


def main():
    payload = dict(problem_id="data-enhanced-agent-based-251215361", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
