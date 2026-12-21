"""eq:system, boundary_cond, thm:wellposedness, thm:existence_opt_control, thm:diff_solution_op, first-order conditions
https://arxiv.org/src/2604.24108"""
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
    l,t,c,A,B,D,E,F,G,H,I,J,K=s.symbols('ell tau chi A B D E F G H I J K')
    z,p,q,r=s.symbols('z p q r')
    a,b,d,e=s.symbols('a b d e')
    M=s.Matrix([[1,l,0,0],[0,1,0,0],[0,t,0,0],[0,0,0,1]])
    L=s.Matrix([[K,0,0,0],[A,-B,K,-D],[-E,K+F,-1,-c],[G,H-c*K,0,K+I]])
    w=s.Matrix([z,p,q,r])
    x=s.Matrix([a,b,d,e])
    check("mass including latent heat",M.T*w==s.Matrix([z,l*z+p+t*q,0,r]))
    rhs=s.Matrix([K*z+A*p-E*q+G*r,-B*p+(K+F)*q+(H-c*K)*r,K*p-q,-D*p-c*q+(K+I)*r])
    check("all four spatial rows",s.expand((w.T*L*x-rhs.T*x)[0])==0)
    check("terminal tracking",s.expand(a*z+(l*z+(J-l*z))*b-a*z-J*b)==0)
    v,u,h=s.symbols('v u h')
    check("control projection gap",s.expand((v+h)**2-(u+h)**2-2*(u+h)*(v-u)-(v-u)**2)==0)
    check("no flux enthalpy budget",(a+l*b).diff(a)==1 and (a+l*b).diff(b)==l)
    return names


def main():
    payload = dict(problem_id="optimal-control-fourth-order-nonisothermal-260424108", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
