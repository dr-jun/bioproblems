"""Exact checks. PMC6402800, STAR Methods, Estimating growth and death rates and computing transport maps, Figs. 1–2. https://pmc.ncbi.nlm.nih.gov/articles/PMC6402800/"""
from pathlib import Path
import hashlib
import json
import sympy as s

checks = []
def check(name, expr):
    v = s.simplify(expr)
    if v != 0:
        raise ArithmeticError((name, v))
    checks.append(dict(identity=name, residual=str(v)))

p,q,z,a,b,t,n,d,e=s.symbols('p q z a b t n d e',positive=True)
M=s.Matrix([[z,p-z],[q-z,1-p-q+z]])
check("row sums",sum(M.row(0))-p)
check("column sums",sum(M.col(0))-q)
check("total mass",sum(M)-1)
check("pair dependence",M.det()-z+p*q)
check("cost slope",s.diff(sum(i*j for i,j in zip(M,[a,b,d,e])),z)-a+b+d-e)
check("equal growth transform",s.exp(((a+z)-(b+z))*t)-s.exp((a-b)*t))
check("mean population",s.diff(n*s.exp((a-b)*t),t)-(a-b)*n*s.exp((a-b)*t))
check("doubling at positive net",n*s.exp(z*s.log(2)/z)-2*n)
check("fastest net",s.Rational('1.7')-s.Rational('0.3')-s.Rational(7,5))
check("instantaneous counter",s.exp((s.Rational('1.7')-s.Rational('1.7'))*t)-1)
check("symmetric tie costs",M.subs({p:s.S.Half,q:s.S.Half}).applyfunc(lambda r:2*r).applyfunc(lambda r:r).trace()-4*z)
check("log2 rational lower bound",int(not s.Rational(6931,10000)<2*sum(s.Rational(1,(2*i+1)*3**(2*i+1)) for i in range(6))))
check("log2 rational upper bound",int(not 2*sum(s.Rational(1,(2*i+1)*3**(2*i+1)) for i in range(6))+s.Rational(18,8*13*3**13)<s.Rational(6932,10000)))

payload = dict(problem_id="optimal-transport-single-gene-jcell201901006", tool="SymPy", checks=checks,
               source_sha256="616ec866db8b4d6161398a973e6463a393dd6a935e03d49043470195813f60de", verified=bool(checks))
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, sort_keys=True, indent=2)+"\n")
