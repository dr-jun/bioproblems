"""PMC6533104, (3)–(9), (12), heart and tumour simulations
https://pmc-oa-opendata.s3.amazonaws.com/PMC6533104.1/PMC6533104.1.xml"""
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
    x,K,N,T,p,q,r,a,b,c=s.symbols("x K N T p q r a b c",positive=True)
    f=(T-N-K+s.sqrt((T-N-K)**2+4*K*T))/2
    check('positive root',s.simplify(f**2+(N+K-T)*f-K*T)==0)
    g=x+N*x/(K+x)
    check('capacity sensitivity',s.simplify(s.diff(g,x)-1-N*K/(K+x)**2)==0)
    check('bound fraction',s.cancel((g-x)/g-N/(K+x+N))==0)
    check('same total, distinct free concentrations',g.subs({N:2,K:1,x:1})==g.subs({N:s.Rational(9,2),K:1,x:s.Rational(1,2)})==2)
    check('two-organ venous return',s.expand((p+q)*a-p*b-q*c+p*(b-a)+q*(c-a))==0)
    check('single return term omits a flux',(p+q)*a-p*b+p*(b-a)+q*(c-a)!=0 and s.expand((p+q)*a-p*b+p*(b-a)+q*(c-a))==q*c)
    return names


def main():
    payload = dict(problem_id="multiscale-physiologically-based-pharm-s1109501824568", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
