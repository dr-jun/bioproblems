"""Metabolism, Eqs. (0.1)–(0.5), Fig. 1 and treatment simulations
https://pmc-oa-opendata.s3.amazonaws.com/PMC4421891.1/PMC4421891.1.xml"""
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
    O,V,K,G,H,p,A,h,q=s.symbols("O V K G H p A h q",positive=True)
    o=O*V/(O+K)
    g=-(p*A/2-27*o/10)*G/(G+H)
    ATP=-(2*g-27*o/5)
    acid=h*29*(p*V-o)/5
    check("flux elimination",s.cancel((ATP-q)*(G+H)-(p*A-q)*G+(q-27*o/5)*H)==0)
    check("starvation",ATP.subs(G,0)==27*o/5 and acid.diff(G)==0)
    check("opposite oxygen gradients",s.factor(ATP.diff(O)).is_positive and s.factor(acid.diff(O)).is_negative)
    check("threshold equality",s.cancel(ATP.subs(G,(q-27*o/5)*H/(p*A-q))-q)==0)
    check("mean preserving survival split", [ATP.subs({G:1,H:1,A:10,O:0,p:i}) for i in [1,2,3]]==[5,10,15])
    return names


def main():
    payload = dict(problem_id="impact-metabolic-heterogeneity-tumor-85472can141428", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
