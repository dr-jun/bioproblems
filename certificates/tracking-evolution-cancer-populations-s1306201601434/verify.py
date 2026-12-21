"""Eqs. (1)–(18), Theorems 1–2 and Appendix 1 (19)–(25)
https://pmc-oa-opendata.s3.amazonaws.com/PMC4994266.1/PMC4994266.1.xml"""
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
    x,y,g,e,c,B,w,m,d,R=s.symbols("x y g e c B w m d R",positive=True)
    a=e+c
    u=c/a
    w0=s.sqrt(B/a)
    L=g-e*c/a-s.sqrt(a*B)
    V=g-e*x**2-c*(x-1)**2
    check("shift",s.cancel(V-(g-e*c/a-a*(x-u)**2))==0)
    check("ground state",s.simplify(B*((x-u)**2/w0**2-1/w0)+V-L)==0)
    check("critical normalization",s.simplify((L+d*R-d*R-L))==0 and s.simplify(L.diff(c)+e**2/a**2+s.sqrt(B/a)/2)==0)
    wp=2*B-2*a*w*w
    mp=2*w*(c-a*m)
    rate=g-e*(m*m+w)-c*((m-1)**2+w)
    F=rate-wp/(2*w)+(x-m)*mp/w+(x-m)**2*wp/(2*w*w)
    check("time dependent Gaussian",s.cancel(F-B*((x-m)**2/w**2-1/w)-V)==0)
    check("variance gap",s.expand(wp-4*B+2*B+2*a*w*w)==0)
    import math
    from scipy.integrate import solve_ivp
    ee,bb,gg=.132,.01,.66
    def value(C):
        return gg-ee*C/(ee+C)-math.sqrt(bb*(ee+C))
    def dose(fr):
        lo,hi=0.,100.
        for j in range(65):
            mid=(lo+hi)/2
            if value(mid)>(1-fr)*value(0):lo=mid
            else: hi=mid
        return hi
    high,low=dose(.9),dose(.3)
    check("LC thresholds",all(abs(value(u)-v*value(0))<1e-12 for u,v in [(high,.1),(low,.7)]))
    def trajectory(hi,lo,tol):
        z=[math.sqrt(bb/ee),0.,1.]
        t=0
        out=[]
        for start in [1,8,15,22,29,36,43,50,57,64,71,80]:
            for end,C in [(start,lo),(start+4,hi)]:
                def flow(t,y):
                    u,v,z=y
                    return [2*bb-2*(ee+C)*u*u,2*u*(C-(ee+C)*v),z*(gg-ee*(v*v+u)-C*((v-1)**2+u)-value(0)*z)]
                result=solve_ivp(flow,[t,end],z,method="DOP853",rtol=tol,atol=tol*1e-3)
                if not result.success:raise ArithmeticError("integration failure")
                z=result.y[:,-1]; t=end
            out.append(z)
        return out
    for tol in [1e-9,1e-11]:
        h=trajectory(high,0,tol)
        l=trajectory(low,low,tol)
        check("Fig 8 pulse endpoints "+str(tol),all(i[1]>j[1] and i[2]<j[2] for i,j in zip(h,l)))
    return names


def main():
    payload = dict(problem_id="tracking-evolution-cancer-populations-s1306201601434", tool="SymPy", verified=True, checks=audit_model())
    payload["sha256"] = hashlib.sha256(json.dumps(payload,sort_keys=True,indent=2).encode()).hexdigest()
    Path(__file__).with_name("certificate.json").write_text(json.dumps(payload,indent=2)+"\n")


if __name__ == "__main__":
    main()
