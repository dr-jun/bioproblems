"""Table 2 and Eq. 8-14, 21 of PMC12339619. Reported schedules only, for numerical reproduction."""
import math
from scipy.integrate import solve_ivp

def rhs(t,state):
    c,i,p,r,n,j,tum,y=state
    stim=750*(1+n)*(1+j)*c/(r+2000)
    supply=.5*(1+5*n/(1+n))*(1+5*j/(1+j))*(1+tum/(1+tum))
    return [80*p*p/(1100+r)+6000*i/(40000+r)-75*c,
            500000*p/(1100+r)+35*c-7*i,
            .7*stim-.1*p/(1+n)+supply,
            .3*stim-.1*(1+j)*r,
            -math.log(2)*n/25,-math.log(2)*j/14.7,
            .001*tum*(tum/(.001*(1+100*n)*(1+25*j))-1)*(1-tum/10),
            c+tum]

def calculate(last,n,j,days_n,days_j,tol):
    times=sorted([(t,4,n) for t in ([2]+days_n if n else [])]+[(t,5,j) for t in ([2]+days_j if j else [])]+[(last+100,4,0)])
    z=[0.]*6+[.1,0.]
    t=0
    for t1,index,dose in times:
        if t1>t:
            sol=solve_ivp(rhs,(t,t1),z,method="LSODA",rtol=tol,atol=tol*.01)
            if not sol.success:raise ValueError(sol.message)
            z=sol.y[:,-1].copy()
        z[index]+=dose
        t=t1
    return float(z[-1])
cases=[(60,.25,0,[16,30,44,58],[],[10,22.7,59.7,60],[]),
       (70,0,1,[],[23,44,65],[],[10,47.4,70]),
       (90,.25,.1,[23,44,65,86],[23,44,65],[10,90,90,90],[10,24.9,63.7])]
if __name__=='__main__':
    for tol in [1e-8,1e-10]:
        for last,n,j,ns,js,ne,je in cases:
            print(tol,last,calculate(last,n,j,ns,js,tol),calculate(last,n,j,ne,je,tol),flush=True)
