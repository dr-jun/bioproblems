# PMC11755617 · Tables 1 and 4, Fig. 3 and appendix · https://pmc.ncbi.nlm.nih.gov/articles/PMC11755617/
import hashlib, json
from pathlib import Path
import sympy as s
R = s.Rational
checks = []
def check(name, value, expected=0):
    difference = s.factor(value - expected)
    if difference != 0:
        raise AssertionError((name, difference))
    checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

# Printed Table 1, exact tenths of one percent. None denotes missing.
rows = [['alirocumab', 666, 751, 860],
        ['canakinumab', 584, 600, 670],
        ['guselkumab', 637, 875, 490],
        ['secukinumab', 667, 780, 660],
        ['tabalumab', 1052, 1010, 570],
        ['ustekinumab', 706, 950, 678],
        ['bevacizumab', 690, 980, None],
        ['ocrelizumab', None, None, None],
        ['risankizumab', 748, 718, 890],
        ['mAb 1', 690, 840, 530],
        ['mAb 2', None, 740, 520],
        ['mAb 3', 590, 430, 400],
        ['mAb 4', 1034, None, None],
        ['mAb 5', 447, None, None],
        ['mAb 6', 425, None, None],
        ['mAb 7', 824, 766, 600],
        ['mAb 8', None, 893, None],
        ['mAb 9', 275, 410, 220],
        ['mAb 10', 330, 750, 90],
        ['mAb 11', None, None, None],
        ['mAb 12', 467, 350, None],
        ['mAb 13', 729, None, None],
        ['mAb 14', 406, 1120, 400],
        ['mAb 15', 452, 831, None],
        ['mAb 16', None, 791, None]]
import mpmath as mp
def ranks(x):
    return [1+sum(t<v for t in x)+R(x.count(v)-1,2) for v in x]
def scatter(u,v):
    return len(u)*sum(a*b for a,b in zip(u,v))-sum(u)*sum(v)
def corr(x,y):
    return scatter(x,y)/s.sqrt(scatter(x,x)*scatter(y,y))
def pred(x,y,u):
    return R(sum(y),len(y))+R(scatter(x,y),scatter(x,x))*(u-R(sum(x),len(x)))
def pvalue(r,n):
    return mp.betainc(mp.mpf(n-2)/2,mp.mpf(1)/2,0,mp.mpf(str(s.N(1-r*r,23))),regularized=True)
for capped in (False,True):
    for i,j,N in [(2,3,14),(1,3,13),(1,2,16)]:
        label=f'pair {i}:{j} capped={capped}'
        paired=[row for row in rows if None not in (row[i],row[j])]
        def values(k):
            return [min(1000,row[k]) if capped else row[k] for row in paired]
        x=values(i);y=values(j)
        check(label+' n',len(x),N)
        rho=corr(ranks(x),ranks(y));r=corr(x,y)
        residual=[b-pred(x,y,a) for a,b in zip(x,y)]
        check(label+' normal intercept',sum(residual))
        check(label+' normal slope',sum(a*b for a,b in zip(x,residual)))
        check(label+' regression identity',sum(z**2 for z in residual)*N,(1-r*r)*scatter(y,y))
        err=null=0
        for k in range(N):
            xt=x[:k]+x[k+1:];yt=y[:k]+y[k+1:]
            assert scatter(xt,xt)>0
            err+=(y[k]-pred(xt,yt,x[k]))**2
            null+=(y[k]-R(sum(yt),N-1))**2
        checks.append(dict(name=label,ok=True,spearman=str(rho),rho=str(s.N(rho,8)),r2=str(s.N(r*r,8)),
          p_t_approx=[mp.nstr(pvalue(u,N),8) for u in (rho,r)],loo_sse_ratio=str(s.N(err/null,8)),
          higher=[row[0] for row,a,b in zip(paired,x,y) if a>b],
          over_1_5=[row[0] for row,a,b in zip(paired,x,y) if 2*a>3*b]))
        if (i,j)==(1,3):
            check(label+' higher',sum(a>b for a,b in zip(x,y)),10)
            check(label+' beyond 1.5',sum(2*a>3*b for a,b in zip(x,y)),2)
check('all raw rat entries above 100%',sum(bool(row[1] and row[1]>1000) for row in rows),2)
check('all raw monkey entries above 100%',sum(bool(row[2] and row[2]>1000) for row in rows),2)

payload = dict(problem_id='rat-predictive-model-clearance-0antib14010002', tool='SymPy', verified=True,
               source_sha256='19fcb8dce3c6f6ec30b801fc000b5d2f76a8da6608bd46f0bf5ae195179122eb', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
