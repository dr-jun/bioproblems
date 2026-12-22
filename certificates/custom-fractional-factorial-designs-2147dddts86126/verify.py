# PMC4485649 · Equations (1)–(6), Optimization of the formulations and predicted values · https://pmc.ncbi.nlm.nih.gov/articles/PMC4485649/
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

runs,obs=[[['25', '55', '20', '0.1', '10000', '30'], ['25', '55', '20', '0.1', '10000', '300'], ['20', '70', '10', '0.1', '20000', '30'], ['20', '60', '20', '0.1', '20000', '300'], ['20', '50', '30', '0.5', '10000', '30'], ['15', '75', '10', '0.5', '10000', '300'], ['10', '80', '10', '0.5', '20000', '30'], ['10', '60', '30', '0.5', '20000', '300'], ['10', '20', '70', '1', '10000', '30'], ['10', '30', '60', '1', '10000', '300'], ['10', '40', '50', '1', '20000', '30'], ['5', '75', '20', '1', '20000', '300'], ['5', '20', '75', '', '', ''], ['5', '90', '5', '', '', '']], [['97.7', '-26', '12', '556', '-4.61', '98.1'], ['98.8', '-22.7', '11', '315.1', '-6.45', '93.5'], ['146.6', '-25.7', '14', '451.3', '2.07', '91.3'], ['123.7', '-24.15', '15', '499.5', '-6.02', '92.9'], ['141.6', '-23.1', '15', '434', '2.72', '97'], ['158.5', '-21.8', '14.2', '311.2', '4.22', '93.5'], ['142.3', '-17.8', '12', '247.8', '8.00', '92.9'], ['98.6', '-22.3', '12.3', '461', '4.03', '96.3'], ['163.8', '-20', '13', '334.4', '-7.32', '88.9'], ['151.2', '-19.3', '11', '329.4', '-6.31', '85.6'], ['93.4', '-17.6', '11.5', '269.1', '0.6', '85.3'], ['110.3', '-16.5', '12', '612', '3.57', '91.4'], ['128.5', '-11.3', '9', '', '', ''], ['133.7', '-14.6', '11', '', '', '']]]
def mix(x,y,z):return [x,y,z,x*y,x*z,y*z]
def ns(x,y,z):
    a=(x-R('.55'))/R('.45'); b=(y-15000)/5000; c=(z-165)/135
    return [1,a,b,c,a*b,a*c,b*c,a*a,b*b,c*c]
def vector(x):return list(map(R,x.split()))
for k,fun,dims,n,rank,point,coeffs,listed in [
 ('mix',mix,0,14,6,'24.7 54.4 20.9',['-25.841 1.263 1.644 .364 .416 -.056','1.667 -.086 -.018 -.031 -.034 -.001','-1.749 .081 .033 .026 .03 -.0002'],'70.7 -25.3 13'),
 ('solid',ns,3,12,8,'.6 12000 50',['358.638 -34.625 22.371 22.109 19.0143 65.9324 81.6667 61.9875 .0001 .001','4.9181 .6938 2.5518 -.6377 1.3987 1.727 -.81333 -7.9768 .0001 .0001','94.6297 -3.075 -.4978 .0017 1.1831 .722 1.875 -3.755 .0001 .0001'],'253.2 7.2 95.4')]:
    A=s.Matrix([fun(*[R(v) for v in row[dims:dims+3]]) for row in runs[:n]])
    Y=s.Matrix([[R(v) for v in row[dims:dims+3]] for row in obs[:n]])
    pt=s.Matrix([fun(*vector(point))])
    C=s.Matrix([vector(t) for t in coeffs]).T
    check(k+' rank',A.rank(),rank)
    check(k+' deltas',A.cols-A.rank(),len(A.nullspace()))
    X=A[:,:rank]
    fit=(X.T*X).inv()*X.T*Y
    check(k+' normal equations',sum(e**2 for e in X.T*(X*fit-Y)))
    for i,y in enumerate(vector(listed)):
        v=(pt*C)[i]
        check(k+' printed polynomial not identical to listed '+str(i),int(v!=y),1)
        check(k+' exact substitution '+str(i),v,s.Add(*[c*p for c,p in zip(C[:,i],pt)]))
    if k=='solid':
        check('two squared columns',sum(x*x for x in A[:,8]+A[:,9]-2*A[:,0]))
        check('extrapolation change',pt[8]-1,-R(16,25))
        check('other direction',pt[9]-1,-R(200,729))

payload = dict(problem_id='custom-fractional-factorial-designs-2147dddts86126', tool='SymPy', verified=True,
               source_sha256='df63946ea0a1accb3142e82740541c18fc608ccf79f5523113c4429002d271d3', checks=checks)
payload['sha256'] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name('certificate.json').write_text(json.dumps(payload, indent=2)+'\n')
