"""PMC13048877. Enclose the continuous log-curvature sign at selected
abscissae. Pure integer/rational arithmetic, no fit and no clinical use.
Input parameters use the reported diffusion limit of 216 micrometres.
"""
from fractions import Fraction as F
from math import factorial

S = 10**24
H, M = F(139, 100), F(86, 25)
P0, K = 150, F(150, 216**2)
P, Q = F(1, 25), F(7, 10)
D = P + Q


def bracket_core(R):
    if R <= 216:
        return F(0), F(0)
    lo, hi = F(0), F(R)
    for _ in range(84):
        n = (lo + hi) / 2
        if (R-n)**2*(R+2*n) >= 216**2*R:
            lo = n
        else:
            hi = n
    return lo, hi


def pressure(R, n, r):
    return P0 + K*(r*r-R*R+(2*n**3*(1/r-F(1, R)) if n else 0))


def fixed(x):
    return (x*S).__floor__(), (x*S).__ceil__()


def multiply(a, b):
    vals = (a[0]*b[0], a[0]*b[1], a[1]*b[0], a[1]*b[1])
    return min(vals)//S, -(-max(vals)//S)


def exp_minus(u):
    # Alternating degree 15/16 bounds for exp(-u/64), then six squarings.
    if not 0 <= u <= 64*S:
        raise ArithmeticError("Taylor domain")
    v = 64*S
    den = factorial(16)*v**16
    acc = sum((-u)**j*v**(16-j)*(factorial(16)//factorial(j)) for j in range(17))
    a = (acc-u**16)*S//den, -(-acc*S//den)
    for _ in range(6):
        a = multiply(a, a)
    return a


def shells(R, N):
    lo, hi = bracket_core(R)
    a, b = lo, hi
    for i in range(1, N+1):
        c, d = lo+(R-lo)*i**2/N**2, hi+(R-hi)*i**2/N**2
        # Common factor (R-n)/(3N²) cancels in the sign.
        w = fixed((2*i-1)*(a*a+a*c+c*c))[0], fixed((2*i-1)*(b*b+b*d+d*d))[1]
        l, h = max(0, pressure(R, lo, a)), min(P0, pressure(R, hi, d))
        if l > h:
            raise ArithmeticError("pressure order")
        def scale(X, corrected):
            return (H+X)/(M*H+X if corrected else H+M*X)
        yield w, [(fixed(min(scale(l, j), scale(h, j)))[0],
                   fixed(max(scale(l, j), scale(h, j)))[1]) for j in [False, True]]
        a, b = c, d


def plus(a, b):
    return a[0]+b[0], a[1]+b[1]


def sign(grid, model, t):
    mass = loss = second = (0, 0)
    dt, qt = fixed(D*t), fixed(Q*t)
    # Multiplication by exp(lambda*t) leaves log curvature invariant.
    # Cancel that common factor, use lambda frozen at a lower endpoint.
    shift = fixed(-D*F(min(pair[model][0] for _, pair in grid), S))
    def minus(v):
        return -v[1], -v[0]
    for w, pair in grid:
        x = pair[model]
        small, large = multiply(dt, x)
        e = exp_minus(large)[0], exp_minus(small)[1]
        w0 = multiply(w, e)
        v = plus((S, S), multiply(qt, x))
        h = plus(multiply(fixed(D), x), shift)
        qx = multiply(fixed(Q), x)
        hv = multiply(h, v)
        mass = plus(mass, multiply(w0, v))
        loss = plus(loss, multiply(w0, plus(hv, minus(qx))))
        second = plus(second, multiply(w0, multiply(h, plus(hv, minus(plus(qx, qx))))))
    l, u = multiply(mass, second)
    a, b = multiply(loss, loss)
    return '+' if l > b else '-' if u < a else '?'


if __name__ == '__main__':
    points = [0, 6, 12, 20, 40]
    print('diameter | printed | corrected', points)
    for radius in [50, 250, 375, 500, 600]:
        grid = list(shells(radius, 4096))
        result = [''.join(sign(grid, m, t) for t in points) for m in [0, 1]]
        print(2*radius, *result, flush=True)
