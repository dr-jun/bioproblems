# Track B • Six mathematical questions in oncology and pharmacology

**18 December 2026 · v1.0.0**

These are mathematical results about the models in the cited editions. They make no treatment recommendations. The source links, exact seed questions, target locations and source digests accompany the records. The status of each record concerns its mathematical question. Only the first paper explicitly labels its target a conjecture. The other entries include verification of known results and tests of published claims.

Each argument below is part of the proof. Lean checks specified implications and witnesses. SymPy checks algebra and, in §3, rigorous rational bounds. The arguments involving analytic trajectories, comparison of rational functions, count laws, optimal control and parabolic regularity are written mathematics. There is no claim of end-to-end formalization, independent review or priority.

## 1. What survival identifies at any number of stages

[Brouwer, Meza & Eisenberg, Eq. (6), Definition 1 and Conjecture 1](https://pmc.ncbi.nlm.nih.gov/articles/PMC5472511/). **Proved in the stated generic structural sense.** We keep the fixed initial values in Eq. (6). In particular, the argument does not require experiments with freely chosen initial conditions.

Put $m=n-1$ for fixed $n\ge3$, $a_i=\alpha_i$, $b_i=\beta_i$, $u_i=\mu_i$, $u_0=\nu X$. Let $x_1,\ldots,x_m$ be the hidden states, all initially 1. Write $x_{m+1}=0$. Survival $s$ is initially 1 and

$$
-s'/s=u_0(1-x_1),\qquad
x_i'=a_i x_i^2-(a_i+b_i+u_i)x_i+b_i+u_i x_i x_{i+1}.
$$

Rates are time independent and nonnegative. The unit cube is forward invariant by the face signs. Survival is positive at every finite time. A trajectory on any time interval of positive length suffices by analyticity. We prove that for almost every true parameter, against **any** competing admissible vector of the same length, the survival curves agree if and only if these coordinates agree:

$$
(a_i,b_i)_{1\le i<m},\quad (u_i)_{0\le i\le m-2},\quad
(p,q,d)=(u_{m-1}u_m,a_m u_m,a_m-b_m-u_m).
$$

**Sufficiency and the dimension.** With $z=u_{m-1}(1-x_m)$ the penultimate equation is $x'_{m-1}=a_{m-1}x_{m-1}^2-(a_{m-1}+b_{m-1})x_{m-1}+b_{m-1}-x_{m-1}z$ and $z'=p+dz-(q/p)z^2$, $z(0)=0$, whenever $p>0$. Uniqueness gives sufficiency. The last four parameters can be recovered given one free positive $u_m$, as $u_{m-1}=p/u_m$, $a_m=q/u_m$, $b_m=q/u_m-u_m-d$. This is an open coordinate chart on the positive interior. The second free parameter splits the product $\nu X$. Thus the listed $3n-3$ independent coordinates exhaust the information once necessity is shown. Every function constant on generic observational fibres factors through the list, and the rational section with the two free coordinates gives the same assertion for the field of rational invariants.

**Why coefficient comparison is valid for a single curve.** For each finite degree $D$, consider all monomials in the hidden states of total degree at most $D$. The entries of their matrix of derivatives at time zero are polynomials in the rates by repeated differentiation. At the specialization $a_i=b_i=0$ take the positive $u_i$ linearly independent over the rationals. Starting with $x_m=e^{-u_m t}$, induction gives

$$
x_i(t)=\exp(-u_i t+u_i\int_0^t x_{i+1}(s)\,ds)
       \sim C_i e^{-u_i t},\qquad 0<C_i<\infty.
$$

Integrability follows at each step. Distinct monomials have distinct decay exponents, so a nonzero linear combination cannot vanish identically, by its slowest term. Analyticity implies independence of the infinite jets at zero. Some finite square minor is therefore nonzero at this specialization, hence is a nonzero polynomial on parameter space. Outside its null set the same independence holds. Taking the union of these exceptional sets over integer degrees still gives measure zero. This proves algebraic independence of the hidden functions over the real constants for almost every true parameter. Equivalently, for the rational comparisons below one can bound the required degree for fixed $m$ by performing the finite elimination symbolically before specializing. This argument avoids any assumption that a formal input-output equation already has uniquely recoverable coefficients.

**Triangular reconstruction.** Take such a true vector with strictly positive rates. Use hats for rival rates and $Z_i$ for rival states. No rival $\hat u_i$ can vanish. A zero transition leaves the upstream states identically one and survival constant. With positive transitions, $1-x_m$ starts increasing and the positive deficits propagate backward, either by variation of constants or successive leading Taylor terms. Equality of hazards gives $Z_1=1+(u_0/\hat u_0)(x_1-1)$. Let $D$ now denote the true polynomial derivation. Reconstruct

$$
Z_{i+1}=\frac{DZ_i-\hat a_i Z_i^2+(\hat a_i+\hat b_i+\hat u_i) Z_i-\hat b_i}{\hat u_i Z_i}.
$$

All denominators are nonzero near the initial point. Inductively $Z_i=A_i x_i+B_i$, where the coefficients are rational in earlier variables only and $A_i\ne0$. Only differentiation of $x_i$ introduces $x_{i+1}$, so

$$
A_{i+1}=\frac{u_i A_i x_i}{\hat u_i Z_i}.
$$

The terminal rival differential equation is an identity of rational functions by the jet argument, including for a rival chosen after seeing the true parameter.

**Rigidity at the terminal pair.** Write $x=x_m$, $y=x_{m-1}$, $a,b,u$ for the last three rates, $c,d_0,v$ for the penultimate ones. Put $Z_m=Sx+B$, $Z_{m-1}=Ly+H$. Then $S=vLy/(\hat v(Ly+H))$. In $D$ the only earlier-variable derivative involving $x$ is $vyx\partial_y$. In particular $vy\partial_y S=S(v-\hat v S)$. The coefficient of $x^2$ in the last equation is

$$
Sa+S(v-\hat v S)=\hat a S^2.
$$

Thus $S=(a+v)/(\hat a+\hat v)$ is a positive constant. Evaluating the slope identity as a polynomial in $y$ yields $H=0$, $v=\hat v S$, $a=\hat a S$. Substitution of $Z_{m-1}=Ly$ into the reconstruction formula shows

$$
B=P/y+Q+Ry,\qquad P=(L d_0-\hat d_0)/(\hat v L).
$$

Indeed $DL$ is at most affine in $y$, and $P,Q,R$ depend only on variables before $y$. This includes $m=2$, with no earlier variables. The coefficient of $x/y$ in the terminal equation gives $-vP=2\hat a SP$, forcing $P=0$. Since $d_0>0$, $L=\hat d_0/d_0$ is constant, hence one by the initial condition. Now $Q,R$ are constants and $\hat v R=c-\hat c$. Coefficients of $xy$ and $y^2$ give

$$
vR=2\hat a SR,\qquad Rc=\hat a R^2.
$$

If $R\ne0$, then $\hat v=2\hat a$, $c=\hat a R$ and $\hat c=-c<0$, impossible. This also handles the resonant rate ratio. Therefore $B=1-S$ by the initial value and $Z_{m-1}=y$. In the variable $1-x$ the terminal equation is $w'=u+(a-b-u)w-aw^2$. Comparing it with the equation for $S w$ gives $\hat u=Su$ and identical drift. This identifies exactly $p,q,d$ and both penultimate birth and death rates.

**Earlier stages.** If $Z_{i+1}=x_{i+1}$, the slope identity forces $u_i=\hat u_i$ and $B_i=0$ by comparing coefficients in $x_i$. The constant term of $D(A_i x_i)$ in $x_i$ is $A_i b_i$ because $DA_i$ is at most affine in $x_i$. Thus $A_i b_i=\hat b_i$, so $A_i$ is constant and equals one initially. Comparing quadratic terms gives $a_i=\hat a_i$. Descend to $i=1$, then use the hazard to recover $u_0$. No descent is needed when $n=3$. The null set excluded by Definition 1 includes zero true rates. A broken mutation chain gives constant survival and illustrates why a pointwise assertion on the entire closed orthant would fail.

**Display audit, independent of the conjecture.** In PMC XML Eq. (11), the drift term should contain $x'x$, not $x''x$. Substituting $1-x_1=-x'/(u_0x)$ yields $xx''+u_0u_1 x^2-(a_1-b_1-u_1)xx'-(1+a_1/u_0)(x')^2=0$. At unit rates the printed residual at zero is $-1$. In Eq. (12) the same minus sign appears twice. The roots with sum $-d$ and product $-a_1u_1$ require opposite signs on the radical. For $d=1,a_1u_1=2$ the pair is $(-2,1)$. Theorem 2 lists $n+1$ entries while printing a count of $n$. The chart above shows independence of those entries as parameter functions. This counting check does not require a global identifiability assertion for the restricted model.

**Verification boundary.** MSCEChainIdentification checks the coefficient implications, including the resonant case, backward step, induction rule, chart and displayed corrections. Its Rows interface takes the coefficient equations and the indicated conditional consequences as hypotheses. For the Laurent step the scalar $L$ in the Lean interface can be evaluated away from poles at arbitrary earlier coordinates. Once $P$ vanishes identically the residue relation evaluated at the initial point gives $d_0=\hat d_0$, since $L(1,\ldots,1)=1$. The response and quadratic comparisons use this post-residue specialization. The derivation of that interface, jet independence and interpretation of identifiability are proved here. SymPy checks the Laurent identities and a separate degree-one jet minor at six stages. That minor alone cannot establish arbitrary depth.

## 2. The purported Hopf return under dexamethasone clearance

[Brummer et al., Eqs. (1)–(10) and Fig. 5](https://doi.org/10.1371/journal.pcbi.1009504). **Disproved.** Keep $b=\rho/K>0$, $k=\kappa_1>0$, $l=\kappa_2>0$. At frozen drug concentration let $r=\rho-c_0 D$, $d=\theta+c_3D$ with either sign allowed. Expansion before division in (4) gives the regular field $x'=x(r-bx-ky)$, $y'=y(lx-d)$ even when $r=0$. The coexistence branch satisfies $x=d/l$, $y=(r-bx)/k$. It is strictly positive exactly for $d>0$ and $lr>bd$. At each such point the characteristic polynomial is

$$
z^2+bxz+klxy.
$$

Its two roots have strictly negative real parts, including the repeated-root case. The discriminant is negative exactly when $r/d>b/l+(b/(2l))^2$ in that region, consistent with (10). This is a focus test. At $lr=bd$ the branch meets the axis and an eigenvalue is zero. At $d=0$ both eigenvalues of this branch vanish, and $x=0$ is a line of equilibria. For $d<0$ the branch lies outside the positive quadrant. Even on the signed continuation, a nonzero imaginary root would force $x=0$ by its imaginary part, and then its real part would be $-\omega^2\ne0$. There is no Hopf point. The drug may remove positive coexistence, but cannot destabilize a still-positive frozen coexistence equilibrium by this mechanism.

The divergence after division by $xy$ is $-b/y<0$ throughout the simply connected positive quadrant, excluding a frozen limit cycle. Axis dynamics are scalar. In the original autonomous system $D'=-\sigma D$, $\sigma>0$, a periodic solution requires $D=0$, and at equilibria there is just one extra eigenvalue $-\sigma$. Following a moving frozen zero is generally not a solution. This covers both the time-as-parameter test and the actual decaying system. Transient oscillations and the reported measurements are separate issues.

Two local corrections follow directly. The signs in the paragraph following Table 2 are reversed relative to (1)–(2). A positive coefficient subtracts from the corresponding per-capita rate. The origin has eigenvalues $r,-d$, and the tumour-only state has $-r,lr/b-d$. Thus the “never stable” statement fails, for example at $r=-1,d=1$ for the frozen origin and $r=b=l=1,d=2$ for the tumour-only state. The former is realized by $\rho=K=1,c_0=2,D=1,c_3=0,\theta=1$.

DexCoexistenceSpectrum proves the spectral tests, the focus threshold, the boundary identities, the sign change and the divided field. SymPy differentiates the full vector field and checks the block factorization. The dynamical interpretation and divergence argument are given above.

## 3. Last equality can select an earlier first resistance event

[Vakil & Trappe, Eqs. (7)–(12)](https://doi.org/10.1002/2211-5463.13129). **Disproved as an equivalence of optimizations.** The definition preceding (12) concerns emergence, whereas (12d) merely requires equality. The following constructed instance separates the optimizing doses. It uses the general model and makes no claim about the Table 2 numerical optimum.

Let $t_0=0,t_f=8,N=1,\tau_{min}=4$, so the single integer dosing time is forced to 4. Take $8\le D\le10$, $\kappa=1$, $K_{l0}=1.01$, $K_{l1}=0.01$, $u=u_{01}=10^{-6}$, $d_0=1$, $d_1=2+u$, $\lambda_0=\lambda_1=1$, $R_0=4$, $\alpha=1$, initial cells $(2,1)$ and no pre-existing drug. These are dimensionless mathematical witnesses under the linear drug law. Scaling doses down and both sensitivities up inversely leaves the dynamics unchanged. The total cannot cross 4 from below as its derivative there is negative. Both populations stay positive by their scalar integrating factors, so the ratio is defined throughout.

The common nutrient term cancels from $r=x_1/x_0$, giving $r'=(c-1)r+u$. Before the dose $r=u+(1/2-u)e^{-t}<1$. For elapsed time $s=t-4\in[0,4]$, put $a=r(4)$ with the argument here in calendar time. Then

$$
H_D(s)=D(1-e^{-s})-s,\qquad R_D(s)=e^{H_D(s)}\left(a+u\int_0^s e^{-H_D(w)}dw\right).
$$

This is jointly continuous and strictly increasing in dose for each $s>0$ by comparison of the exponent differences $H_D(s)-H_D(w)$ for $w<s$. The certificate proves $R_8(2)>6/5$, $R_8(4)<1/2$, $R_{10}(4)>3$. It bounds the integral between zero and $s e^s$ and encloses each nonnegative exponential by a rational Taylor sum through degree 38 and a geometric bound on its tail.

Some unique $D_*>8$ has equality at the horizon, attaining the largest possible equality time. Every optimizer of (12) therefore uses that dose. Yet dose 8 first hits one before elapsed time two, and every higher dose hits one strictly earlier. In particular the event precedes the terminal equality even if the latter happens to be a downward passage. All first contacts are genuine upward crossings, since $D e^{-s}>1$ until elapsed time two for $D\ge8$ ($e^2<8$). Dose 8 uniquely maximizes time to the first event. If (12d) is **defined** to include the first-passage restriction, the defect disappears. An explicit repair is $x_1(t)<x_0(t)$ for every earlier time, coupled with the first equality and a stated censoring rule when there is no event. For a strict overtake definition one also has to exclude a tangency.

The small-concentration linearization after (8) needs Hill exponent one for a nonzero finite slope. With exponent two and unit constants the response divided by concentration is $c/(1+c^2)\to0$. For exponent one the exact linearization error is $E_{max}c^2/[K(K+c)]$.

ResistanceFirstCrossing proves the time constraint, ratio identity, first-hit existence and optimizing-dose reversal from continuity, order and the three signs. Extend elapsed time by clamping to the closed interval for the continuous real-line interface. The differential-equation solution and comparison supply those hypotheses. The certificate supplies the signs.

## 4. Delayed immune treatment with a normal-cell floor

[Rihan et al., Eqs. (15)–(16), Theorems 5–6 and (33)–(37)](https://pmc.ncbi.nlm.nih.gov/articles/PMC4147205/). **Partial for the full control problem.** Theorem 6 has a genuine counterexample even with a feasible, uniquely optimal continuous control. For the existence statement take (16) literally as a box in essentially bounded functions on a finite horizon. The separately specified piecewise-continuous class in (34) is addressed below.

**Existence under feasibility.** With continuous nonnegative histories, positive rate constants, positive quadratic costs and bounded nonnegative controls, $u$ is bounded by its linear equation. For positive delay, work successively on intervals of length at most the delay. The delayed forcing of the effector equation is bounded on each by the preceding interval, so its linear current equation gives a uniform absolute bound on $E$, even if it becomes negative. The other two cell equations preserve nonnegativity by their multiplicative form and admit exponential upper bounds from this estimate. For delay zero the effector equation has nonnegative input and its per-capita growth is bounded above by $\rho$, giving the same conclusion. Inductively this gives uniform bounds on solutions and derivatives over the whole finite horizon. Local existence and uniqueness follow by the method of steps with locally Lipschitz state dependence and measurable bounded input.

From any maximizing sequence extract controls converging weakly in $L^2$ within the closed convex boxes and uniformly convergent states by equicontinuity. In the integral equations the delayed states converge uniformly including the fixed history, and the controls enter additively, so weak convergence suffices. The floor $N\ge3/4$ is closed. The negative squared norms are weakly upper semicontinuous. A nonempty feasible set therefore admits a maximizer for (15)–(16) and for the measurable relaxation of (33). No pointwise positivity of the delayed forcing was assumed.

**A terminal contact witness.** For (15) take $F=t_f=1/100$, $\tau=1$, $a_1=2,a_2=3,a_3=1$. Set remaining positive parameters, the cost weight and the control cap to one, including $n=\mu=1$ to neutralize the change of symbol in (28). Use constant histories $(E,T,N,u)=(0,1,N_0,0)$, $3/4\le N_0\le4/5$. Then the delayed terms vanish. Writing $q=1-e^{-u}$,

$$
E'=1-(1+2q)E,\quad (\log T)'=1-T-E-N-3q,\quad (\log N)'=1-N-T-q.
$$

We have $0\le E\le F$, $T,N\le1$, $T\ge e^{-6F}>0.9$, $N\ge (3/4)e^{-2F}>0.7$. Hence $N$ decreases strictly. For zero infusion the lower starting endpoint ends below the floor, while the upper one ends above it. Continuous dependence gives a starting value with $N(F)=3/4$ and strict slack at all earlier times. Fix it.

Compare an arbitrary infusion against zero using differences in that order. Write $Q=\int_0^F q$ and let $L$ be the larger uniform norm of the differences of the two log populations. Since both populations are at most one, each absolute population difference is at most $L$. The linear effector equation gives $|\Delta E|\le2Q$. Integrating the log equations gives

$$
L\le2FL+4Q,\qquad \Delta\log N(F)\le 2FL-Q.
$$

Feasibility requires the latter difference to be nonnegative, forcing $Q=L=0$. Thus $u=0$ and the only possible infusion is zero almost everywhere.

**Failure of the claimed necessary conditions.** In (25) the prescribed multiplier is zero almost everywhere for this optimum. All future terms vanish. With $h=F-t\downarrow0$, the zero terminal data and (30) give $\lambda_1=h+o(h),\lambda_2=-h+o(h),\lambda_3=o(h),\lambda_4=o(h)$. The printed fourth derivative is $-(2E(F)+3T(F))h+o(h)$, forcing $\lambda_4>0$ just before the endpoint by integration backward. Formula (32) would then prescribe strictly positive infusion on an interval. This contradicts feasibility. Correcting the sign on the effector contribution still gives a negative derivative coefficient $2E(F)-3T(F)<0$. Adding a lower clamp cannot fix this example.

For clarity, the fourth adjoint contribution from $-\partial_u H$ is $e^{-u}(a_1 E\lambda_1+a_2 T\lambda_2+a_3 N\lambda_3)+d_1\lambda_4$. The box maximizer of $pv-Bv^2/2$ is $\max(0,\min(v_{max},p/B))$ for $B>0$. At $p=-1,B=v_{max}=1$ the printed upper clamp alone returns an illegal value. A pure state constraint can carry a terminal multiplier, which the indicator density misses. The same counterexample applies to the stated $s_1=0$ reduction of the two-control formula, where the optimal second input is zero by its cost.

**Positive immunotherapy with piecewise-continuous input.** This second, independent counterexample tests (33)–(37) without setting the immune input gain to zero. Use the same numbers, with $s_1=B_w=w_{max}=1$. Shoot anew with $v=0,w=1$. The previous estimates still hold with $E\le2F$, so there is an initial $N_0$ giving strict slack up to a terminal contact. Denote this reference trajectory by bars. It is feasible. For an arbitrary competitor, $G=\bar E-E\ge0$ follows from $G'=-G+(1-w)+2qE$. Put $X=\log T-\log\bar T$, $Y=\log\bar N-\log N$. By the exponential mean-value formula $T-\bar T=a X$ and $\bar N-N=bY$ for measurable $0<a,b\le1$. Subtracting the equations gives

$$
X'=-aX+bY+G-3q,\quad Y'=aX-bY+q,\quad (X+Y)'=G-2q.
$$

Set $A(t)=\int_0^t G$, $Q(t)=\int_0^t q$, and $K(t)=\exp(-\int_t^F(a+b))\in[1-2F,1]$. Solving $Y'=-(a+b)Y+a(A-2Q)+q$ yields

$$
Y(F)\ge (1-2F)Q(F)-2FQ(F)+\int_0^F K(t)a(t) A(t)\,dt.
$$

Feasibility gives $Y(F)\le0$. Both nonnegative contributions must vanish, hence $v=0$, $G=0$ and $w=1$ almost everywhere. Thus the unique optimum has a continuous representative, even within the literal class (34). Equation (37) instead prescribes $w$ tending to zero because its absolutely continuous $\lambda_1$ has terminal value zero. No change of its value at the endpoint repairs an interval contradiction. The proof also identifies the coefficient mismatch between (15c),(33c) and (28),(35). Their tumour interaction terms differ by $(\mu-n)ET$, nonzero for $n=1,\mu=2,E=T=1$. Consistent differentiation uses $n$ from the defining state equations. Neither example relies on this mismatch.

DelayedChemoConstraint proves the exposure obstruction, endpoint sign inequalities, box rule with a quadratic gap and abstract compact attainment. SymPy checks the derivatives and comparison constants. The shooting and compactness arguments are given here. These examples disprove both published optimality systems. They do not establish general attainment for every feasible two-input problem in the smaller piecewise-continuous class of (34). Weak compactness alone does not ensure that regularity.

## 5. Identifiability of the mature-cell count process

[Chafaï & Concordet, transition law and identifiability subsection](https://arxiv.org/abs/math/0412193). **Solved.** The noninjectivity is already noted in the paper. Here is a complete observational equivalence criterion, including inactive intervals and a restriction on the proposed unit-input normalization.

Use the whole forward count law conditional on $N_0=m$, allowing any fixed finite $m\ge0$. Keep the paper's positive finite transit time $\tau=1/\rho$, nonnegative bounded piecewise continuous killing rates and locally integrable nonnegative Poisson intensity. Define the observed arrival intensity for calendar time $t\ge0$ by

$$
b(t)=\lambda(t-\tau)\exp\left[-\int_0^\tau g(t-\tau+w,\rho w)\,dw\right].
$$

Two models have the same conditional law **if and only if** they have equal $b$ almost everywhere on the forward half-line and equal mature death rate $\mu$ almost everywhere on the set where the common mean count is positive. The latter set is the full half-line when $m>0$. With $m=0$ it is the set of $t$ with $\int_0^t b>0$, possibly empty. If all initial counts are compared simultaneously, use the full half-line.

Indeed the transition from count $j$ at $s$ to time $t$ is a binomial with survival $p=\exp(-\int_s^t\mu)$ plus an independent Poisson count with mean $B=\int_s^t b(w)\exp(-\int_w^t\mu)\,dw$. This follows by independent thinning and translation of the Poisson arrivals, and survival of existing mature individuals. For any $s$ of positive mean some $j>0$ has positive probability. Conditional mean minus variance equals $jp^2$, so the joint law determines $p$ for all later $t$, then $B$. Taking logs identifies the integrals of $\mu$ on the active interval. A countable sequence of starting times decreasing to its left endpoint suffices. The unconditional mean given the initial count satisfies $M'=b-\mu M$ almost everywhere, which recovers $b$ even on the zero-mean interval. Conversely on that initial empty interval there are no individuals to kill and no arrivals almost everywhere. The kernels on the remaining interval agree, proving equality of all finite-dimensional distributions and hence the count path law. Finite bounded killing rates prevent a positive mean from returning to zero in finite time.

For fixed transit time, equal effective input is exactly the compensation law $\lambda'=\lambda\exp(G'-G)$ for the two integrated losses. Unit input is impossible at effective intensity greater than one or zero on a positive-measure set. For instance $\lambda=2,g=0$ cannot be represented by nonnegative killing with unit input. The pointwise finite-loss criterion is $0<b\le1$. For a bounded piecewise continuous realization one must also respect the rate class. If $-\log b$ has a bounded nonnegative piecewise continuous representative on the observed domain, one realization for $0\le y<1$ is $g(v,y)=-\log b(v-y/\rho+\tau)/\tau$, extending $b$ outside the observed domain by one. At $y=1$ set the mature rate separately. This construction requires that the resulting function belong to the prescribed regularity class. The specific subtraction formula can produce negative rates even when a different representative works. At transit time one take constant input two, zero killing on the first half and killing $2\log 2$ on the second half. The effective input equals one. Subtracting $\log 2$ would give a negative rate on the first half, whereas zero killing throughout works at unit input. With constant input one and zero immature killing, changing $\tau$ alone leaves the arrival rate unchanged. With input two and integrated loss $\log 2$ the same arrival rate is obtained again.

MaturationLawFibres checks moment inversion, the empty case, compensation, the shift identity and the exact pointwise normalization criterion. SymPy checks generating-function derivatives and the integrating factor. The path-law argument and almost-everywhere interpretation are above.

## 6. Existence of a spatially distributed chemotherapy optimizer

[Yin, arXiv:2212.05146, Theorem 4.1](https://arxiv.org/abs/2212.05146). **Disproved for the displayed constraints.** The linear integrals in H(4.1) need not imply feasibility of the squared integrals in (4.1), even allowing arbitrary control cost.

Use the interval $(0,4)$, horizon one, homogeneous Neumann conditions and all diffusion coefficients one. Take $N_0=I_0=1/4$, $T_0=U_0=0$, $s=1/4$, $b_1=4$, and all remaining reaction parameters and the penalty weight one. Set $a_0=b_0=1/2$. A permitted gate is zero below zero, one above $\delta=1/100$, and $3z^2-2z^3$ for $z=y/\delta\in[0,1]$. These data satisfy H(2.1)–(2.4) for bounded nonnegative inputs. Both initial masses are one, and $a_0$ is also the cutoff in the drug equation.

For every control the constant state solves all four equations. The gate vanishes since $N-a_0=-1/4$. This is the unique state under the bounded nonnegative hypotheses by uniqueness, or by the argument below. For the broader signed $L^2$ reading of §4 the same conclusion holds in one space dimension. For any energy solution the drug source is bounded in absolute value by $|v|$. The Neumann heat semigroup on this interval maps $L^2$ to $L^\infty$ with norm at most $C(1+t^{-1/4})$ for $0<t\le1$, directly by Cauchy–Schwarz in the cosine expansion and the Gaussian sum bound. This kernel is square integrable in time, so the drug is bounded. The cell variables remain nonnegative by the inward reactions at zero and are bounded by scalar comparison, first for immune cells using $T/(1+T)\le1$, then by the logistic bounds. Equivalently these comparisons may be applied to local truncated solutions and continued with these bounds.

For two bounded solutions write $W$ for the vector difference. All non-gate reactions are Lipschitz on the bounded range. The only remaining term in the energy inequality is bounded at each time by

$$
C\|v(t)\|_2\|W_N(t)\|_\infty\|W_U(t)\|_2
\le \tfrac12\|\partial_x W_N(t)\|_2^2+
 C'(1+\|v(t)\|_2^2)\|W(t)\|_2^2
$$

using the interval Sobolev inequality and Young's inequality. Gronwall yields uniqueness. One can also obtain uniqueness directly for energy solutions without using upper cell bounds: the tumour equation with zero initial data has a one-sided linear upper bound for nonnegative populations, then the normal logistic term has a one-sided Lipschitz bound and the immune equation is linear.

Thus H(4.1) holds exactly at the central values $1,1$, while both squared integrals are $4(1/4)^2=1/4<1/2$. There is no feasible control. The same obstruction holds if §4 retains the stricter nonnegative bounded controls throughout. A single threshold at the smaller of two unequal requirements also fails in general. For floors one and two it accepts two unit masses, although the second falls short.

**A sufficient repaired theorem.** On a bounded interval with the displayed bounded coefficients, a Lipschitz gate in $[0,1]$, fixed box $0\le v\le M$, regular nonnegative initial data and a strictly positive penalty, assume a feasible baseline for both actual squared constraints. A sufficient test from linear data is $(\int_Q f)^2\ge |Q|\,c_f$ separately for $f=N,I$ with the corresponding floor $c_f$, by Cauchy–Schwarz. Use $\min(\int_Q N^2-c_N,\int_Q I^2-c_I)\ge0$.

A minimizing sequence has weakly convergent controls in the closed box. The comparison estimates are uniform, and testing the equations by the states gives uniform $L^2_t H^1_x$ bounds with time derivatives bounded in $L^2_t H^{-1}_x$. Compactness in space-time $L^2$ follows by finite-mode projection, since high cosine modes have uniformly small tails and each low coefficient is bounded in time $H^1$. The same projections give weak terminal convergence. Strong convergence passes the bounded reactions and the gate against bounded test functions paired with weak controls, and preserves both squared integral floors. The squared terminal norm and control norm are weakly lower semicontinuous. The limit attains the minimum. This is a sufficient repair, with extra assumptions stated explicitly.

ChemoGateFeasibility checks the closed-gate reactions, failure of the mass test, separate floors, sufficient inequalities and the abstract compact minimum. The companion certificate checks the rational witness. The PDE uniqueness and compactness arguments belong to this note.
