# Growth bounds, optimal controls and hidden resistance in eight tumour models

BioProblems Track B · 18 December 2026 · v1.0.0

The catalogue questions were fixed before the proofs. They include article summaries as well as an inverse problem. The source links below specify the versions evaluated. A refutation concerns a mathematical assertion with its stated hypotheses. It makes no claim about the experimental data. These are model results, with no treatment recommendation, external peer review or priority claim.

Lean checks the components named in each section, including a complete unbounded homogeneous trajectory in §1. The companion SymPy scripts check exact identities and witnesses. The analytical arguments, including passage to a limit of controls, appear here. No finite list of simulations supplies those arguments.

## 1. A positive unbounded solution of the vascular system

[Can, Eq. (8), Theorems 3.1–3.2 and 4.1–4.3](https://pmc.ncbi.nlm.nih.gov/articles/PMC13087137/) · [Algorithm 1 as printed](https://pmc-oa-opendata.s3.amazonaws.com/PMC13087137.1/41598_2026_41810_Figa_HTML.jpg)

**Disproved.** The assertion combining nonnegativity, uniform boundedness and numerical stability fails on the paper's own domain. Take order one, zero treatments, $d=1$, $b=4$, $\lambda=2/\log 2$ and any positive diffusivities. On the stated Neumann square put $V=e^t$, $K=2e^t$ everywhere. Both Laplacians and both normal derivatives vanish. The first reaction equals $2V-V=V$, the second $4V-K=K$. The initial values are positive. Both components exceed any prescribed finite bound. This also leaves the proposed invariant square starting at $(1,2)$ with upper face 2. This example does not contradict positivity.

**Sharp repair for positive solutions.** Let $d,\lambda,b>0$ and $r=\exp(d/\lambda)$. For nonnegative bounded continuous treatments, positive classical solutions on the no-flux square satisfy the following comparison whenever $b\le dr$:

$$
B=\max(\|V_0\|_\infty,\|K_0\|_\infty/r),\qquad 0<V\le B,\quad 0<K\le rB .
$$

Indeed at $V=B$, $K\le rB$ gives $\lambda\log(K/B)\le d$. At $K=rB$, $V\le B$ gives $bV-drB\le0$. For a strict first-contact proof replace $B$ by $B+\epsilon(1+t^\alpha)$, whose Caputo derivative is positive for $0<\alpha\le1$. At a first upper contact the derivative of the difference from the barrier is nonnegative and the Laplacian nonpositive (even reflection at the flat Neumann edges, including corners). For orders below one the derivative sign follows by integration by parts in the Caputo integral, since the endpoint value dominates all preceding values at that spatial point. This contradicts strictness. Let $\epsilon$ tend to zero.

For strictly positive continuous initial states, on any fixed finite interval choose a small constant $c>0$ below both minima and set $w=c E_\alpha(-L t^\alpha)$, with $L>d+\sup(u_1+u_2)$. This scalar relaxation is positive by the same first-zero argument. At a first lower contact with either component, the other is at least $w$, so the corresponding reaction exceeds $-Lw$. This proves the lower bound while the solution exists. At $K=0<V$ the printed logarithm is undefined. A result for arbitrary zero data would need a solution convention there.

Conversely if $b>dr$, there is a unique $s>r$ with $\lambda s\log s=b$ by strict increase to infinity. Then $K=sV$, $V=E_\alpha((\lambda\log s-d)t^\alpha)$ solves the homogeneous untreated problem in the Volterra sense. Termwise fractional integration of the power series $E_\alpha(x)=\sum_{j\ge0}x^j/\Gamma(1+j\alpha)$ verifies this directly. Its first two terms alone force divergence. Thus the threshold is sharp for an all-data bound on positive solutions. The order-one counterexample also satisfies the classical definition at zero.

**Weight audit.** Algorithm 1 prints the centered second difference of $j^{\alpha+1}$ even at index zero. At order one half this uses $(-1)^{3/2}$, which is nonreal. At order one all printed corrector weights are 2. On $y'=1$ this adds $2h$ on the first step and gives $2nh$ rather than $nh$ after $n$ steps for zero initial data. This contradicts Theorem 4.2 under its own Lipschitz assumptions. For clarity, the literal scalar order-one linear test with $z=h\lambda_{test}$ gives $y_{n+1}=(1+z)P_n$ and $P_{n+1}=(1+z+z^2)P_n$ for $P_n=y_0+z\sum_{j=0}^n y_j$. Its stability polynomial differs from that of the repaired scheme.

**Corrected scheme.** Integrate the linear interpolant of the right-hand side on each interval against the kernel in (9). With the printed common factor $h^\alpha/\Gamma(\alpha+2)$ the new endpoint weight is 1, the interior weight at node $j$ is the printed second difference at index $n+1-j$, and the initial weight is $n^{\alpha+1}-(n-\alpha)(n+1)^\alpha$. These follow by integrating the two linear hat functions on each panel. In particular at order one this gives the trapezoidal corrector using the explicit predictor. For the scalar test it has multiplier $R=1+z+z^2/2$. Strict decay is exactly $|R|<1$, equivalent on the real axis to $-2<z<0$. At $z=-1/100+9i/10$ the paper's step condition holds but $|R|>1$. Thus repairing the weights still does not validate Theorem 4.3 on its complex test domain. Even with repaired weights the continuous forcing $f(t,y)=\sqrt t$ gives first-step error $h^{3/2}/6$ at order one, excluding the claimed uniform order two under continuity in time alone. For the Volterra problem itself, Picard iteration with Lipschitz constant $L$ has $k$th-iterate bound $L^kT^{k\alpha}/\Gamma(1+k\alpha)$ in sup norm by convolution, so some iterate contracts. This supports the continuous existence statement independently of the numerical claims.

Lean checks both differential equations, unboundedness, barrier signs, first step and corrected gain. SymPy checks the general ray and critical coefficients as well as weight and error identities.

## 2. Drug interactions can prevent an ordinary minimum

[Martina-Perez et al., general model and section on multiplicative controls, in particular the displayed closed form](https://arxiv.org/abs/2502.12079)

**Disproved for the general synthesis as stated.** There are two separate obstacles. An invertible matrix in the displayed expression does not ensure the correct control even at a strictly interior global minimum. Moreover a bounded measurable minimizing control need not exist for the class in the article. These statements concern the general formulation, without challenging the three individual simulations.

**An attained optimum.** On $[0,1]$ take a single positive population initially 1, two controls $u,v\in[0,1]$, and

$$
x'=-a x,\quad a=(u+v)/4+uv/2,\quad M=e^{3/4},\quad Q=0,\quad R=I .
$$

The sole nonzero interaction coefficient is $D_{21}=-1/2$. For the constant pair $(1/2,1/2)$ the accumulated action is $3/8$, and the terminal adjoint times the terminal state equals 1. The product is constant by the adjoint equation. For any competing pair, put $s=\int a$. Convexity gives $(e^{2(3/8-s)}-1)/2\ge 3/8-s$. Adding the running cost difference bounds the cost gap below by the integral of

$$
H(u,v)-H(1/2,1/2)=\big((u-1/2)^2+(v-1/2)^2+(u-v)^2\big)/4,
\qquad H=(u^2+v^2)/2-a.
$$

Thus the unique global minimizer up to null sets is the stated constant pair. The printed lower triangular solve at that state and adjoint instead returns $(1/4,3/8)$. Its determinant is 1. Duplicating the scalar state with half terminal weight per copy gives exactly the same example with two populations.

**Correct first-order calculation.** With the article's lower triangular convention, the coefficient of $u_k u_l$ enters both off-diagonal entries of the Hessian. Use $R+\sum_{ij} x_i p_j(D^{ij}+(D^{ij})^T)$, the linear coefficient $(B+\sum_i x_i C_i)^T p$, and $Q(t)$ inside the running Hamiltonian. For example $Q(t)=t$ at unit state on $[0,1]$ cannot be replaced by its terminal value. The control index runs through $m$ coordinates, including the second one when $n=1$. Minimize the resulting quadratic **over the box**. One exact finite procedure enumerates free, zero and unit coordinates. On every face solve the free linear stationarity equations, retaining feasible points and including vertices. A global minimum lies in the relative interior of some such face. Singular consistent systems have constant objective along their stationary affine space by the quadratic expansion. One feasible point from each suffices. Compare the retained values, including ties. This covers indefinite Hessians as well. It solves the pointwise minimization only.

**Nonattainment in the full dynamical problem.** On the same horizon start three populations at 1, with $x_1'=-u x_1$, $x_2'=-v x_2$, $x_3'=2uvx_3$. Choose $R=I$, $M=\operatorname{diag}(e,e,1)$ and $x^T Q x=(x_1-x_2)^2$. These coefficients preserve positivity. The general model requires no sign on a diagonal population's mixed coefficient to preserve positivity. Write $U=\int u$, $V=\int v$, $W=\int uv$. The terminal cost is $(e^{1-2U}+e^{1-2V}+e^{4W})/2$. Bounding each exponential by its tangent at zero yields

$$
J-2\ge \int_0^1\left[ (x_1-x_2)^2/2+(u+v-1)^2/2+uv\right]dt .
$$

Equality would imply $x_1=x_2$ everywhere by continuity, hence $u=v$ almost everywhere by strict positivity and the equations. The remaining terms require $(1,0)$ or $(0,1)$ almost everywhere, impossible. Alternating those two values on the halves of each of $N$ equal intervals gives $U=V=1/2$, $W=0$, and effort $1/2$. The exponential is 1-Lipschitz on the negative half-line, hence $|x_1-x_2|\le1/(2N)$ and $2<J\le2+1/(8N^2)$. The exact infimum is 2. An equal mixture of the two corners at each time attains it in the relaxed sense.

For general bounded piecewise continuous matrix data the infimum is the decreasing limit of minima over nested dyadic time and control grids. Approximate any measurable box control by cell averages rounded to the nearest grid value. This converges in $L^1$ by density of continuous functions. Linear growth gives a common finite state bound, then Grönwall gives uniform state convergence and the cost converges. A strongly convergent subsequence of near minimizers yields an ordinary optimum. Conversely an ordinary optimum supplies such a sequence by this approximation. Weak convergence alone can lose the interaction term.

Lean checks the cross derivative, strict gap, interior witness, terminal bound and impossibility of equal actions on the contact set. SymPy checks the two matrix solves and cost identities. Nonattainment uses the written integral argument.

## 3. Maximum duration below a burden cap

[Widdershins et al., Eqs. (1)–(2), (23)–(30)](https://pmc.ncbi.nlm.nih.gov/articles/PMC12913912/)

**Verified by a global construction, with a correction to the interpretation of (26).** The result gives the optimum for arbitrary inputs to the four-population problem. It does not require a finite catalogue of switching patterns. Let $K>0$, $0<C<K$, $S=\sum x_i$, $g=1-C/K$. Absorb the positive killing coefficients into the controls $0\le a\le A$ and $0\le b\le B$. Let $d=(a+b,a,b,0)$ and $D=(A+B,A,B,0)$. Growth rates are nonnegative. For nonnegative initial data with $S(0)\le C$ the exact clock representation is

$$
q'=1-S/K,\quad q(0)=0,\qquad x_i(t)=x_i(0)\exp\left(\gamma_i q(t)-\int_0^t d_i\right).
$$

It follows by integrating each scalar linear equation, including identically absent clones. Every trajectory stays in $0\le S\le K$ by the inward drift at $K$, with uniqueness for bounded measurable controls. On the cap the condition for instantaneous tangency is exactly $g\sum\gamma_i x_i\le A(x_1+x_2)+B(x_1+x_3)$. Allocate the required decrement to the first available term up to its capacity and the rest to the second. Terms of zero capacity require no division.

**Finite versus infinite.** Put $m_i=\gamma_i g-D_i$. If every initially present clone has $m_i\le0$, constant maximal controls have nonpositive total outward derivative on the cap, giving infinite viability by the scalar positive-part inequality for $(S-C)_+$. If any present clone has $m_i>0$, then $q\ge gt$ forces $x_i(t)\ge x_i(0)e^{m_i t}$. Thus a finite upper horizon is

$$
H=\min_{i:x_i(0)>0,\ m_i>0}\frac{\log(C/x_i(0))}{m_i}.
$$

This includes (25) when the fourth clone is present and growing. Zero horizon is allowed. Above the initial cap there is no feasible interval including time zero. For a zero cap only the all-zero initial state is feasible.

**Constructing the exact optimum.** If $0<H<\infty$, split $[0,H]$ into $N$ equal steps of width $h$. Use all pairs of multiples of $A/N,B/N$ up to their bounds. For each sequence compute $q$ by the scalar clock and record the longest prefix whose nodal totals are at most $C+\epsilon_N$. Take the largest recorded duration $T_N$. An explicit tolerance, with $G=\max\gamma_i$, is

$$
\eta_N=2(A+B)h,\qquad
\epsilon_N=K e^{GH}\eta_N\exp(G e^{GH}H).
$$

Indeed, average any full control over each cell and round down. Cumulative killing changes by at most $\eta_N$ including the last incomplete cell. On $[0,H]$ the exponential formula gives $|\Delta S|\le K e^{GH}(G|\Delta q|+\eta_N)$. Integrating the clock difference and applying Grönwall gives the tolerance above. Extend any feasible prefix arbitrarily before rounding. Consequently $T_N+h$ bounds its duration above. If the scalar solve is implemented with certified nodal errors $\delta_N\to0$, enlarge the test allowance by $\delta_N$. This permits interval evaluation without deciding equality of real numbers.

Along any subsequence realizing the upper limit, the two integrated controls have a further uniformly convergent subsequence by common Lipschitz bounds. The limits start at zero, with increments between zero and the corresponding cap times elapsed time. Their derivatives therefore furnish admissible controls. The clock estimate gives uniform state convergence. As the mesh and the tolerances vanish, the limit obeys the cap throughout the limiting prefix, including its endpoint. This proves $T_N\to T^*$ and gives a maximizing control. It includes contact arcs, isolated contacts, switches and the case $T^*=0$. For a deterministic choice among limits minimize successive primitive values on a fixed enumeration of rational times over the compact cluster set. Nested compactness and continuity leave one pair. This construction optimizes the exact cap, distinct from the 1.001 simulation tolerance.

**What (26) bounds.** Comparison with logistic growth alone lower-bounds the time for clone four to reach $C$. The total can reach the cap much earlier. Take $K=2,C=1$, all initial populations $1/4$, all growth rates 1 and $A=B=0.51$. Initially the maximal control gives strictly inward drift. If a regimen lasted one time unit then $q(1)\ge1/2$ would imply

$$
4 S(1)\ge e^{-0.52}+2e^{-0.01}+e^{1/2}\ge 0.48+1.98+25/16>4.
$$

The last estimate squares $e^{1/4}\ge5/4$. Thus even the optimum fails before one, whereas (26) gives $\log 7>1$. This is a constructed parameter case in the model, separate from the plotted parameter sweep. A valid general lower bound for $0<S(0)\le C$ and $G>0$ is $\log(C/S(0))/G$, by $S'\le GS$. At initial contact zero is sharp when even maximal controls point strictly outwards. If $0<x_4(0)<C$ and $\gamma_4>0$, equality in (25) requires $S=C$ throughout and all other populations zero at the terminal time. A positive initial companion cannot vanish at finite time under bounded controls.

Lean checks tangency, finite and infinite barrier inequalities and the numerical contradiction at one time unit. SymPy differentiates all four exponential coordinates and checks the two comparison times. Existence and the limiting optimization use the argument above.

## 4. Global optimization with three delays

[Abdullah et al., Eqs. (1)–(5), (18)–(19) and Propositions 1–3](https://pmc.ncbi.nlm.nih.gov/articles/PMC13511911/)

**Verified for the weighted problem (3).** The allergy and immune terms enter the objective as specified. No extra pointwise state restriction is imposed. For every finite horizon $T$, the positive rate and saturation parameters of (1), continuous nonnegative histories and positive weights, the maximum over all measurable $0\le u\le1$ exists. Below is a convergent construction for any such horizon and an error bound on the value. A damping claim in Proposition 3 needs correction.

Write the eleven-dimensional vector field as $F(X,X_{\tau_1},X_{\tau_2},X_{\tau_3})+e_7 u$ using exactly the eleven components of (1) with the infusion removed. Let $c\cdot X=A_1x_{11}+A_2x_2-A_3x_3-A_4x_9$. All denominators have positive lower bounds in the orthant. The method of steps for locally Lipschitz equations with measurable input gives unique absolutely continuous solutions until escape. At each zero face the corresponding loss vanishes and the source is nonnegative. More explicitly each component has the integrating-factor formula for $x_i'=P_i-Q_i x_i$ with nonnegative $P_i$ under nonnegative arguments. One can first clamp state arguments in the coefficients to the orthant, obtaining the same solution by this formula.

The following bounds include the history suprema when a delay reaches negative time. The drug level grows at most at unit rate, $x_5$ at most at its constant supply rate, and $x_6'$ is bounded above by $\beta_0 x_7 x_5$. Also $x_1'\le\alpha$. Each of $x_2,x_3,x_4$ has growth at most a bounded multiple of itself by the preceding bounds and $W/M\le1$ in the paper's notation. Their delayed sum with $x_1,x_6$ bounds the source of $x_8$. Since $0\le\Psi\le\beta_L\theta^2$, $x_9$ grows at most linearly, which bounds the source of $x_{10}$. Finally $x_{11}'\le s+\rho x_{11}$. Hence there is a common finite box and derivative bound, uniform in the control. In particular the system is global on the specified finite horizon.

Let $L$ be a bound for the sum of the four state Jacobian norms on that box. For two controls, the running sup norm of the trajectory difference is at most $e^{LT}$ times the uniform difference of their primitives, by integration and Grönwall with equal histories. Maximizing sequences have weakly convergent subsequences in $L^2$, whose limits satisfy the same box by weak closedness. The primitives converge pointwise by testing indicators and uniformly by equicontinuity. The state payoff converges, while the negative squared norm is weakly upper semicontinuous. This proves attainment.

**An explicit global synthesis.** For any $N\ge1$, let $V_N$ be the largest objective over all $N$-cell uniform controls taking values $0,1/N,\ldots,1$. With $h=T/N$,

$$
V_N\le V^*\le V_N+2T\|c\|_1 e^{LT}h.
$$

Average on each cell and round down. The squared penalty cannot increase by Jensen's inequality and nonnegativity. The primitive differs by at most $2h$, proving the estimate in the sup state norm. Global maximizers of these finite problems have weak cluster points, all optimal by the previous argument. Along each such subsequence convergence of state payoff and objective implies convergence of squared norms, giving strong convergence. Conversely approximate any optimizer by its rounded averages to recover it from near maximizers. The procedure permits uniformly vanishing objective evaluation error with twice that error added to the bound for the selected policy. This characterizes the optimal set without relying on a sweep at the paper's numerical horizon.

**Adjoint and damping.** With $p(T)=0$, the backward equation is
$$
-p'=c+F_X^T p+\sum_j {\bf1}_{t+\tau_j\le T}F_{Y_j}(t+\tau_j)^T p(t+\tau_j).
$$
Here all future coefficients are evaluated on the future trajectory with its own delayed arguments. This follows by differentiating the integral state equation along a segment of admissible controls (bounded first derivatives and the preceding estimate control the remainder), integrating against $p$ by parts and shifting each delayed variation forward. The variation on the fixed history is zero. The resulting inequality against every box competitor is $\int (p_7-2A_5u)(v-u)\le0$, so $u=\min(1,\max(0,p_7/(2A_5)))$ almost everywhere, including the endpoint cases. Strict concavity rules out a free singular control. Also $p_{10}'=dp_{10}$ gives $p_{10}=0$.

On a fixed upper horizon the adjoints are uniformly bounded by backward Grönwall. Bounded second derivatives on the state box imply that two adjoints differ by at most $C T e^{CT}$ times the state discrepancy for a common $C$. The state discrepancy is at most $T e^{LT}\|u-v\|_\infty$. Thus for sufficiently small $T$ the projected sweep is a contraction. Existence then identifies its unique fixed point with the unique optimum. For bound $k$ and weight $0<w\le1$ the damped Lipschitz bound is $1-w+wk$. It is below one exactly for $k<1$. For $k=2,w=1/2<2/3$ it equals $3/2$. The box map $x\mapsto\min(1,2x)$ realizes this local factor after damping. A bound $k\ge1$ alone settles neither convergence nor divergence for the actual delay system. This correction leaves the global construction intact.

Lean checks the constrained quadratic gap, renewal bound, averaging identity and damping equivalence. SymPy checks selected adjoint derivatives of the vector field, including all three delayed channels. The compactness, delay estimates and convergence proof are written here.

## 5. The two constrained HER2 model objectives

[Lima et al., selected 3CLM0, Eqs. (1)–(5), (10)–(17) and Fig. 5](https://pmc.ncbi.nlm.nih.gov/articles/PMC10552906/)

**Partial for the particular experiment.** The following solves the two parameterized bounded-rate optimization problems by a limit of finite choices, and separates the daily injection interpretation. The specific fitted schedules and the second target value have not been independently certified for the 200 parameter draws.

Write $D,H$ for the two availability variables in the order doxorubicin, trastuzumab, $d,h$ for decay constants, $l$ for inhibition, and $a,b$ for the single trastuzumab and interaction coefficients. The selected variant sets the direct doxorubicin coefficient to zero. For rates $u,v$ the equations reduce to

$$
D'=-dD+u,\quad H'=-hH+v e^{-lD},\quad E'=r-aH-bDH,\qquad
V=K\frac{z_0 e^E}{1+z_0e^E},\quad z_0=V_0/(K-V_0),\ E(0)=0 .
$$

The last expression follows by differentiating the log odds, for $0<V_0<K$. At zero or $K$ the corresponding constant solution applies. This also shows that the stated 100 percent reduction cannot mean exact finite-time zero from a positive interior volume with finite inputs. Rounding or an experimental response convention is a separate issue. For $V_0>K$ the equivalent expression $KV_0 e^E/(K-V_0+V_0e^E)$ holds only up to a first zero of the denominator. Excluding such poles matters outside the intended carrying-capacity range.

**Global parameterized construction.** On $[0,T]$ impose the two daily rate bounds $U,W$. For (13) use both fixed totals and minimize $\int V^2$. For (16) impose the fixed total of $v$ and the exact equality $\int V=B$ of (17), and minimize $\int u^2$. Totals outside their box capacities are infeasible. Zero horizon requires zero totals and, if applicable, zero target. The zero and maximal totals force the corresponding endpoint rate almost everywhere. For fixed feasible $v$ total the attainable burden values form a closed interval. Indeed the control set is convex and weakly compact in $L^2$. Weak convergence implies uniform convergence of the primitives by equicontinuity. The explicit convolutions imply uniform convergence of $D,H$, hence of $E,V$. For the product $v e^{-lD}$ split off the uniformly small coefficient change and test weak convergence against the fixed weighted kernel. Connectedness and compactness give the interval, including degenerate intervals. Weak lower semicontinuity of squared effort proves attainment whenever the target belongs to it.

Here is a finite approximation that also handles equality at an extreme attainable burden. Use $N$ equal cells of length $\Delta=T/N$ and cell averages rounded down to a multiple of $U/N,W/N$. Each primitive error is at most $2U\Delta$ or $2W\Delta$, respectively. For a fixed total, redistribute the missing amount deterministically in chronological order up to capacity. There are only finitely many resulting schedules. The added mass is at most the corresponding cap times $\Delta$, giving primitive bounds $p=3U\Delta$, $q=3W\Delta$. For the free drug in (16) omit redistribution, so its effort cannot increase. Define

$$
D_m=D_0+UT,\quad H_m=H_0+WT,\quad
e_D=2p,\quad e_H=lWT e_D + q[1+T(h+l(dD_m+U))].
$$

The first bound follows by integrating the exponential kernel by parts against the primitive error. For the second, the fixed weighted kernel has endpoint value at most one and absolute derivative at most $h+l(dD_m+U)$. The change of inhibition costs at most $lWT e_D$. As the logistic map has slope at most $K/4$ in log odds, the burden integral error is bounded by
$$
\epsilon= (K T^2/4)\big[(a+bD_m)e_H+bH_m e_D\big].
$$
The squared-volume integral error is at most $2K\epsilon$. Thus (13) has a finite upper approximation within that error. For (16) minimize grid effort subject to $|\int V-B|\le\epsilon$. This gives a lower approximation. Any subsequence of winners has a weakly converging subsequence with exact equalities in the limit and no higher effort. Hence the minima converge, and cluster points are optimal. An unattainable target is eventually excluded by positive distance to the compact interval. Its endpoints can themselves be obtained by minimizing and maximizing the grid burden. Uniform numerical integration tolerances can be added to the acceptance width and taken to zero.

**Injection convention.** For literal daily impulses a simultaneous pair requires a choice of pre- or post-jump $D$ in the inhibition factor. The latter multiplies the increment by an additional $e^{-l\Delta D}$. Between events an interval of length $t$ adds
$$
rt-aH F_h(t)-bDH F_{d+h}(t),\qquad F_s(t)=(1-e^{-st})/s,\quad F_0(t)=t
$$
to $E$, with post-jump starting levels. On a fixed daily calendar the finitely many bounded amounts form compact boxes. The continuous dose-to-burden map follows from this recursion. Intersecting exact totals and the burden level yields compact feasible sets. Grids with total correction as above and a tolerance given by the maximum oscillation of the continuous burden over each mesh box converge by compactness. A squared Dirac mass is undefined. A sum of squared daily amounts requires an explicit discrete convention. Even then $(1,0)$ uses less total amount than $(0.6,0.6)$ yet has greater squared effort. Therefore the second objective cannot simply be read as total mass minimization. Similarly (13) squares volume, (17) uses volume itself.

Equation (10) calls the maximizer a parameter vector but logs that vector. Use the scalar maximized likelihood $L(\hat\theta)$ inside the logarithm. At equal parameter count the corrected criterion strictly decreases with likelihood. No refit or change of selected model is inferred.

Lean checks the logistic identity, positivity, slope bound, between-event factor, jump ordering, BIC ordering and effort counterexample. SymPy checks the integral, zero decay, logistic derivative and effort comparisons.

## 6. Resistance and off-target effects in myeloma

[Lefevre et al., Table 1, Eqs. (4)–(8), Figs. 2–6](https://pmc.ncbi.nlm.nih.gov/articles/PMC12364355/)

**Partial.** We characterize the two finite-horizon optima and the sensitivity to all listed resistance and off-target rates. The specific duration ordering and global optimality of the reported singular and cyclic schedules remain unresolved. The time-200 optimization, the plotted initial segments and an infinite-horizon problem have different objectives.

Let $C=P+N$ and $G=1-A-C$. Use $d,e,l$ for spontaneous loss, regain and induced loss of CD38 and $m,k$ for off-target and direct malignant mortality. Equations (4)–(6) give

$$
C'=(\rho_P P+\rho_N N)G-\mu_P P-\mu_N N-kuP-\alpha C/(\gamma+C).
$$

All three conversion fluxes cancel directly. They act through composition. Setting $N(0)=d=l=m=0$ gives the invariant Null-N restriction. The comparison in Table 1 additionally changes $\rho_P,\mu_P$, so the raw difference between those two columns cannot identify a single mechanism.

**Attainment and construction.** For cost (7) allow $0\le u\le1$ and for (8) allow nonnegative $L^2$ controls without an artificial upper cap. Use zero terminal cost as specified. All faces are inward, the immune denominator has $\gamma>0$, and total marrow content $Z=A+C$ has $Z'\le\beta_A+\max_i\rho_i Z$. The bound is independent of the control. Local Carathéodory uniqueness extends globally since the state Lipschitz factor on this box is bounded by a constant times $1+u$. In the quadratic case any minimizing sequence can be chosen with squared norm bounded by the untreated cost plus one. The integral equations yield a common modulus proportional to $|t-s|+|t-s|^{1/2}$. Take a weak control limit and uniform state limit. Each product passes to the limit by splitting the state error times the bounded $L^1$ norm and testing weak convergence on the limiting coefficient times an interval indicator. Nonnegativity and the linear box are weakly closed. The linear cost converges, and the quadratic cost is weakly lower semicontinuous. This proves existence in both cases.

For an exact global construction take dyadic time intervals and amplitudes in multiples of $2^{-n}$ up to 1 for (7) and $2^n$ for (8). The finite minima decrease to the respective optimal values. Indeed truncation, averaging and rounding approximate any admissible control strongly in $L^2$ by density of continuous functions. The state difference then tends uniformly to zero by the integral Lipschitz estimate. Every weak cluster point of grid minimizers is optimal by the same compactness proof. No switching pattern has been assumed.

**How the effects enter.** Use minimizing Hamiltonian, adjoint $p'=-L_x-f_x^Tp$, $p(T)=0$. Integrating the linearized state equation by parts gives the coefficient of $-u$ in the dynamic part,

$$
B=m A p_A+kP p_P+lP(p_P-p_N).
$$

For (7) choose zero at $B<1$, one at $B>1$, with the equality case undetermined by first order. For (8) choose $\max(0,B/2)$. This follows by taking variations towards arbitrary feasible competitors and applying the scalar variational inequality pointwise. The adjoint is continuous, so the latter control has a bounded continuous representative. At the terminal time $B=0$, giving a nonempty final zero interval for (7). For (8), writing $s=T-t$, the adjoint has $p_A=o(s)$, $p_P=p_N+o(s)=2C(T)s+o(s)$ by its terminal derivative. Thus $u(T-s)=kP(T)C(T)s+o(s)$ when $kP(T)C(T)>0$. Induced switching cancels from this leading coefficient. It still affects the terminal populations.

For any fixed admissible regimen the four cost derivatives with respect to $(d,e,l,m)$ equal the integrals of
$$
\big(P(p_N-p_P),\ N(p_P-p_N),\ uP(p_N-p_P),\ -uA p_A\big).
$$
To differentiate use the state variational equation with zero initial variation, multiply by the adjoint and integrate. Dependence on the coefficient vector is differentiable on the bounded state domain, by the integrable Lipschitz bound. At a zero parameter take admissible one-sided directions. For the optimized value, a finite change from parameters $a$ to $b$ has the exact bounds
$$
J_b(u_b)-J_a(u_b)\le V_b-V_a\le J_b(u_a)-J_a(u_a)
$$
for any corresponding global optimizers. This follows by testing each optimizer at the other parameters. No smooth dependence of the optimizer or sign of the adjoint difference is presumed.

**Caption check.** Table 1 and Fig. 4 give $\alpha=0.015$. The Fig. 6 caption lists 0.015 among the scenarios but gives default 0.15, ten times the table entry. Its prose and caption also differ on a tenfold decrease versus increase of the induced-loss rate. For the documented decrease the value from 0.2 would be 0.02, while the increased value is 2. These contradictions leave the simulation inputs to be checked independently.

Lean checks total flux, switching coefficient, both pointwise bounds and the finite comparison inequality. SymPy checks the cancellation, Null-N restriction, derivatives and terminal coefficient.

## 7. What an unrevealed second-line response prevents

[Cumsille et al., Eqs. (1)–(16), Table 2](https://pmc.ncbi.nlm.nih.gov/articles/PMC6542538/)

**Partial, extending the existing entry.** The previous hypoxia, clonal and equilibrium branches are retained. We prove impossibility of a universally optimal prospective switching decision from the observed first-line trajectory alone, even on a short horizon and even granting the current full state. This holds separately in every variant. Generic structural identifiability from a full trajectory with both treatment phases is a distinct part of the registered problem and remains open.

In the notation of (9)–(10), write $p=P_1$, $r=P_2$, $z=P_3$, $m=M$, $d=\delta_1$, $e=\delta_2$. The observable is $P=p+r+z$. Keep $R=5$ fixed. In Table 2 variants 1, 2 and 5 use $\alpha=0$, variants 3 and 4 use 1. The prose on variant 5 conflicts with the table. The result holds for either value. Before the switch the entire vector field is independent of $e$. Thus any two choices of that coefficient have identical first-line histories, including any untreated prefix. The drift difference between continuing and switching is
$$
D=(\alpha+m)\big(e(p+r)-dp\big).
$$

Fix a strictly positive state and $d>0$. Choose $e_-=dp/(2(p+r))$ or $e_+=d$. The two differences are strictly negative and strictly positive, respectively. This uses no zero clones or unknown change in $R$. In each variant choose the other parameters strictly positive with $0<\nu<1$ where variable, $\nu=1$ and $\zeta>0$ for variant 2. The quantity raised to the two-thirds power in (10) then stays positive near the state. All flows used below are smooth there. An arbitrarily short common first-line history ending at that state exists by local backward flow.

**True optima, beyond the instantaneous test.** The paper defines a fitting loss, with no specified therapeutic utility for selecting a new switch. As a concrete decision test take terminal total size at horizon $H>0$. Permit a switch at any $s\in[0,H]$, including either endpoint. Let $X=\Phi_1^s X_0$ and let $F_i$ be the two autonomous vector fields. Differentiation of $P(\Phi_2^{H-s}X)$ with respect to $s$ gives
$$
(1,1,1,0) D_X\Phi_2^{H-s}(X)\,[F_1(X)-F_2(X)] .
$$
The flow identity $D\Phi_2^t F_2=F_2\circ\Phi_2^t$ follows by differentiating the semigroup law. As $H\downarrow0$ the displayed derivative tends uniformly in $s$ to $D$, since all times lie in $[0,H]$. For a common sufficiently small $H$ its strict sign is preserved in each model. Thus the unique optimizers are $H$ and 0. The same ordering holds for the integrated burden by integrating the derivative for terminal times from $s$ to $H$ (the two terms at the moving boundary cancel). No rule using only that identical history can select both optima. In particular a penalty for fitting measurements cannot supply the missing response.

On the invariant face $p=0$, $d$ drops out of the entire mixed-treatment record. On $p=r=0$ both treatment death rates disappear. These are exact failures of uniform injectivity. They do not decide the generic mixed-input inverse problem on the positive interior. For fixed known parameters and a specified continuous terminal or integrated loss on a common interval of regular existence, continuity in $s$ gives an attained minimum that can be recovered as the limit of minima over nested uniform grids. That conditional result does not identify the parameters.

Lean checks indistinguishable drifts, the opposite-sign witnesses, zero-clone cases and the basal-term discrepancy. SymPy substitutes each consumption and angiogenesis convention. The strict ordering of actual short-horizon optima uses the flow argument here.

The text introducing Fig. 7 cites (15) for constant variance. Equations (14)–(15) assign absolute residuals to (14) and relative ones to (15). For an observation 2 and prediction 1 the squared contributions are 1 and 1/4, respectively. With positive observation $A$, the two contributions agree exactly at $A=1$ or perfect fit. This corrects the cross-reference without inferring which function the fitting code ran.

## 8. A sharp threshold and the two periodic-therapy conjectures

[Xu, Wei and Zhang, Eqs. (9)–(12), Theorems 4 and 8, and the conjectures following Figs. 6–8 in §3](https://pmc.ncbi.nlm.nih.gov/articles/PMC4871966/)

**Verified.** The registered question asks for global stability conditions for the tumour-free state. We give a necessary and sufficient test, including equality. We also prove the two conjectures in the article concerning existence under a mean-rate inequality and uniqueness of a positive periodic solution. The zero history must be separated in the attraction statement.

### Equation and result

Use the paper's rescaling and set $x=R^3$, $a=\sigma_\infty>0$, $g(t)=\widetilde\sigma+\lambda(t)>0$ with continuous positive $\omega$-periodic therapy and positive natural loss. For any fixed $\tau\ge0$ the equation is

$$
x'=F(x(t-\tau))-g(t)x,\quad F(y)=3a y p(y^{1/3}),\quad
p(r)=(r\coth r-1)/r^2,\qquad F(0)=0.
$$

Indeed integrating the radial nutrient profile of (8) gives $a(r^2\coth r-r)$ at the delayed radius $r$. The change to volume removes the apparent division by current radius. If the original proliferation coefficient is retained, multiply both production and loss by that coefficient.

On the continuous periodic functions write $K h$ for the unique periodic solution of $u'+g u=h$. Define $L v=K(a v(\cdot-\tau))$. The following criterion uses the unique positive eigenvalue $\rho$ with a strictly positive eigenfunction, constructed below.

* If $\rho\le1$, zero is globally asymptotically stable on nonnegative histories, including the critical case.
* If $\rho>1$, a unique positive periodic solution exists. Every continuous nonnegative history other than the identically zero one converges to it in phase. Zero remains a solution.
* In particular $\overline\lambda<a-\widetilde\sigma$ guarantees the second alternative. At equality the first alternative holds precisely when $g(t-\tau)=g(t)$ everywhere. The two-sided test uses $\rho$ even when the average loss is larger than $a$.

### Shape of production and order

The expansion $p(r)=1/3-r^2/45+O(r^4)$ follows by dividing the hyperbolic power series. Also $p(r)\to0$ at infinity. It is positive because $r\cosh r-\sinh r$ starts at zero with positive derivative. The numerator of $r^3\sinh^2(r)p'(r)$ is
$$
\cosh(2r)-1-r\sinh(2r)/2-r^2 .
$$
The quadratic and quartic terms vanish. For degree $2j$, $j\ge3$, the coefficient is $2^{2j}(1-j/2)/(2j)!<0$. Thus the per capita rate decreases strictly. Also $(rp)'=1/r^2-1/\sinh^2r>0$. The correct product rule for (23) is $(r^3p)'=r^2(3p+rp')$, strictly positive. The factor with just $p+rp'$ misses $2p$. Hence $F$ increases strictly, has right derivative $a$ at zero, and obeys $F(cy)<cF(y)$ for $c>1,y>0$. Its ratio to $y$ falls from $a$ to zero. These facts give local Lipschitz continuity and a global linear upper bound.

Variation of constants, one delay interval at a time, preserves the order of histories and of sub- and supersolutions. For zero delay use the usual scalar comparison argument. Arbitrarily large constants $M$ satisfy $F(M)<(\min g)M$, so every nonnegative history has a global bounded solution. Any positive present value remains positive by the integrating factor. A nonzero continuous history with zero present value forces a positive input on some interval within the first delay. Thus eventually an entire history window is strictly positive.

### Positive eigenfunction and mean inequality

Writing $G=\int_0^\omega g$, variation of constants gives
$$
(Kh)(t)=\frac{\int_t^{t+\omega} e^{\int_t^s g}h(s)\,ds}{e^G-1}.
$$
This is positive for nonnegative nonzero input. On $v\ge0$ of mean one the values of $Lv$ lie between $m=a\omega/(e^G-1)$ and $M=e^G m$. The map $v\mapsto Lv/\overline{Lv}$ takes the closed convex set of nonnegative mean-one functions with sup norm at most $M/m$ into itself. Its image is uniformly bounded and equicontinuous by the differential equation, hence relatively compact. Schauder's fixed-point theorem supplies $\phi>0$ with $L\phi=\rho\phi$. Comparing two eigenfunctions at a maximum of their ratio gives the first eigenvalue at most the second by positivity of $L$. Reversing them gives equality. Strict positivity applied to the nonnegative difference after scaling gives proportionality.

Divide $\phi'+g\phi=(a/\rho)\phi(t-\tau)$ by $\phi$ and integrate over a period. The average logarithmic derivative vanishes. The average of $q(t)=\log\phi(t-\tau)-\log\phi(t)$ vanishes too, so
$$
\rho\,\bar g=a\,\overline{e^q}\ge a.
$$
This proves the mean-rate implication of the first conjecture. Equality requires $q=0$ everywhere by strictness in $e^q\ge1+q$. The eigenfunction equation then forces $g$ invariant under the delay shift. Conversely, if $g$ is shift-invariant, the exponent $\int_0^t(\bar g-g)$ is periodic and invariant under that shift. Indeed its difference under translation is constant by differentiation and zero by averaging. Exponentiating it gives a positive eigenfunction with $\rho=a/\bar g$. This proves the equality classification, including zero and whole-period delays.

### Existence, uniqueness and global dynamics

If $\rho>1$, a small $\epsilon\phi$ is a strict subsolution since $F(y)/y>a/\rho$ uniformly for all sufficiently small positive $y$. A large constant is a supersolution. The increasing map $v\mapsto K(F(v(\cdot-\tau)))$ carries the interval between them into itself by positivity of $K$. Its successive iterates from the lower endpoint increase, are bounded above and are equicontinuous by the differential equation. Compactness and monotonicity give uniform convergence to a positive periodic fixed point $P$.

If $U,V$ are two such solutions and $c=\max U/V>1$, then at contact $U=cV$ the derivative difference is zero, whereas
$$
U'-cV'\le F(c V(t-\tau))-cF(V(t-\tau))<0 .
$$
Exchanging the solutions proves uniqueness. When $\rho\le1$, the same contact with $c\phi$ for any maximum ratio $c>0$ would require $F(c\phi(t-\tau))\ge ca\phi(t-\tau)/\rho$, impossible.

For extinction, every positive multiple of $\phi$ is a supersolution. Comparison gives stability in history norm with amplification at most $\max\phi/\min\phi$. If $c=\limsup x/\phi>0$, take times tending to infinity realizing this value and translate the solution by integer periods so these times have phases in $[0,\omega]$. Uniform bounds and the equation bound the derivatives. Arzelà–Ascoli and diagonal extraction yield a bounded entire limit on compact time intervals. Passing through the integral equation shows it solves the same equation. Its ratio is at most $c$ everywhere and attains $c$ at a limiting phase. The same strict contact contradiction proves extinction even at $\rho=1$.

For persistence, after one strictly positive history window the solution dominates a sufficiently small multiple of $P$, which is a subsolution by the ratio property of $F$. Thus $\liminf x/P>0$. Apply the preceding translation argument to the upper and lower limits of $x/P$. An upper contact above 1 is impossible by strict sublinearity. At a lower contact $0<c<1$, monotonicity gives the reverse strict inequality $F(cP(t-\tau))>cF(P(t-\tau))$, also impossible. The ratio tends to 1. This proves the second conjecture, together with attraction. Any other positive solution with a different period would also converge to $P$. Translating by its period shows that this period is a period of $P$ as well, since the periodic difference of two translates of $P$ tends to zero. The two periodic solutions then coincide.

### Source audit

* Equation (19) cannot replace the delayed state by the current one. For a positive delay with past value one and present value zero the true derivative is $F(1)>0$ and the printed upper bound is zero. The corrected bound is $a x(t-\tau)-g(t)x(t)$. The same strict violation persists for sufficiently small positive present values.
* When $\min g\ge a$, evaluating the eigenfunction equation at a maximum gives $\rho\le a/\min g\le1$, recovering Theorem 4(ii). If $\max g<a$, the mean test gives persistence. In Theorem 4(i) the zero history contradicts any positive eventual lower bound. For nonzero histories the minimum and maximum of $P$ obey $F(P_{min})/P_{min}\le\max g$ and $F(P_{max})/P_{max}\ge\min g$ by the equation at extrema. This places $P$ between the two constant-loss equilibria and yields the stated relaxed eventual bounds by attraction.
* The large-radius step in Theorem 8 cannot require an arbitrarily small per capita bound all the way down to zero. Use the large constant supersolution above, or the cone's lower bound on the entire large sphere. The proof here avoids differentiating a merely continuous delayed input.

Lean checks the product rule, corrected delay bound, zero case, full maximum-ratio uniqueness argument given attained extrema, mean inequality given the integrated identity, and the critical contact inequality. SymPy checks the actual hyperbolic function, the small-radius limit via the quotient of sinh and cosh, derivative identities and explicit test cases. The series sign argument for every degree, the positive eigenfunction, compactness, comparison and limiting dynamics are proved in writing.
