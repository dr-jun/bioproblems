# Wave speed, extinction and treatment control in eight tumour models

BioProblems Track B · 18 December 2026 · v1.0.0

Section 1 addresses a conjecture left open by the authors. Sections 2–6 verify, sharpen or repair model results. Sections 7–8 give counterexamples to specific mathematical claims. The catalogue retains the original English questions. The mathematical conclusions below refer to the linked versions and are independent of any clinical interpretation.

Each section has a companion Lean module and exact SymPy checks. The analytical arguments here, including differential-equation existence, compactness, integral identities and limit passages, are written proofs. Only the explicitly listed components have been checked in Lean. No independent peer review or priority determination has taken place.

## 1. Ordering the minimum speed of a tumour front

[Colson et al., Eqs. (1.3), (2.11), (3.22), Conjecture 3.17, Lemma 3.19 and Discussion](https://pmc.ncbi.nlm.nih.gov/articles/PMC8791052/).

Write $b$ for the extracellular matrix (ECM) density ahead of the front. The equations are $N_t=((1-M)N_x)_x+N(1-N)$ and $M_t=-\kappa MN$. For each $\kappa>0$ and $0\le b<1$, the travelling waves have speeds exactly $[c_*,\infty)$. The minimum is nondecreasing in $\kappa$, nonincreasing in $b$ and continuous in the two parameters on this domain. In particular,

$$
2\sqrt{1-b}\le c_*(\kappa,b)\le 2,\qquad
\kappa b\le 2(1-b)\ \Longrightarrow\ c_*=2\sqrt{1-b}.
$$

This includes the entire conjectured range $\kappa b\le 1-b$. The larger sufficient range precludes strict increase in $\kappa$ everywhere. At $b=1$ the paper's Theorem 3.13 gives all positive speeds, hence infimum zero. The speed selected by the initial-value PDE is a separate question.

### Change of independent variable

Use the desingularized coordinate $y$ of Eq. (2.6). Write $n'=p$, $p'=-cp-n(1-n)(1-m)$ and $m'=(\kappa/c)m(1-m)n$. Since $1-M\ge 1-b>0$, a weak profile from Definition 2.1 is classical. Indeed the weak flux plus $cN$ has continuous derivative, the ECM equation gives a continuous first derivative, and division by $1-M$ bootstraps regularity. Uniqueness excludes touching 0 or 1 at a finite point for $N$. Any stationary point in the interior would be a strict maximum, impossible given the left limit 1 and $N<1$. Thus $p<0$. Its integral in absolute value is 1. The linear equation for $p$ with bounded forcing gives bounded $p$ (integrate from points of bounded $p$ in each preceding unit interval), then bounded derivative and hence zero limits at both ends.

Run the orbit backwards, with $n$ as the independent variable. Put $v=-p/c$, $r=1/c^2$, $h=\kappa/c^2$. With derivatives now taken in $n$,

$$
v'=1-rn(1-n)(1-m)/v,\qquad m'=-hnm(1-m)/v. \tag{A}
$$

The conditions are $v>0$ inside, $v(0)=v(1)=0$, $m(0)=b$, $m(1)=0$. The two off-diagonal derivatives in (A) are nonnegative. On compact subintervals with positive $v$ this gives componentwise comparison, including differential subsolutions. For example, bound the sum of positive parts of the subsolution minus solution by Grönwall, using local Lipschitz continuity and monotonicity in the other component. Decreasing $r,h$ increases both right sides at any common admissible state.

### From an ordered lower trajectory to a genuine wave

Suppose there is a pair $(V,M)$ with $V>0$, $V\le n$, $0\le M\le b$ on $(0,1)$ and derivatives bounded above by the respective right sides of (A) at that pair. No right endpoint condition on the pair is needed. For $0<e<1$, shoot at $n=e$ with $m(e)=b$ and $0<v(e)\le V(e)$. The largest starting value survives to 1 by comparison. Until any first zero, $m$ stays in $[0,b]$, $v\le n$ and

$$
(v^2)'=2v-2rn(1-n)(1-m).
$$

Consequently $v$ has a limit at the end of its positive interval. A positive limit permits continuation, unless the endpoint is 1. Choose $d>0$ with $d(1+d)<r(1-b)$. At or below $d n(1-n)$, the derivative of $v$ is strictly below $-d$, so it stays below the barrier and dies before 1. This gives small starting values that die early. Early death is open in the starting value since an early zero entails a strict barrier entry at an interior point. A strictly positive final value is also open by ordinary continuous dependence. Connectedness thus gives a shot ending exactly at zero at 1, allowing the largest starting value itself.

Every such shot satisfies

$$
d n(1-n)<v(n)\le\min(n,\sqrt r(1-n)).
$$

The last bound follows by integrating the square identity back from 1. The derivatives in (A) are now bounded on each compact interior interval independently of $e$. Take a diagonal subsequence as $e\downarrow0$ by Arzelà–Ascoli and pass to the integral equations on compact intervals. The bounds give the desired zero endpoints for $v$. Near zero, $|m'|\le h/[d(1-n)]$ gives $m(0)=b$. For $b=0$ take $m=0$. Otherwise the exact formula

$$
\log\frac{m(n)}{1-m(n)}=\log\frac b{1-b}-h\int_0^n \frac{s}{v(s)}\,ds
$$

shows interior positivity and $m(1)=0$ by the upper bound at 1. The integral of $1/v$ diverges at both ends. Integrating $dy/dn=-1/(cv)$ recovers a whole-line orbit, and $d\xi/dy=1-m$ recovers physical distance. This proves sufficiency. The bounds also hold for any wave by the same barrier and endpoint arguments.

### Uniqueness, monotonicity and continuity

For two solutions with the same parameters, put $q=v_1-v_2$ and $z=\operatorname{logit}(m_1)-\operatorname{logit}(m_2)$, for $b>0$. On any component $(l,u)$ of $q>0$, $z'=hnq/(v_1v_2)>0$. At an interior left endpoint $q'(l)\ge0$ forces $m_1(l)\ge m_2(l)$ by (A). At $l=0$ the log odds agree. Thus $z>0$ on the component and (A) gives $q'>0$, contradicting $q(u)=0$ even if $u=1$. At $b=0$ the same strict derivative of $q$ follows directly. Interchange indices for uniqueness, up to translation in physical distance.

Any wave supplies the ordered lower trajectory at every larger speed, smaller degradation rate or larger $b<1$. This proves the asserted inclusions of speed sets. To see nonemptiness, take $V=n/2,M=0$ for $c\ge2$. A positive limiting speed of waves is attained by the compactness argument above, with a common $d$ in a compact parameter neighborhood. For the lower speed bound write $t=v/n\in(0,1]$. Then

$$
nt t'=t(1-t)-r(1-n)(1-m).
$$

If $r(1-b)>1/4$, the right side is at most a strictly negative constant near zero. Integrating the inequality for $(t^2)'$ forces $t$ unbounded there. This rules out such speeds and proves attainment of a positive minimum.

For continuity at $0<b<1$, start with a wave at the minimum. Change the parameters to $(\kappa',b')$ with $0<b'<1$. Keep $V=v$ and shift the log odds of $m$ by $\log D$, with $D=b'(1-b)/(b(1-b'))$. This defines $M=Dm/(1-m+Dm)$ with $M(0)=b'$ and $(1-M)/(1-m)\le\max(1,1/D)$. Its derivative is $-hnM(1-M)/v$. Thus the pair works at speed $c_*\sqrt{\max(1,1/D,\kappa'/\kappa)}$. Reverse the comparison to bound the ratio on both sides. Continuity at $b=0$ follows by squeezing.

### Exact regime and critical shooting parameter

At $c=2\sqrt{1-b}$ let $V=n/2$ and solve $M'=-2hM(1-M)$ with $M(0)=b$. Then

$$
[(1-n)(1-M)]'=(1-M)(-1+2hM(1-n))\le0
$$

when $2hb\le1$. Hence $1-2r(1-n)(1-M)\ge1/2=V'$ as required. This proves the enlarged range. At $\kappa=1,b=3/5$ the exact squared minimum is $8/5$, although $b>1/(1+\kappa)$. This calculation concerns admissible wave speeds only.

For the normalized shooting parameter use the source's Lemmas 3.1, 3.5 and 3.8. The backward end admits the normalization (3.3). Indeed $w=1-n$ satisfies $w''+cw'=(1-w)(1-m)w$. Hyperbolicity gives exponential approach at $-\infty$, so the scalar linear coefficient differs from 1 by an integrable exponentially small term. To see the leading amplitude directly, let $\lambda>0>\lambda_-$ be the roots of $X^2+cX-1$. Integrating $(w'-\lambda w)'-\lambda_-(w'-\lambda w)=((1-w)(1-m)-1)w$ from $-\infty$ and using monotonicity of $w$ gives $w'/w=\lambda+O(e^{\delta y})$ for some $\delta>0$. Integration yields a finite positive amplitude, set to 1 by translation. Integrating the log odds for $m$ gives a positive amplitude $\alpha$ at exponent $\kappa/c$ for $b>0$. Reinserting both leading terms in these integrals gives the remainder orders in (3.3).

A smaller positive $\alpha$ surviving forever would have a strictly smaller terminal density. Indeed by Lemma 3.5 both components are ordered, and the positive log-odds gap has derivative $(\kappa/c)(n_{\rm large}-n_{\rm small})>0$ in $y$. Lemma 3.8 then gives a wave at that smaller density. At equality $c=2\sqrt{1-b}$ this violates the lower bound just proved. Thus the shot is exactly $\alpha_0(c)$ at equality. For any admissible speed the shot is below $\alpha_1(c)$, since we also have a wave at an intermediate density in $(b,1)$ and the shooting order puts that parameter between this one and all shots reaching 1. This proves Conjecture 3.17 with its normalization. No concavity hypothesis on a solution-dependent reaction term was used.

**Machine scope.** ECMWaveOrder checks the order inequalities, the half-slope and lower barriers, the indicial inequality, a conditional separation argument and the order of least speeds. The certificate checks the variable change, derivatives, exact range and witness. The construction and limit arguments above are analytical. This record uses the equation in the DOI source. A separate legacy catalogue entry displaying a different flux was left untouched.

## 2. A continuous B-cell source and leukaemia clearance

[Serrano et al., system for C, L, B and bifurcation propositions](https://arxiv.org/abs/2403.00340).

Set $x=C,y=L,z=B$, $r=\rho_C,a=\alpha,g=\rho_L,d=1/\tau_B,t=\tau_I,K=1/(\rho_C\tau_C),I=I_0,j=I/t,k=K-I$. Assume strictly positive rates, $x(0)>0,y(0)>0,z(0)\ge0$. The equations are

$$
x'=rx(y+z-k),\quad y'=y(g-ax),\quad z'=j-z(ax+d).
$$

Positive solutions exist globally. The last two variables have exponential and linear comparison bounds on finite intervals, then so does $x$. The plane $x=0$ is invariant, so strict positivity for arbitrary nonnegative data as worded in the manuscript would be false.

Put $I_*=Kt(g+d)/(1+t(g+d))$. The interior branch is $(X,Y,Z)=(g/a,k-j/(g+d),j/(g+d))$ for $0<I<I_*$. The cancer-free branch is $((j/k-d)/a,0,k)$ where $k>0$ and $j>dk$. Its transverse eigenvalue $g+d-j/k$ vanishes at $I_*$ with derivative $-K/[t(K-I_*)^2]$. The other factor of its characteristic polynomial is $\lambda^2+(j/k)\lambda+ar kX$. At the intersection this factor is strictly stable. The interior cubic has coefficients $1,g+d,rgk,rgY(g+d)$ with Hurwitz difference $rg(g+d)Z$. The branches meet with distinct slopes in $y$, and one simple eigenvalue changes sign on each, in opposite directions. This verifies the transcritical exchange in the extended space. At equality linearization alone is inconclusive.

Write $E(u,U)=u-U-U\log(u/U)$ with $E(u,0)=u$. Use $aE(x,X)+rE(y,Y)+rE(z,Z)$. Its derivative on the interior branch is $-r(g+d)(z-Z)^2/z$. On the cancer-free branch it is

$$
r(g-aX)y-r(aX+d)(z-Z)^2/z.
$$

For $I_*\le I<K$ this is nonpositive, including equality. Sublevel sets are compact away from variables with positive reference values approaching zero. When $z(0)=0$ begin at any positive time. Invariance of $z=Z$ forces $x=X$, and invariance of $x=X$ forces $y=Y$. LaSalle's principle gives convergence and the strict minimum of the functional gives stability, relative to the physical domain. Thus positive initial leukaemia persists below the positive threshold and clears at and above it. For $I>K$, $x$ grows at least exponentially. At $I=K$ it is increasing and cannot stay bounded since a finite upper bound implies a positive eventual lower bound for $z$. In both cases $y\to0$, with no finite positive CAR equilibrium.

**Endpoint correction.** At $I=0$, the invariant plane $z=0$ is a center manifold with the exact first integral $aE(x,g/a)+rE(y,K)$. Small regular levels are closed periodic orbits. This rules out the reported nonzero first Lyapunov coefficient and subcritical Hopf interpretation at zero. For $z(0)>0$ the same energy has derivative $ar(x-g/a)z$ and $z$ decays at least exponentially. Since $x$ is bounded by a constant times one plus this energy, Grönwall keeps the energy bounded, preventing $y\to0$. Nominal parameters give $I_*=40\,000\,000\,000/17$ in the model's units.

**Machine scope.** BCellSourceExchange checks branch equations, threshold, Hurwitz difference, energy cancellations and the invariant boundary. SymPy independently differentiates the field and factors both characteristic polynomials. Convergence and bifurcation classification use the arguments above.

## 3. All terminal-volume minimizers under a dose budget

[Roy, radiation treatment theorem, LaTeX label thm:rt](https://arxiv.org/abs/2512.21620).

Here $V'=-\Psi D V$, $\Psi=\alpha+\beta\sin(2\pi t/\tau)\ge0$, $0\le D\le M$ and $\int_0^T D\le B$. Assume positive initial volume and period, a finite positive horizon and nonnegative cap and budget. The formula $V(T)=V(0)\exp(-\int\Psi D)$ reduces the question to maximizing the exponent's unsigned integral. If $M=0$ or $B=0$ the only admissible choice is zero almost everywhere.

For any $p\ge0$,

$$
p B + M\int(\Psi-p)_+ -\int\Psi D
=p(B-\int D)+\int[M(\Psi-p)_+-(\Psi-p)D]\ge0.
$$

If $B\ge M|\{\Psi>0\}|$ take $p=0$. Otherwise choose the least $p$ with $M|\{\Psi>p\}|\le B$. Continuity of measure under monotone limits gives $M|\{\Psi>p\}|\le B\le M|\{\Psi\ge p\}|$. Fill the strictly higher set, leave the lower set empty, and place any required residual on the tie set at a constant rate at most $M$. This attains the bound. Conversely both nonnegative terms must vanish at any optimum. This proves the threshold characterization with complementary slackness, including horizons shorter than a period and budgets above capacity.

For a nonconstant sinusoid every level set has measure zero. Over one full period with $0<B<MT$, write $q=\pi B/(MT)$. The active arc has half-width $q$ in phase about a peak, and the maximum weighted dose is $\alpha B+M|\beta|T\sin(q)/\pi$. For constant positive sensitivity, every schedule spending $\min(B,MT)$ is optimal. At $M=T=1,B=1/2,\Psi=1$, constant half dose and the half-interval indicator both attain the optimum. At zero sensitivity or zero initial volume every feasible control is optimal. The source explicitly permits ties. Only the stronger reading that every optimizer is endpoint-valued even on ties fails.

**Machine scope.** SarcomaThresholdDose checks the nonnegative gap, equality cases, budget inequality, tie and terminal exponential order. SymPy integrates the active arc. The level-set and optimality arguments are written above.

## 4. The concentration-constrained inverse problem

[Kovtanyuk et al., Problem (P) and Theorems 1–4](https://arxiv.org/abs/2407.08345).

The formal objective in (P) integrates over the full space-time cylinder. For $M=M_0>0$, $0<t_0<T$ and $\lambda>0$, put $A=-\nabla\cdot(k\nabla)$ with the stated Dirichlet data and ellipticity bounds. The source allows signed $L^2$ controls. Feasibility is **equivalent** to $s_-\le s_+$ for the stated positive lower bound. Necessity follows on the last interval. Sufficiency follows from $s=s_-\min(t/t_0,1)$ and $u=s'+Ms$. The stronger constant-input test of Theorem 1 is sufficient but not necessary. Take equal positive bounds, $Mt_0=\log 2$ and $T=2t_0$. Its ratio is $3/2$ whereas the ramp works.

Let $Y$ solve the source-free heat equation $Y'+AY=0$ from $y_0\in L^2$. Existence and uniqueness follow by the coercive form theorem on $H^1_0\subset L^2\subset H^{-1}$, with bounded, measurable, uniformly positive $k$. For any path $s\in H^1$ with $s(0)=0$, put $Q_s(t)=\int_0^t d(s(r))dr$. Multiplication by $e^{Q_s}$ gives exactly the required state $y=e^{Q_s}Y$ by the weak product rule, with the inverse factor giving uniqueness. Every control corresponds to exactly one such path by the integrating factor for $s'+Ms=u$. Twice the reduced cost is therefore

$$
\int_0^T e^{2Q_s(t)}\|Y(t)\|_2^2\,dt+
\lambda\left(\int_0^T ((s')^2+M^2s^2)\,dt+Ms(T)^2\right).
$$

The box constraints are closed under uniform convergence. The energy gives an $H^1$ bound on every minimizing sequence, hence weak compactness and uniform convergence along a subsequence by the one-dimensional square-root modulus of continuity. Local Lipschitz continuity of $d$ on the resulting bounded range gives uniform convergence of $Q_s$. The energy is weakly lower semicontinuous, proving attainment. For convex $d$ on the accessible range the state term is convex by composition with increasing convex exponential. Strict convexity of the energy gives uniqueness in this case.

**Global approximation.** Partition both time intervals dyadically, including $t_0$, and minimize the same expression over feasible polygonal paths. Each finite minimum exists by coercivity. These minima decrease to the global minimum since nodal interpolation preserves the bounds and converges strongly in $H^1$ (the derivatives are interval averages). Every subsequential weak limit of minimizing paths is optimal. Convergence of the state term forces convergence of energies and thus strong convergence along that subsequence. This also recovers the controls strongly in $L^2$. For a countable characterization, enumerate feasible nodal vectors on finer rational grids including the endpoints of the concentration bounds, permitting the lower cutoff on the first interval to tend to $-\infty$. Their infimum is the same by continuity. No local critical point is presumed globally minimizing.

**Penalty and regularity audit.** When feasible, the quadratic penalty at a penalized minimizer is bounded by $\varepsilon\min J$ before division by $\varepsilon$. The same compactness argument gives a feasible optimal limit and strong convergence along a subsequence. The feasibility qualification matters for Theorem 3 if bounds are not ordered. Theorem 4 uses $d'$ although (ii) only assumes local Lipschitz continuity. For example $d(s)=(1-s)(1+|s|)$ obeys (ii) at $s_m=1$ but has unequal one-sided derivatives at zero. It supplies a counterexample to unrestricted differentiability. With $d$ continuously differentiable, varying $s$ by $v$ gives the first variation of the unpenalized objective directly,

$$
\lambda\int u(v'+Mv)+\int_0^T d'(s(r))v(r)
\left(\int_r^T \|y(t)\|_2^2\,dt\right)dr .
$$

Add the derivatives of the squared violations divided by $\varepsilon$ for the penalized problem. Boundedness of paths and their variations on the finite interval justifies differentiation. For any feasible path $w$, take $v=w-s$ to get a nonnegative variation at a minimum.

**Machine scope.** TumourControlBox checks consistency, interpolation, integrating factor algebra, boundary energy, penalty and strict convexity identities. SymPy checks the ramp and kink, including the constant-input example. The compactness, density and variation arguments are written.

## 5. Exact invasion profiles with and without proliferation

[Shubina, systems (2) and (15), formulas (6)–(14) and (16)–(26)](https://arxiv.org/abs/1806.10627). Use $y=x-\nu t$ and positive constants. The two existence statements can both be established. We give corrected profiles for the first system and a bounded integral solution for the second.

**No proliferation.** Write $d=D_c$, $D=D_u>d$, $h=1-d/D$, $e=\nu/d>0$, $\chi_c=d$, $\xi=\xi_c$, $\beta=Dh e^2$, $q=1-p=\xi h/(2d)\in(0,1)$. With $T=(1+\exp(ey))^{-1}$ and amplitude $V>0$, take

$$
v=V(1-T)^{2d/\xi},\quad
u=U T(1-T)^h,\quad
c=C T^2(1-T)^{1+h},
$$

$$
U=2d\nu e V^q/(\xi\delta),\qquad
C=D e^2(1+h)(2+h)U/\alpha .
$$

Indeed $T'=-eT(1-T)$. The logarithmic derivatives of $c,u,v$ divided by $e$ are $(3+h)T-2,(1+h)T-1,2dT/\xi$. Thus $dc'+\nu c-\chi_c c u'/u-\xi c v'/v=0$ and $\nu v'=\delta uv^p$. In the enzyme equation $(Du''+\nu u'-\beta u)/u=-D e^2(1+h)(2+h)T(1-T)$, exactly canceled by $\alpha c/u$. Both $u,c$ vanish at both ends and $v$ connects 0 to $V$.

For the printed (13)–(14), set $D=2,d=\nu=\delta=\chi_c=\beta=C_c=C_F=1,\xi=2,\alpha=15/2,p=1/2$. They give all three amplitudes 1, $v(0)=1/2,v'(0)=1/4,u(0)=1/8$. The squared matrix equation has residual $7/128$. The expression above with $V=1$ passes all three equations.

**Proliferation.** Set $\chi=\chi_c,m=\mu_2,H=m\lambda_c,R=\sqrt{\xi H-d\mu_1}>0$. Under the paper's relations

$$
\nu=\xi H/R,\quad q=\xi(\delta\alpha+\beta H)/(m(\chi\alpha+\xi H))\in(0,1),\quad
D=\chi\alpha H(\chi\alpha+\xi H)/[(\delta\alpha+\beta H)R^2],\quad
\lambda_u=\beta R/(\chi\alpha),
$$

take $c=(1+\exp(Ry/d))^{-1}$. For the roots $k_-<0<k_+$ of $Dk^2+\nu k-\beta=0$, define

$$
u(y)=\frac{\alpha}{D(k_+-k_-)}
\left(\int_{-\infty}^y e^{k_-(y-s)}c(s)\,ds+
\int_y^\infty e^{k_+(y-s)}c(s)\,ds\right).
$$

This solves the enzyme equation by differentiation, is bounded and is unique among bounded solutions by the signs of the two roots. The positive convolution kernel integrates to $\alpha/\beta$, hence $0<u<\alpha/\beta$ and $u'<0$. Set $w=1-Au'-Bu$ with $A=HDq/(\alpha\nu)$ and $B=(\delta\alpha+\beta H)/(\alpha m)$. Impose $B\alpha<\beta$ so $w>0$, and take $v=w^{1/q}$. Eliminate $u''$ using the enzyme equation. This gives

$$
w'=-(q\chi/\xi)u'+(Hq/\nu)c-Hq\beta u/(\nu\alpha).
$$

Consequently $\nu w'-q\delta u+qm(1-\lambda_c c-w)=0$ and $\chi(u'+\lambda_u u)+\xi w'/q=R c$. The remaining cell equation is $dc''+\nu c'-2Rcc'+\mu_1c(1-c)=0$, an identity since $c'=-(R/d)c(1-c)$ and $\nu R=R^2+d\mu_1$. For instance $d=\chi=\xi=m=\alpha=\beta=1$, $\delta=\mu_1=1/4$, $\lambda_c=1/2$ give $D=4,\nu=1,q=1/2$ and $w\ge1/4$. This integral representation avoids parameter singularities in hypergeometric expressions.

**Machine scope.** InvasionExactProfiles and its certificate check the fluxes, differential residuals, coefficient constraints, admissible instances and failed printed profile. Positivity and the Green function argument use the integrals above.

## 6. What a moving extinction threshold predicts

[Bastian et al., Model 2, daily update and supplement §1.3](https://arxiv.org/abs/2506.05992).

Put $G(x)=\nu x(r-\mu x^{1/\nu})$ for positive parameters. In the deterministic model, follow $x'=G(x)-s(t)$ until the first zero, then absorb. This gives a continuous piecewise solution with the equation holding almost everywhere. The positive part has strictly negative second derivative. The maximum is at $x_p=[\nu r/((\nu+1)\mu)]^\nu$ with $S=\mu x_p^{1+1/\nu}$.

For constant $0<s<S$ there are exactly two positive equilibria $A<x_p<K$. The sign of the field is negative below $A$, positive between the roots and negative above $K$. Solutions below $A$ hit zero in finite time since the negative drift is bounded away from zero on $[0,x(0)]$ before absorption. Solutions above $A$ tend to $K$. The lower root increases with $s$ at rate $1/G'(A)$ and the upper one decreases. For $s=S$ the double root attracts from above and points below it go extinct. For $s>S$ all positive populations hit zero in finite time. When $s=0$ there is no positive lower threshold. The same lack of a lower positive threshold holds for negative effective loss in the frozen growth equation. For $\nu\ge1$, $G'$ is convex, so the trapezoid bound on $[A,K]$ gives $0\le(G'(A)+G'(K))/2$ since the integral of $G'$ is zero. Equality holds exactly for $\nu=1$. This verifies the growth-to-saturation comparison. In the supplement the dimensionless time giving the stated rescaled field is $\tau=\nu r t$. Division by $\nu r$ instead multiplies that field by $(\nu r)^2$.

**The true moving boundary.** For continuous immune removal $0<s_0\le s(t)\le s_1<S$ on a forward half-line, set $a=A(s_0)$ and $b=A(s_1)$. There is exactly one path $X(t)$ staying in $[a,b]$ for all future times. Solve backwards from any terminal value in this interval at successive later horizons. The vector field at the two endpoints points outward or is tangent in forward time, so the backward solutions remain in the interval. Uniform bounds on the derivative and a diagonal compactness argument give a forward path. Two ordered paths in the band separate at least as fast as $\exp(G'(b)t)$ by the mean value theorem, proving uniqueness. The constant-band case is immediate. Thus any smaller initial value leaves below $a$ in finite time or starts below it, then hits zero by comparison with constant $s_0$. Any larger initial value passes above $b$ or starts there and stays above it by comparison with constant $s_1$. This separates the basins and explains why a frozen threshold need not predict the outcome. If $s(t)$ is periodic, so is the boundary by uniqueness. Without uniform subcriticality no unconditional two-basin result holds, as $s>S$ shows.

**Daily model.** For realized net loss $\ell=s_m-m_{\rm day}$ the step is $\max(0,x+G(x)-\ell)$. For $x>0$ its direction is exactly the sign of $G(x)-\ell$, giving the same instantaneous root test, with realized loss replacing a time average. For $\nu=r=\mu=1$ the two losses $1/8,15/64$ take $1/4$ to $5/16$ then to $75/256$. The new lower root is $3/8$, above the intermediate population. This verifies a reversal while both losses are subcritical. Random future increments can also restart the discrete process at zero. A threshold of the averaged loss is a proxy, not a pathwise guarantee.

**Machine scope.** RichardsMovingBoundary verifies the step test, an exact reversal, scaling and separation inequalities. SymPy checks the fold, derivative signs through factorizations and the same trajectory. The backward construction above concerns the differential equation. The data fits and statistical risk estimates are outside the registered threshold mechanism.

## 7. A positive equilibrium invalidates unconditional stability

[Ramalakshmi et al., Eq. (1), matrix form (3), Theorems 4.3 and 5.4](https://pmc.ncbi.nlm.nih.gov/articles/PMC12606365/).

Use Eq. (1) for the Caputo system with variables $T,A,C,D,U$. Constants below are the coefficients **after** taking the indicated powers. Rate constants before powering may be recovered by taking the reciprocal power. Turn off both inputs and put $D=U=0$. The invariant subsystem for the following positive coefficients is

$$
F_T=2T(1-T/2)-TA-T+A,\quad F_A=C/10+19TA/10-AC-A,\quad
F_C=C(1-C/4)-3AC/[2(1+C)].
$$

Take the remaining coefficients and saturation constants to be one. The point $P_3=(1,1,1,0,0)$ solves all five equations and the stated P3 relations. The first three rows and columns of the Jacobian are

$$
\begin{pmatrix}-2&0&0\\19/10&-1/10&-9/10\\0&-3/4&1/8\end{pmatrix}.
$$

The drug block is lower in the variable order with zero derivatives with respect to the first three variables at this point. Its two eigenvalues are strictly negative. The displayed last two by two block has determinant $-11/16$, so the cubic includes a positive real root. In particular the classical system is unstable on the drug-free face. The positive eigenvalue also lies strictly in the unstable sector for every common Caputo order $0<\alpha<1$, by the [instability theorem of Cong et al.](https://doi.org/10.3934/dcdsb.2017164) applied to the smooth three-state subsystem at an interior point. This disproves the unqualified stability assertion for the actual coexistence point. For the order-one case strict stability of the cubic $\lambda^3+a_1\lambda^2+a_2\lambda+a_3$ follows instead from $a_i>0$ and $a_1a_2>a_3$. For fractional order one must check the [eigenvalue sectors](https://arxiv.org/abs/1512.04989). A negative constant term here forces a positive real root.

Two other printed points should first be tested for zero residual. At P1, $T=10/19$ gives $F_T=90/361$. At P2, $A=0,C=4$ gives $F_A=2/5$. More generally $\eta C>0$ excludes an inactive persistent point when activation has a positive source. In the matrix rewrite the sign of linear T growth is reversed, and multiplying the drug term of the A equation by $AC$ inserts an extra $C$. For example $A=D=1,C=0$ and unit binding constants give a discrepancy of $1/2$ in this term. The explicit equations determine the analysis here.

One can also retain the negative linear growth sign literally in the first row of (3), joining the wrapped drug terms to their rows. In the same invariant subsystem change only the effective $\epsilon_1$ to 5. The first right side is then $-3T-T^2-TA+5A$. The point $(1,1,1)$ still solves the three equations, still satisfies the displayed P3 formulas, and the first Jacobian row becomes $(-6,4,0)$. The characteristic polynomial is $z^3+239z^2/40-135z/16-127/40$, negative at zero and positive at 2. Thus the discrepancy between the two systems cannot rescue unconditional stability. The final sentence of the proof of Theorem 5.4 requires sign conditions that were never deduced from the equilibrium hypotheses. Our examples refute the unconditional theorem, not a conditional application of a valid Hurwitz test.

**Well-posedness survives.** For bounded continuous nonnegative inputs and positive coefficients, the vector field of Eq. (1) is locally Lipschitz in the states in a neighborhood of the nonnegative orthant because the saturation denominators stay positive. The Volterra map $Q_0+I^\alpha F(Q)$ on a bounded ball is a contraction for small time $h$ since its Lipschitz constant is bounded by $Lh^\alpha/\Gamma(1+\alpha)$. The same factor with a bound on $F$ keeps the ball invariant. At a zero coordinate with all others nonnegative the corresponding right side is nonnegative. The Caputo minimum principle therefore gives nonnegativity. For detail, approximate inputs by smooth nonnegative functions and perturb the initial data and all right sides upward by a positive constant. A first contact from above has nonpositive Caputo derivative by the integration-by-parts formula at a minimum, contradicting the strictly positive field. Pass to the limit on compact existence intervals by the Volterra Lipschitz estimate. The ordinary case uses the usual first-contact argument.

For $W=(\gamma_2/\gamma_1)T+A+C+D+U$ in effective coefficients, the $TA$ terms cancel. Logistic terms are bounded above, remaining positive linear terms and bounded inputs give $D^\alpha W\le K(1+W)$. Iterating the integral inequality bounds $1+W$ on finite intervals by $(1+W(0))E_\alpha(Kt^\alpha)$. A bounded solution has a limit at any finite putative endpoint by the integral equation and boundedness of its integrand. On a short continuation interval keep the full previous history fixed and contract the new tail as above. Thus the physical solution exists uniquely on each finite horizon. A failure of the printed stability theorem invalidates the combined conclusion despite this existence result.

**Machine scope.** EndometrialStability verifies the equilibrium, existence of a positive root of the block polynomial, source incompatibility and bounds. SymPy derives the Jacobian from the three right sides and checks the remaining substitutions. The continuation argument and linearized stability criteria are external mathematical steps.

## 8. Two growth modes and an initial-data obstruction

[Nisar et al., Definition 1, Eqs. (1) and (2), sensitivity, Theorems 1 and 3–5](https://pmc.ncbi.nlm.nih.gov/articles/PMC11251283/).

Use the source notation with $i=IL_2,j=IL_{12}$. At $T=C=0$ the ordinary system gives $D=\mu/(\omega+\lambda)$ and $di=\psi j=aZ=\lambda D$. The extra factor $d$ multiplying $\psi j$ in the steady-state display would fail at $d=2$, $i=1/2$, $j=\psi=1$. The extra $i$ derivative in the last row of the general Jacobian should be zero. The two possible growing eigenvalues are

$$
\alpha-\gamma,\qquad \rho\mu/(\omega+\lambda)-\kappa=\kappa(R_0-1).
$$

The other four are $-(\omega+\lambda),-d,-\psi,-a$. Thus strict negativity requires **both** $\alpha<\gamma$ and $R_0<1$. The sign of $\partial_\mu R_0$ is positive. Set all parameters to one except $\alpha=2$. Then $R_0=1/2$, but on the invariant face $C=0$ the tumor equation is $T'=T(1-2T)$. Positive perturbations tend to $1/2$. In particular a single ratio cannot certify stability even in the underlying classical model. No endpoint convention for the fractional derivative is needed for the following independent counterexample.

**Interior fractional order.** At order $\xi=1/2$ and fractal exponent 1, take all parameters and all six initial coordinates equal to 1. The first right side is $-2$ at zero. In Definition 1, read the first display as its Riemann–Liouville type derivative of the convolution with the Mittag-Leffler kernel, whose value at zero is 1. The closing bracket is unclear in the text. For a continuous solution the convolution divided by time tends to $T(0)=1$. Integrating the equation to time $t$ and dividing by $t$ forces $AB(1/2)/(1-1/2)=-2$, impossible since $AB(1/2)>0$. If the factor $T$ were placed inside the kernel argument the same limit would hold for these data. Even the following display, if taken literally as the derivative, has positive initial limit $(1-\xi)/AB(\xi)$ at these data. The continuous positive initial-value claim as stated therefore fails. For a Caputo-type convolution of a locally integrable ordinary derivative the initial convolution would instead tend to zero, still incompatible. These calculations do not assert equivalence of the conventions.

**Corrected classical result.** The ordinary system is locally Lipschitz, each coordinate field points inward or is tangent at zero, and variation of constants preserves strict positivity for strictly positive data. For $W=T+C+D+i/2+j/4+Z/8$,

$$
W'=\alpha T(1-\beta T)-\gamma T-\kappa C+\mu
-(\omega+\lambda/2)D-di/4-\psi j/8-aZ/8 .
$$

Choose $0<\delta<\min(\gamma,\kappa,\omega+\lambda/2,d/2,\psi/2,a)$. Then $W'+\delta W\le\mu+\alpha/(4\beta)$. This gives global existence, uniqueness and boundedness. At equality in either spectral test with the other mode nonpositive, use $D(t)\le D_*+(D(0)-D_*)_+e^{-(\omega+\lambda)t}$ and $T(t)\le T(0)/(1+\alpha\beta T(0)t)$. For stability of the joint zero modes a sharper identity avoids integrating the slow tumor bound. For $D>0$ set

$$
V=T+C+D-D_*-D_*\log(D/D_*).
$$

Then $V'=(\alpha-\gamma)T-\alpha\beta T^2+\kappa(R_0-1)C-(\omega+\lambda)(D-D_*)^2/D$. The only invariant subset of zero dissipation has $T=C=0,D=D_*$ since $D'$ there forces $C=0$. LaSalle and the stable linear cascade prove convergence and stability also at the equalities. A positive growth mode gives instability by perturbing its invariant face. This correction applies to Eq. (1). It does not silently replace the fractional system in Eq. (2).

**Machine scope.** LungImmuneThreshold checks the growth-mode test, escape, sensitivity, mass cancellation, incompatibility and a chain residual. SymPy verifies the full characteristic polynomial and weighted balance. The kernel limit and invariant-set argument are analytical.

## Reproduction

The eight catalogue records link the tested source versions and SHA-256 digests. In a project checkout with the documented Lean and Python dependencies, run the following commands.

~~~sh
python3 scripts/verify_lean.py
python3 scripts/verify_certificates.py
python3 scripts/validate_catalog.py
~~~

The catalogue check covers the local corpus. Public D1 records are verified separately by comparing their questions, status and embedded artifacts to the committed files.
