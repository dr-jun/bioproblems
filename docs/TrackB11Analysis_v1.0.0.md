# Track B · Mathematical audits 11

Each section retains the registered question. A refutation addresses an explicit assertion under its published hypotheses. A verification applies to the stated mathematical target. Numerical simulations and clinical generalizations receive no such endorsement. The analytic arguments below require human review. Formal verification covers only the linked theorems and certificates. The snapshots and original questions are bound by the hashes in each record. No priority claim is made.

## SlabInhibitor · 다층 종양의 성장 억제 최적제어

[Xinyue Evelyn Zhao et al. (2024), Optimal control of treatment in a free boundary problem modeling multilayered tumor growth, arXiv:2410.14114](https://arxiv.org/abs/2410.14114) · ce1–ce5, set, obj, exi, exi-oc, adj, os, thm:os

**Registered target**  We study the optimal control problem of a free boundary PDE model describing the growth of multilayered tumor tissue in vitro.

**Scope before proof**  Nonnegative penalty B including zero, positive physical rates, compatible bounded initial data, finite time, measurable box controls. Existence and characterization of global minimizers of integrated thickness plus quadratic cost, adjoint, small-time uniqueness and endpoints.

**VERIFIED**  A global minimizer exists for every finite horizon. A nested grid limit characterizes the whole optimal set. The adjoint rule has a separate zero-penalty branch and the optimizer is unique for sufficiently short horizons.

The fixed interval is 0<x<1 with x=y/ρ, initial thickness positive, u_x(0)=0,u(1)=1. Use the source compatible C² initial profile in [0,1], s=σ̃ in (0,1), positive μ, B≥0, M≥0. Spatial integrals below are over (0,1). For the stationary specialization the boundary solution is cosh(√(1+m)y)/cosh(√(1+m)ρ), so ρ=C/√(1+m), where tanh C/C=s has exactly one positive solution. The cost derivative changes sign at m(1+m)^(3/2)=C/(4B) when B>0. Clip this root at M. For B=0 take M. The strict est:u bound cannot include initial time for u₀≡1. The weak bounds hold there and are strict inside for positive time.

**State and compactness.** Put H=μ∫(u−s), A=ρ⁻². Given continuous trial H in [−μs,μ(1−s)], take ρ=ρ₀ exp∫H and solve the linear state equation. The maximum principle gives 0≤u≤1. For clarity, the uniform estimates used here follow by changing time to ∫A, lifting the constant boundary by 1, and applying the heat equation Lᵖ estimate with one Dirichlet and one Neumann end. The first derivative term is absorbed by spatial interpolation, leaving a constant depending on the finite horizon and data. Equivalently one can reflect evenly at zero. The new clock is uniformly bi-Lipschitz. The mixed initial traces hold, and p>3 gives compactness of u and u_x in continuous norm. The map to μ∫(u−s) is continuous by uniqueness of the frozen equation and compactness. Schauder gives a fixed point. The bounds for ρ follow by integrating H.

Here and below constants can be chosen uniform on subintervals of a bounded horizon using the heat estimate with zero initial differences. In particular u_x is bounded and ∫‖u_xx‖₂²dt is bounded. For two states write U=u₁−u₂, R=ρ₁−ρ₂, h=m₁−m₂. The equation for U has principal part A₁U_xx, bounded transport and reaction, and forcing
(A₁−A₂)u₂xx+(H₁−H₂)x u₂x−h u₂.
Testing with −U_xx and using |H₁−H₂|≤μ‖U‖₂, |A₁−A₂|≤C|R| and Poincaré gives
d(‖U_x‖₂²+R²)/dt + c‖U_xx‖₂² ≤ C(1+‖u₂xx‖₂²)(‖U_x‖₂²+R²)+C|h|².
Thus X=sup(‖U_x‖₂+|R|)+‖U_xx‖₂,space-time ≤C‖h‖₂,time, proving uniqueness. Weak-star compactness of the control box and the uniform state compactness pass the products m u to the limit. Lower semicontinuity gives an optimizer. A global characterization independent of stationarity uses the finite sets of controls constant on 2ⁿ equal bins with values jM/2ⁿ for j=0,…,2ⁿ. Their minimum costs decrease to the global value by L² density (cell averages then rounding) and the estimate above. The weak-star cluster points of controls within o(1) of those minima are exactly the optimizers, by lower semicontinuity and the same approximation of each optimizer.

**Adjoint and short-time result.** Linearize using δH=μ∫U and δA=−2R/ρ³. Subtraction after dividing by the variation size and the preceding estimate show convergence to the linearized solution: each remainder is a product of a uniformly small state difference and a bounded quotient in L², including (δA)U_xx. For admissible line segments this gives the one-sided derivative. Integration by parts with terminal w=λ=0 and w_x(0)=w(1)=0 yields

    −w_t = A w_xx − H(xw)_x − (1+m)w + μ∫w x u_x + μλρ
    −λ′ = 1+λH+2ρ⁻³∫w_x u_x
    δJ = ∫ (2Bm−∫wu) h dt.

These are linear backward equations. Testing the first with −w_xx in reverse time and the second with λ bounds sup(‖w_x‖₂+|λ|)+‖w_xx‖₂,space-time by C via Young and Gronwall. Mixed Laplacian eigenfunction truncations obey these same bounds, so weak compactness gives existence and the homogeneous difference estimate gives uniqueness. Pointwise variation gives the displayed clipping rule, or for B=0 choose M when ∫wu>0, zero when negative, and any box value at zero as a necessary condition. The grid criterion remains sufficient at all horizons.

For short T, in reverse time l=T−t, the same energy estimate with forcing one gives sup(‖w_x‖₂+|λ|)+‖w_xx‖₂,space-time ≤ C√T. For two optimality systems let Y be the corresponding difference norm. In the subtracted equations coefficient variations multiply bounded terms, the diffusion variation costs at most CX‖w₂xx‖₂,space-time, and the direct control variation costs ‖h‖₂,time sup‖w₂‖₂. The remaining state terms (including the product with U_x in the scalar equation) cost at most C√T X. Absorbing terms linear in the unknowns by the same energy estimate gives Y≤C√T(X+‖h‖₂,time). For B>0 projection is Lipschitz and gives ‖h‖₂,time≤C_B√T(X+Y), so X=Y=0 for sufficiently small T. For B=0, on every reverse interval [0,l] the uniform C√l bound gives λ(l)=l+O(l^(3/2)). Testing w alone or using the maximum principle with the bounded integral term gives ‖w(l)‖∞≤C∫₀ˡ(|λ|+‖w‖∞)ds=O(l²). Thus the spatially constant forcing μ(λρ+∫w x u_x) is strictly positive for small l>0. The maximum principle gives ∫wu>0 and m=M almost everywhere. This also handles the zero-width control box. No long-horizon uniqueness is assumed.

**Machine coverage**  [Lean](../lean/BioProblems/Proofs/SlabInhibitor.lean) proves the following. Projection inequality, sharp quadratic gap, zero-penalty minimizer for positive switching function, initial endpoint and contraction algebra. [SymPy](../certificates/optimal-control-treatment-free-boundary-241014114/verify.py) checks the following. Linearization, divergence term, projection and averaging identities.

## DystrophinBranch · 디스트로핀과 종양 평형의 안정성

[Padder A et al. (2024), A mathematical model to study the role of dystrophin protein in tumor micro-environment, Scientific reports](https://doi.org/10.1038/s41598-024-78800-w) · Eqs. (1)–(9), stability and bifurcation sections

**Registered target**  Jacobian matrix and Routh-Hurwitz stability techniques were used to determine equilibrium points, perform stability and bifurcation analysis, and establish the conditions required for the stability of the proposed model.

**Scope before proof**  Positive biological coefficients. All finite equilibria, admissibility and stability, including singular denominator and critical r and f. Test the claimed stability boundaries.

**DISPROVED**  The proposed finite stability thresholds are not the zeros of the true determinant. The second equilibrium is never strictly biological for positive rates.

The origin has eigenvalues −k₂ and r. For T≠0, D=−k₁T/k₂ and PT=Krk₂. At P=0 no second finite equilibrium exists. Otherwise D,T have opposite signs, and at D=0,T>0 the field even points outside the biological quadrant. Eqs. (4)–(7) add fk₁T to the diagonal product in the characteristic determinant, but the off-diagonal product must be subtracted. At the witness above the true constant is 2, the printed one 6, and the discriminants are 8 and −8.

On the extended plane det J=rk₂ and tr J=−k₂(1+r²/P). This gives stability for P>0 or P<−r² and instability for −r²<P<0, with a singularity at P=0. At k₁=k₂=K=r=1 and f=2 the second state (1,−1) has trace zero and determinant one. The imaginary pair crosses transversally as f varies since the trace derivative is −r²k₂Kk₁/P². The negative f threshold printed in Eq. (9), even if allowed, yields determinant rk₂ rather than zero. No conclusion about a nonlinear cycle follows solely from a trace crossing. The positive-rate witness and the entire determinant identity refute the published bifurcation calculation.

**Machine coverage**  [Lean](../lean/BioProblems/Proofs/DystrophinBranch.lean) proves the following. Nonexistence in the positive cone, correct determinant, numerical contradictions and imaginary-root witness. [SymPy](../certificates/mathematical-role-dystrophin-protein-tumor-4159802478800w/verify.py) checks the following. Equilibrium substitution, trace, determinant, threshold and derivative.

## DiskRobinCycle · 혈관이 있는 원판 종양의 소멸 문턱

[Xinyue & Zhao (2026), A free-boundary model of vascularized tumor growth with time-periodic coefficients, arXiv:2606.11501](https://arxiv.org/abs/2606.11501) · seqn1–seqn6, dich, thm:pos, thm:vanish, thm:periodic, thm:persist

**Registered target**  We prove a vanishing-persistence dichotomy governed by the averaged coefficients $\barφ$ and $\barψ$: if the average nutrient supply does not exceed the average nutrient demand, namely $\barφ\le \barψ$, the tumor radius tends to zero; if the average supply exceeds the average demand, namely $\barφ>\barψ$, the tumor persists and converges to a unique...

**Scope before proof**  Radial disk, positive periodic supply and demand, all initial radii >0. Both directions of the averaged dichotomy, equality, existence, uniqueness and attraction. The separate nonradial theorem is outside the registered radial target.

**VERIFIED**  For positive periodic supply and demand the radial dichotomy, including equality and global attraction on positive radii, holds.

After separation, the regular radial nutrient is αφ I₀(r)/(I₁(R)+αI₀(R)). Pressure is μψr²/4−μu plus the unique constant giving boundary curvature 1/R. The identity (rI₁)′=rI₀ gives the stated radius equation. Work with positive continuous periodic φ,ψ. The additional physical inequality preceding change of variables forces φ>ψ where imposed. The mathematical dichotomy below also covers independent coefficients, so the extinction case has content.

Put h=I₁(R)/(R I₀(R)). In x=R² the positive denominator series has coefficients b_n=1/(4ⁿ(n!)²), and the numerator coefficients are b_n/(2(n+1)). For 0<x<y cross-multiply h(x)−h(y), pairing indices m<n. Each pair gives b_m b_n times the positive product proved in Lean, and absolute convergence justifies rearrangement. Thus h decreases from 1/2. The response αh/(α+Rh) decreases strictly and tends to zero by the bound α/R.

The log radius has bounded derivative, hence global solutions. The time-T map P is strictly increasing by uniqueness. The ratio P(R)/R is strictly decreasing by integrating the log derivative along strictly ordered solutions. At zero and infinity, bounded log displacement gives respective limits exp(μT(mean φ−mean ψ)/2) and exp(−μT mean ψ/2). Consequently P(R)<R everywhere when mean φ≤mean ψ. Otherwise there is exactly one positive fixed point, with positive displacement below and negative above. The iterates converge monotonically in each case by continuity. Log separations never increase, giving convergence throughout each period for a positive limit. For zero use the bounded log displacement. This finishes the radial claim through the truncated end of the seed question as specified by theorem dich.

**Machine coverage**  [Lean](../lean/BioProblems/Proofs/DiskRobinCycle.lean) proves the following. Strict coefficient ordering, the pairwise inequality, Robin transform and mean obstruction. [SymPy](../certificates/free-boundary-vascularized-tumor-growth-260611501/verify.py) checks the following. Bessel flux and radial equation, boundary cancellation, coefficient ratios and small-radius limit.

## NecroticPeriodicInput · 괴사 종양의 주기적 영양 공급

[Huijuan Song et al. (2021), Analysis of a nonlinear necrotic tumor model with angiogenesis and a periodic supply of external nutrients, arXiv:2110.04688](https://arxiv.org/abs/2110.04688) · Eqs. (1.1)–(1.5), (1.7), A1–A3, thm-1.1

**Registered target**  The well-posedness and asymptotic behavior of solutions are studied.

**Scope before proof**  Continuous positive periodic boundary data including crossings or plateaus at σD. Nonlinear consumption and net production under A1–A3. Well-posedness for all R0>0, extinction iff mean S≤0 and unique periodic attraction otherwise.

**VERIFIED**  The periodic necrosis criterion is exact including equality, intervals below threshold and contact at the death level.

**Radial boundary lemma used in both necrosis papers.** Denote the external value by P, death threshold by D, vessel coefficient by β, radius by R and nutrient by U. Write F(U)=f(U) for U>D and zero otherwise. The radial flux obeys
(r²U′)′=r²F(U), U′(0)=0, U′(R)=β(P−U(R)).
Interpret the equation almost everywhere with continuous flux at the interface. S is −ν at and below D and g above. Both F and S are nondecreasing, strictly increasing on the live side, by A1–A3. In the constant paper g′ cannot vanish on an interval. For P≤D the unique field is constant P. Uniqueness follows by subtracting two equations, multiplying by their difference and integrating, since the gradient energy, boundary square and monotonicity term sum to zero.

For P>D shoot outward in physical radius. Before shooting, extend f above the maximum external value linearly or by any positive nondecreasing Lipschitz extension. A live profile starts at a centre value c≥D with zero slope. The other family stays at D up to a radius h∈[0,R] and then starts from D with zero slope using the live equation. On the live part the integral equation is
U(r)=c+∫[h,r] (s−s²/r) f(U(s)) ds
with c=D if h>0. Its nonnegative bounded kernel gives existence by successive approximation with factorial bounds on finite intervals and continuous dependence on c,h,R by the same series. The derivative follows from the flux integral, including zero at the centre. The initial plateau is legitimate because F(D)=0. A solution cannot start below D and later grow. On the live part U′>0 and U″≥f(U)/3 by the flux bound. The shooting output U(R)+U′(R)/β increases strictly as h decreases from R to 0 and then c increases from D to P, by comparing the integral equations and boundary fluxes. It starts at D and ends above P. Thus the unique shot never needs the extension, depends continuously on P,R, and exhausts all possibilities. The live region shrinks to zero measure at P↓D for fixed R.

**Ordering in size.** At fixed P>D let R₂>R₁. The larger ball has strictly smaller surface nutrient. Otherwise write profiles inward in depth z=R−r. The larger profile starts at least as high with at least as large inward derivative by the Robin condition. While the smaller ball is live and both derivatives are negative, the difference W satisfies
W″−2W′/(R₂−z)=f(U₂)−f(U₁)+2U₁,z[1/(R₂−z)−1/(R₁−z)].
The right side is positive while ordered for z>0. Hence W′ becomes strictly positive and stays bounded below by a positive constant beyond any interior depth. The larger profile cannot hit D while above the smaller. At the smaller profile's first zero inward slope this would give positive inward slope for the larger, impossible. This comparison also handles the case of initial equality, by strict acceleration at the surface.

On rescaling to x=r/R, the larger profile lies below the smaller everywhere. On any positive difference set the radial Laplacian of that difference is nonnegative since R₂²F(U₂)≥R₁²F(U₁) there. Test with the positive part, which vanishes at the boundary. Thus G(P,R)=∫₀¹ S(U(Rx))x²dx decreases strictly for P>D by the strict surface gap. Let jᵢ=∫₀¹ F(Uᵢ(Rᵢx))x²dx. Then Rᵢ jᵢ=β(P−Uᵢ(Rᵢ)), so

    f(D) ΔV ≤ j₁−j₂ ≤ (R₂−R₁) j₁/R₂,

where ΔV is lost live volume measured with weight x². This controls the jump of S. For fixed P and radii bounded away from zero, the scaled profiles differ by O(R₂−R₁) uniformly. Indeed in physical coordinates the smaller solution dominates on the common ball: the larger has smaller boundary value there, so apply comparison. Their maximum difference is at the smaller surface by subharmonicity, and the surface gap is ≤(R₂−R₁)j₁/β by the flux identity. The radial derivative bound U′≤Rf(P)/3 controls the shift. Together with the ΔV estimate this proves local Lipschitz continuity of G in R. Joint continuity follows from shooting off P=D and the bound f(D) times live volume ≤β(P−D)/R as P↓D. For small R the surface deficit and interior variation are O(R) and O(R²) respectively. Thus G tends to S(P)/3 for fixed P. For large R the same flux bound on live volume yields G→−ν/3.

**Periodic input.** The scalar equation q′=G(φ(t),exp q), q=log R, has continuous bounded right side and unique forward trajectories by monotonicity in q. Hence global existence, continuous dependence and order preservation. Let Q be the period map on q. Its displacement is nonincreasing since distances do not increase. If φ exceeds D on some interval the decrease in displacement is strict for any distinct starting pair, since either the trajectories meet or distance strictly decreases there. By bounded displacement on a cycle and dominated convergence the end limits at −∞ and +∞ are respectively period times mean S(φ)/3 and −period times ν/3. In particular times of equality φ=D use the actual −ν value, even on a set of positive measure.

For nonpositive mean the displacement is strictly negative everywhere, also when φ never exceeds D since the field is then constant negative. Iteration tends to −∞, as any finite lower limit would be a fixed point. For positive mean there is a unique fixed point. Increasing or decreasing iterates approach it from their respective sides by order and continuity. Bounded displacement and nonexpansion within a cycle transfer these conclusions to all times, giving the converse and periodic attraction in radius. Reconstruct the nutrient at each time by the unique shot. No uniform separation of φ from D is needed.

**Machine coverage**  [Lean](../lean/BioProblems/Proofs/NecroticPeriodicInput.lean) proves the following. Correct jump ordering, radial comparison sign, thin-shell bound, logarithmic contraction and absence of a bounded descending critical orbit. [SymPy](../certificates/nonlinear-necrotic-tumor-angiogenesis-period-211004688/verify.py) checks the following. Normalized live volume, radial divergence, limiting regimes and interface algebra.

## NecroticCoreTransition · 괴사 중심부의 출현과 소실

[Huijuan Song et al. (2020), Analysis of a nonlinear free-boundary tumor model with angiogenesis and a connection between the nonnecrotic and necrotic phases, arXiv:2008.08770](https://arxiv.org/abs/2008.08770) · Eqs. (1.1)–(1.5), (2.31), (3.1), A1–A3, thm-1 through thm-3

**Registered target**  The well-posedness and asymptotic behavior of solutions are studied.

**Scope before proof**  Constant supply above death threshold, Robin condition, general nonlinearities. Stationary and transient existence, uniqueness, uniform nutrient convergence, critical supply, crossing times and equality cases.

**VERIFIED**  The stationary radius, nutrient limit and phase changes follow from the monotone growth law and a second threshold defined by central shooting.

Use the radial boundary lemma in NecroticPeriodicInput above, with constant P>D. Locally Lipschitz G and the global bounds −ν/3≤G≤g(P)/3 give global existence and uniqueness for every R₀>0. The strict decrease and endpoint limits imply extinction for P≤σ̃, including equality, and exactly one stationary radius Rₛ attracting every positive initial value for P>σ̃. A monotone trajectory cannot pass through a stationary value by uniqueness. Its finite positive limit must be stationary. Uniform profile convergence on the rescaled ball follows by continuity of shooting. On the moving physical domain the paper evaluates Uₛ even at radii beyond Rₛ when approaching from above. Use the constant boundary extension Uₛ(min(r,Rₛ)) or restrict to the overlap. Uniform continuity and |r−rRₛ/R|≤|R−Rₛ| then prove the asserted uniform convergence with this domain convention.

Let W be the live central shot from D with no plateau. It exists at every radius by the bounded derivative hypothesis on f. Its surface functional P(R)=W(R)+W′(R)/β increases from D to infinity since W≥D+f(D)R²/6 and W″≥f(D)/3. Its inverse R_c(P) separates h=0 from h>0 by shooting. At this radius G is ∫₀¹g(W(R_c x))x²dx, strictly increasing in P and negative at P=σ̃ because the surface is strictly below P. It becomes positive: W(R_c x) eventually exceeds any fixed threshold for x>0 and g is bounded below by g(D) there. Use a fixed positive lower bound off an arbitrarily small central interval. This proves existence and uniqueness of the second threshold P*.

For σ̃<P<P* one has Rₛ<R_c, for P>P* one has Rₛ>R_c. A trajectory starting strictly across the interface from its limit crosses R_c once in finite time by continuity, monotonicity and convergence. Starting at the interface it moves to the indicated side immediately. The equality point is nonnecrotic in the zero-volume sense. If P=P* then Rₛ=R_c and uniqueness backward locally prevents finite contact unless the solution starts there. In the extinction case any initially present core also disappears in finite time. These statements include the two phase-transition assertions.

**Machine coverage**  [Lean](../lean/BioProblems/Proofs/NecroticCoreTransition.lean) proves the following. Root ordering, signed drift and the live-shell modulus estimate from the flux inequalities. [SymPy](../certificates/nonlinear-free-boundary-tumor-angiogenesis-200808770/verify.py) checks the following. Integrated mass, central quadratic barrier, interface flux and drift.

## StemDelayBalance · 암 줄기세포의 분화 지연과 평형

[Essongo FE et al. (2024), Dynamics of a diffusive model for cancer stem cells with time delay in microRNA-differentiated cancer cell interactions and radiotherapy effects, Scientific reports](https://doi.org/10.1038/s41598-024-55212-4) · Eqs. (1)–(3), Table 1, linear stability through Eq. (11)

**Registered target**  The stability of the model system is studied by using a Hopf bifurcation analysis.

**Scope before proof**  No-flux square, homogeneous equilibria underlying the published stability and Hopf assertion, Table 1 ranges, nonnegative populations and delayed histories. Test the universal E(2) stability premise and correct force balance.

**DISPROVED**  The asserted family E(2) contains non-equilibria even with the strict stability assumptions. The dedifferentiation balance fixes the microRNA concentration uniquely when a positive point exists.

Constant fields satisfy the square's no-flux conditions and remove all Laplacians. Constant histories remove delay from the equilibrium test. Set a=0 and use the Table 1 mitotic rate ε=1. The two cell equations sum to S−dD. A nonzero state therefore requires D=S/d and q(m)=d. Moreover m=(γ/α)exp(−S/S₀). The zero-cell state likewise requires m=γ/α instead of arbitrary m.

Take d=36.5, q₀=73, m=1, m₀=σ=0.05, α=0.3, γ=1. The paper's d<q₀ and m<γ/α hold. Its S=−0.038 log(0.3)>0, D=S/d make the microRNA equation stationary, but tanh(19)>0 makes q>d. The S derivative is positive and the D derivative negative at every point. Consequently the reported state cannot be stable for delays below a positive critical delay, including zero. This directly refutes the asserted family and the Hopf argument about that family, without excluding Hopf at an actual steady state.

The corrected m=m₀+σ artanh(2d/q₀−1) exists at a positive S exactly if 0<d<q₀ and 0<m<γ/α. Here m=m₀, with S and D recomputed. For a Neumann mode of negative Laplacian eigenvalue ν≥0 put A=1+D_Sν, B=2d+D_Dν, C=α+D_mν and k=D q′(m)αm/S₀. The a-mode has eigenvalue −α−D_aν and drives the others triangularly. Scaling the microRNA perturbation by S₀/(αm) gives characteristic rows (z+A,−dE,−kE), (−2,z+B,k), (1,0,z+C), where E=exp(−zτ). The certified determinant is (z+A)(z+B)(z+C)−E[2d(z+C)−k(z+B)+dk]. At zero delay all modes have positive coefficients. The linear coefficient is AB−2d+C(A+B)+k and the constant C(AB−2d)+k(B−d). Multiplying the linear coefficient by A+B+C exceeds the constant since AB≥2d and A+C+d>0. Thus the corrected point is linearly stable at zero delay. Whether a specified simulation crosses a Hopf point after choosing the corrected equilibrium is a separate calculation.

**Machine coverage**  [Lean](../lean/BioProblems/Proofs/StemDelayBalance.lean) proves the following. Necessary and sufficient cell balance, sign of residuals, a corrected pair and empty-state constraint. [SymPy](../certificates/dynamics-diffusive-cancer-stem-cells-41598024552124/verify.py) checks the following. Switch value, positive residual and characteristic polynomial including homogeneous zero delay.

## EffectorRadiusScale · 혈관화 종양과 면역세포의 평형 수

[A. I. Reppas et al. (2015), In silico tumor control induced via alternating immunostimulating and immunosuppressive phases, arXiv:1507.06614](https://arxiv.org/abs/1507.06614) · eq:TE_1, eq:TE_2, tab:params, Figs. 1–2 and perturbation example

**Registered target**  Bifurcation analysis allows for the exploration of model's dynamic behavior and the determination of these parameter regimes that result in immune-mediated tumor control.

**Scope before proof**  Original unforced model, cells as printed in the table. Recruitment r and vascularization B. Test the claimed pair of positive fixed points and associated spiral and saddle classification at stated parameter values, including possible scale ambiguity.

**DISPROVED**  With the tabulated cell units the two positive fixed points cannot coexist in the reported recruitment range. There is exactly one positive fixed point, a saddle, at B=0.8 and r=0.6.

Use the paper's values λ_M=1.34, λ_A=0.14, d₀=0.37, d₁=0.01, K=2.72, c=0.03 per cell per day, σ=0.13×10⁵ cells per day. The following works simultaneously for 0.4≤B<1 and 0.57≤r≤0.6. Put P=(d₀−rL)H+0.01R³. Positive fixed points require E=GH/c and GP=cσ=390. The radial correction h(X)=(coth X−1/X)/X is positive, below 1/3 and satisfies (Xh)′>0. Indeed X cosh X−sinh X has positive derivative, (3+X²)sinh X−3X cosh X has derivative X(X cosh X−sinh X)>0, and sinh X>X. Thus 0<G≤0.4 and R²G increases strictly.

For R≤10, H≤11 and P≤0.37·11+10. Hence GP<390. For R≥10, d₀−rL<0 and
RP′−2P=0.01R³+(d₀−rL)[(1−B)(H−1)−2H]−3rL(1−L)H>0,
because the last loss is bounded by 3·0.6·2.72(1+R)/R³<1. Thus P/R² is strictly increasing, tends to infinity, and on its positive part GP=(R²G)(P/R²) increases strictly with positive derivative. Exactly one positive root exists. Along E=GH/c the effector residual is σ−GP/c, so at that root det J=(cR/H)(−(GP)′/c)<0. At R=0 the continuous limiting state is E=σ/d₀, with radial per-capita limit 0.4−cσ/d₀<0, giving attraction from sufficiently small positive radii.

The quoted small-radius spiral and saddle pair therefore cannot describe the printed, unforced equations in those units. A change from cells to units of 10⁵ cells multiplies c by 10⁵ and divides σ by 10⁵, preserving cσ. Changing only one coefficient could change the dynamics, but no undocumented calibration is assumed. This is a mathematical counterexample to the reported regime. It does not determine which values were used in the authors' software.

**Machine coverage**  [Lean](../lean/BioProblems/Proofs/EffectorRadiusScale.lean) proves the following. Elimination, exclusion of radii up to ten, derivative margin, uniqueness of an increasing product and the determinant sign. [SymPy](../certificates/silico-tumor-control-induced-alternating-150706614/verify.py) checks the following. Response derivative, elasticity, equilibrium substitution, large-radius bounds and source scale.
