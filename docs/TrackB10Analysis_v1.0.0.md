# Track B · Mathematical audits 10

Each section retains the registered question. A refutation addresses an explicit assertion under its published hypotheses. A verification applies to the stated mathematical target. Numerical simulations and clinical generalizations receive no such endorsement. The analytic arguments below require human review. Formal verification covers only the linked theorems and certificates. The snapshots and original questions are bound by the hashes in each record. No priority claim is made.

## FlatNutrientCycle · 다층 종양의 주기적 영양 공급과 소멸

[Wenhua He & Ruixiang Xing (2021), The existence of periodic solution and asymptotic behavior of solutions for a multi-layer tumor model with a periodic provision of external nutrients, arXiv:2109.14291](https://arxiv.org/abs/2109.14291) · LaTeX labels 1.13–1.155, thm:1.1a′, thm:1.1′, thm:1.2 and 1.17

**Registered target**  In this paper, we give a complete classification about $Φ(t)$ and $\widetildeσ$ according to global stability of zero equilibrium solution or global stability of the positive periodic solution.

**Scope before proof**  Positive periodic supply and positive constants, all positive thicknesses and zero. Global solutions, both threshold directions including equality, unique periodic orbit, exponential rate and uniformity in initial data.

**VERIFIED**  The registered classification holds with equality on the extinction side. The additional exponential estimate needs an initial-data dependent prefactor.

Write s for the positive threshold. Strictly positive continuous T-periodic Φ is bounded. Substitution of the stated nutrient and pressure fields gives the displayed velocity by the boundary flux. This scalar vector field is globally Lipschitz in thickness, and zero is invariant. The first proof in §2 drops μ. The valid bounds on r′/r are −μs and μ(max Φ−s). For μ=2, Φ=s=1 and r>2 even the printed lower bound fails.

Let P be the time-T map. It is continuous and strictly increasing by uniqueness. For r>0, h(r)=tanh(r)/r decreases strictly from 1 to 0 since the derivative of r sech²r−tanh r is negative. The integral of μ(Φh(r)−s) over a cycle is log(P(x)/x). Thus P(x)/x decreases strictly with initial x, by strict ordering for the whole interval. Its limits are exp(μT(mean Φ−s)) and exp(−μTs), by the velocity bounds and dominated convergence. At or below the threshold P(x)<x for all x>0. Above it there is exactly one positive fixed point with displacement positive below and negative above. Monotone iterates converge to the indicated fixed point, and bounded amplification on each cycle gives continuous-time convergence and Lyapunov stability. Zero stays zero, and above threshold is unstable.

Along the positive periodic solution r*, integration of the variational equation gives log P′(r*(0)) = μ∫Φ(sech²r*−h(r*)) dt < 0 over one cycle. A fixed neighbourhood is therefore contractive with any fixed factor between that multiplier and one after shrinking the neighbourhood. Entry time depends on x. Iteration and the within-cycle bound give C(x) exp(−δt) with a common δ>0. The quantifier order in LaTeX label 1.17 cannot hold literally. Sending t down to zero would bound |x−r*(0)| by C for every x>0. This corrects the extra rate assertion while proving both branches of the registered stability classification.

**Machine coverage**  [Lean](../lean/BioProblems/Proofs/FlatNutrientCycle.lean) proves the following. Convergence of every positive return sequence under the proved return-map signs, the velocity bounds and the uniform-constant obstruction. [SymPy](../certificates/existence-periodic-solution-asymptotic-behavio-210914291/verify.py) checks the following. Pressure, flux, ratio derivative, multiplier integrand and critical expansion.

## CmlEnergyLandscape · 만성 골수성 백혈병의 면역 평형

[Haifeng Zhang et al. (2025), A tumor-immune model of chronic myeloid leukemia with optimal immunotherapeutic protocols, arXiv:2503.13516](https://arxiv.org/abs/2503.13516) · eq:model_1, thm2.a, thm2.b, thm2.2_p, thm2.2, thm2.aaa

**Registered target**  We examine the existence of equilibria, the asymptotic stability of the positive steady state, and the global stability of the tumor-free equilibrium.

**Scope before proof**  Untreated logistic system with positive rates and nonnegative sources and data. All equilibria, positive-state stability, tumour-free global stability, equality, multiplicities and zero sources, including Ω and its invariant boundary.

**VERIFIED**  An explicit cubic and a dissipative energy give a sign test for all equilibria. Global tumour-free attraction holds exactly when there is no positive tumour root.

Use c=γ_c, d=d_e, e=γ_e, k=k_n, m=d_n, u=α_n, s=s_e, v=s_n. Write H=T/(T+g), M=m+kH, D=d+eT. The logistic system is
T′=T[a(1−bT)−cE], E′=s+ukNH−DE, N′=v−MN.
Boundary signs, logistic comparison and the last two forced linear equations imply nonnegativity, boundedness and global existence. At T=0 convergence to (0,s/d,v/m) follows immediately. For T>0 put n=v/M, L=a(1−bT)/c and F=s+uknH−DL. Every positive T equilibrium has N=n,E=L, and is exactly a root in (0,1/b] of P=c(mg+(m+k)T)F. Thus one can count even multiple roots by cutting at the real zeros of the quadratic P′, testing each endpoint once and counting sign changes on open intervals. P(0) has the sign of cs−ad. P(1/b)>0 unless both sources vanish, when T=1/b is the only nonzero root. If s=0<v the origin in T is unstable and there is an interior root. For v=0 use N=0 and solve s=DL. Both sources zero give convergence to (1/b,0,0) for T>0 by decaying N and E and logistic comparison.

The Δ* condition in the paper gives nondecrease of F/D, enough for uniqueness since the rational function cannot be constant on an interval. Strict derivative positivity does not follow. For c=d=e=g=k=m=u=1, v=16, s=11, a=16, b=1/4, the derivative is 4−27/(1+T)²+32/(1+2T)², nonnegative with equality at 1/2. At any interior root the cubic characteristic polynomial is
(λ+M)(λ²+(abT+D)λ+Z)−Q with Z=abTD+cT(uknH′−eL), Q=cTuk²nHH′≥0. The constant MZ−Q equals McTF′. Positive slope implies the Hurwitz inequalities, negative slope gives a positive real root. In particular e<bd alone gives F′>0 since (nH)′≥0 and (DL)′<0, proving the stated positive-state sufficient condition.

**Energy proof including multiple roots.** Put q=log T, w=log(1+T/g), p=q′ and U′(q)=cF(exp q). Direct differentiation gives
p′=−(abT+D)p−cF−cukH(N−n).
For v>0, n(w)=v/(m+k−k exp(−w)) is strictly decreasing. Its inverse z(N)=−log((m+k−v/N)/k) is defined for N>v/(m+k), including N>v/m. Every trajectory eventually lies a fixed distance above this lower endpoint by bounded T and scalar comparison. Define

    V = p²/2 + U(q) + cuk ∫[n(w),N] (w−z(r)) dr.

The integral is nonnegative, vanishing just at N=n. Its moving lower endpoint contributes zero. Since w′=Hp,
V′=−(abT+D)p²+cuk(w−z(N))M(n−N)≤0,
with equality precisely at p=0,N=n. In a compact positive-T region the largest invariant subset of equality consists of equilibria. For v=0 use V=p²/2+U(q)+B N². Here N′=−MN. Young's inequality bounds cuk|p|NH by dp²/2+(cuk)²N²/(2d), so any 2Bm>(cuk)²/(2d) works with the same strictness.

Consequently an isolated positive root attracts locally and is stable precisely when F changes from negative to positive. Indeed a strict potential minimum traps a compact sublevel and the invariance principle applies. In every other case arbitrarily near points with p=0,N=n have lower energy and cannot stay in a small isolating compact neighbourhood, since they would have to converge to that root. This also covers the boundary N=0. At 1/b with both sources zero the linear eigenvalues are negative.

The tumour-free linear eigenvalues are a−cs/d, −d and −m. At equality U extends continuously to T=0 because F=O(T). The same energy extends there with w=0, p=a−cE. Positive F immediately to the right gives a strict relative minimum, with the equality set invariant only at the equilibrium locally. Negative F gives lower-energy points arbitrarily close and instability as above. If there is no nonzero root then F>0 everywhere on (0,1/b], so the tumour-free state is locally attracting. If liminf T=0, the compact omega-limit set contains a boundary point, hence also the boundary equilibrium by forward invariance. Local attraction gives convergence. Otherwise the tail is compact away from zero and the energy principle would force a nonzero root. Conversely any such root itself obstructs global attraction. This proves the exact test, including the paper's sufficient condition a<cs/(d+e/b) and its equality when s>0, since then DL<s for T>0.

**Machine coverage**  [Lean](../lean/BioProblems/Proofs/CmlEnergyLandscape.lean) proves the following. Clearing denominators, intermediate-value existence, energy cancellation, strict dissipation, the cubic Hurwitz margin and a tangent example. [SymPy](../certificates/tumor-immune-chronic-myeloid-leukemia-250313516/verify.py) checks the following. Full characteristic determinant, cubic endpoints, derivative relation and feedback identities.

## AntigenDelaySwitch · 면역 반응 지연에 따른 안정성 전환

[Monika Joanna Piotrowska (2015), An immune system-tumour interactions model with discrete time delay: model analysis and validation, arXiv:1505.02030](https://arxiv.org/abs/1505.02030) · system:onedelay, incond, existence, trivialss, pmn, cqp, criticaldelay2

**Registered target**  The basic mathematical properties of the considered model, including the global existence, uniqueness, non-negativity of the solutions, the stability of steady sates and the possibility of the existence of the stability switches, are investigated when time delay is treated as a bifurcation parameter.

**Scope before proof**  The scalar stimulus of the delayed system under the respective A assumptions. Continuous nonnegative histories, all nonnegative delays. Existence, uniqueness, positivity, stability including marginal cases and switch or Hopf claim, including limiting period.

**PARTIAL**  For the scalar stimulus the strict slope cases have zero or one stability switch. This corrects the linearization and supplies the transversal Hopf test, with marginal nonlinear cases still open here.

The theoretical system uses a single-argument f, as stated after the two illustrative response laws. For nonnegative histories, y=y(0)exp∫(1−x) and variation of constants for x with source dω imply nonnegativity. On finite intervals y≤y(0)e^t and x′≤dω+dρx. Local Lipschitz uniqueness and continuation (steps if τ>0) prove global well-posedness. At (ω,0) the variational equation actually includes dρω f′(0) times delayed y. It is triangular, so the roots remain −d and 1−ω, giving stability for ω>1 and instability for ω<1.

At (1,ζ) take every positive root of ρf(ζ)−ψζ=1−ω, without assuming a root count. The x perturbation has coefficients −dω, −dψ and dγ for present x, present y and delayed y with γ=ρf′(ζ). The line preceding cqp drops ζ in the first coefficient and uses ργ in the third. In the stated witness −4 and 1/9 must be −14/3 and 2/9. The characteristic equation cqp itself is correct with a=dω, b=dζψ and c=dζγ. If c<b there is a positive real root by W(0)<0. When c=b the zero root persists and is multiple at a=bτ. If a<bτ another positive real root exists.

For c>b the zero-delay quadratic is stable. A frequency w>0 requires z=w² to solve F(z)=0, with F(0)<0 and F increasing. The phases have cos(wτ)=(z+b)/c and sin(wτ)=aw/c. Thus the first delay is arccos((z+b)/c)/w, and the rest add multiples of 2π/w. In a closed right half plane all roots obey |λ|²≤a|λ|+b+c, so roots cannot enter from infinity on varying τ. Implicit differentiation gives real crossing speed with numerator z(a²+2z+2b) and denominator |2iw+a−τc exp(−iwτ)|², nonzero by that positive numerator. Each pair therefore crosses to the right. There is no second frequency or higher harmonic resonance. The retarded Hopf theorem for smooth stimuli supplies a nearby branch with limiting period 2π/w. A linear calculation alone does not establish an identical period along the branch or its direction.

**Machine coverage**  [Lean](../lean/BioProblems/Proofs/AntigenDelaySwitch.lean) proves the following. The corrected perturbation coefficients, frequency equation, unique positive frequency and crossing numerator. [SymPy](../certificates/immune-system-tumour-interactions-discrete-150502030/verify.py) checks the following. Characteristic determinant, phase, threshold discriminant and zero-root derivative.

**Open**  Nonlinear stability exactly at critical delay, ω=1 and equal slopes, and the sharp regularity scope for the periodic branch under the printed differentiability assumptions.

## BreastDetectionAxis · 유방암 조기 발견 모형의 안정성

[Saad FT et al. (2025), Mathematical modeling of the effect of early detection in breast cancer treatment, Frontiers in oncology](https://doi.org/10.3389/fonc.2025.1626435) · Eqs. (4)–(7), Theorems 2.1–2.4

**Registered target**  Equilibria were derived, and both local and global stability were analyzed.

**Scope before proof**  Positive parameters, nonnegative quadrant and strictly positive data. Equilibria, local origin criterion, global theorem including whether strict hypotheses suffice.

**DISPROVED**  Theorem 2.4 fails even for strictly positive initial data. A closed-quadrant extinction criterion replaces it.

For the dimensionless Eq. (4) use α=1, δ=8, κ=2, β=1/5, γ=μ=1/2, ρ=3/50, σ=η=1/100. Then κ>α and ρ/μ=0.12<0.41=β/γ+σ. At x=y=1/2 both derivatives vanish. The unique solution from these strictly positive data stays there forever. The alleged strictly negative upper bound for (x+y)′ is false because replacing γ+y by γ and α+δx by α makes the negative terms more negative. Dividing Eq. (5) by x also cancels the x on the right side of the coexistence formula.

The axes are invariant and interior positivity follows by the multiplicative equations. Comparison bounds x by max(1,x₀) and y by max(1,y₀) using the sign at and above 1. At x=0 only y=0 is steady. At y=0, x>0 is steady iff H(x)=(1−x)(α+δx)=κ. Inside, insert y=1−(μ+x)(σx+η)/(ρx)>0 into 1−x−βy/(γ+y)=κ/(α+δx) and retain 0<x<1. This enumerates all equilibria.

At zero the eigenvalues are 1−κ/α and −η. When κ=α, H(x)−κ=x(δ−α−δx), giving instability on the axis if δ>α and attraction otherwise. On the closed quadrant global asymptotic stability holds exactly if κ≥α for δ≤α, or κ>(α+δ)²/(4δ) for δ>α. Indeed these are exactly H(x)<κ for every x>0, by completing the square. Then x decreases to zero by scalar comparison and eventually y′≤−ηy/2. Near zero this last bound holds from the start, proving stability. Every failure gives a positive axis root by continuity, including tangency. This exact replacement concerns the closed quadrant. The interior witness independently disposes of the original claim.

**Machine coverage**  [Lean](../lean/BioProblems/Proofs/BreastDetectionAxis.lean) proves the following. The interior equilibrium, false Lyapunov upper bound and strict decay under the replacement criterion. [SymPy](../certificates/mathematical-effect-early-detection-breast-onc20251626435/verify.py) checks the following. Both field components, eigenvalue invariants, axis polynomial and nullclines.

## HostForcingBranches · 종양과 숙주 세포의 경쟁

[Jimenez RP et al. (2025), Dynamic of competitive Lotka-Volterra model for tumor-host systems under constant or periodic perturbation: Implications for the therapy of cancer, PloS one](https://doi.org/10.1371/journal.pone.0329087) · Eqs. (6)–(9), (19)–(26), physical quadrant and Regimes I–IV

**Registered target**  The critical parameters that define the possible dynamical regimes are identified through linear stability analysis.

**Scope before proof**  Positive competition parameters. Linear stability regimes, feasibility and collisions for unforced and constant host input, periodic forcing distinguished. Test the published identification of critical parameters with actual nonnegative equilibria.

**DISPROVED**  The feasibility assertion after Eq. (24) excludes an admissible pair of positive equilibria with different stability types.

The paragraph after Eq. (24) gives necessary conditions for admissible Q3 and Q4. Set c=f=2, d=1, A=1/16. These are achievable with all intrinsic rates and capacities one, both competition coefficients two, βx=0, βy=−1 and D=1/16. Here cf=4, f>d and A₁=−1/4. Nevertheless (5/6,1/12) and (1/2,1/4) are both strictly positive steady states. The first is a sink and the second a saddle. Thus the claimed restriction fails in the physical quadrant, independently of any sign typo in Eq. (9).

For A=0 the two nonzero axial spectra are (−d,1−cd) and (−1,d−f), correcting +1 at P3. For any A≥0 the host-only positive state has h=(d+√(d²+4A))/2 with spectrum (d−2h,1−ch). Every interior equilibrium is exactly u=1−cv, F(v)=0, 0<v<1/c. Its trace is −u−v−A/v<0, discriminant of J is the squared diagonal difference plus 4cfuv, and determinant is −uF′(v). Hence downward crossings are stable nodes and upward ones saddles. At A=0 this gives precisely stable coexistence for cd<1,f<d and saddle coexistence for cd>1,f>d. The other strict regimes have no interior state.

At cf=1 solve the linear equation, retaining the continuum if A=0,d=f. A repeated root for cf≠1 needs 4A(cf−1)=(f−d)² and must still pass the interval test. Axis contact instead requires c²A=1−cd, and coincidence of the two tests gives a boundary double root. Both zero-eigenvalue events are nonhyperbolic. For cf>1 real roots require A≤A₂, reversing the direction written before Eq. (24). The Dulac multiplier 1/(uv) has divergence −1/v−1/u−A/(uv²)<0. For periodic host input with nonzero amplitude there is no constant equilibrium. On the host-only periodic orbit h(t) the invasion multiplier is exp∫(1−ch)dt over one period. This orbit exists by trapping the scalar equation between d and a large upper constant, and is unique since the difference of two positive periodic solutions above d contracts at rate at least d. A positive periodic minimum is at least d. No constant-input threshold substitutes for that multiplier. The constant-input counterexample already falsifies the published general classification.

**Machine coverage**  [Lean](../lean/BioProblems/Proofs/HostForcingBranches.lean) proves the following. A pair of feasible counterexamples, axis derivative, fold discriminant, slope and axis-contact identities. [SymPy](../certificates/dynamic-competitive-lotka-volterra-tumor-nalpone0329087/verify.py) checks the following. Both eigenvalue signs, trace, determinant, Dulac identity and critical parameters.

## CdFourCone · CD4 양성 T세포와 종양의 상호작용

[Makhlouf AM et al. (2020), Mathematical Modelling for the Role of CD4 + T Cells in Tumor-Immune Interactions, Computational and mathematical methods in medicine](https://doi.org/10.1155/2020/7187602) · Eqs. (1)–(7), (20)–(30), Tables 1–2, §3.4

**Registered target**  Stability analysis is performed for the studied patients.

**Scope before proof**  Two patient parameter sets and all reported equilibrium stability claims without therapy, continuous extension at zero. Test universal instability including the singular zero state.

**DISPROVED**  The universal instability conclusion in §3.4.3 is false for both parameter sets. Each tumour-free state is locally asymptotically stable in the biological cone.

Use the untreated equations, positive T first. On the orthant extend T D by zero at T=0. This is the unique continuous extension. The term is Lipschitz since it is homogeneous of degree one with bounded angular derivative for both ℓ>1. The occurrence of D²T² in Eq. (3) is its square. All other fields are locally Lipschitz and nonnegative on each inward face. The slopes of the first component on the T-axis and L-axis sum to a−cN* at I=0, whereas the diagonal slope is a−cN*−d/(s+1). Thus Eq. (21) misses a first-order term. The positive proposed eigenvalue is not a valid instability test.

Both data sets give C*=6.25×10¹⁰ and N*=eC*/f. Work in a relative neighbourhood with 0≤T,L≤1, N<400000, 6.2×10¹⁰<C<6.3×10¹⁰ and Y,I small. Put R=L/T. For R≤2/5 the displayed ratio equation gives R′≥4−9.6R≥4/25, since r₂C>4, T′/T≤0.431 and m+qT+uNL+0.431<9.6 in either column. Thus R reaches 2/5 within 5/2 time units and cannot drop through it. For R≥2/5 one has R^ℓ≥(2/5)³ for the first patient and ≥(2/5)² for the second. The corresponding d,s give D>0.44 in both cases. Therefore T′≤−0.009T after entry. Before entry T≤T₀exp(0.431·2.5).

To justify remaining in the neighbourhood, stop at first exit. Up to that time the above bounds give T≤T₀exp(0.431·2.5) whether or not entry has occurred. C−C* decays exponentially. For N−N* the stable linear filter with coefficient −f is forced by e(C−C*)+[gT²/(h+T²)−pT]N, bounded by a fixed multiple of |C₀−C*|+sup T. Also L′≤−(m−j−pᵢ)L+(r₁N+r₂C)T with m−j−pᵢ>0. Finally (Y+I)′≤−(0.1−5.4/1000)Y−(10−0.835/1000)I. All deviations are therefore bounded by a fixed multiple of the initial norm, excluding first exit for sufficiently small data and proving stability. The forcing terms tend to zero, giving attraction by the same filters. When T=0 initially, the invariant boundary and decay estimates apply directly. One stable row for each patient refutes the universal statement. No classification of the nonzero rows is inferred from this argument.

**Machine coverage**  [Lean](../lean/BioProblems/Proofs/CdFourCone.lean) proves the following. Nonexistence of the proposed linear jet, cone entrance, two lysis margins and contraction after entrance. [SymPy](../certificates/mathematical-role-cd4-cells-tumor-15520207187602/verify.py) checks the following. Ratio identity, Table 1 bounds for both patients, lymphocyte and cytokine decay.

## TwoSiteFractionation · 분할 방사선과 전신 면역 반응

[Jan Poleszczuk & Heiko Enderling (2018), The Optimal Radiation Dose to Induce Robust Systemic Anti-Tumor Immunity, International journal of molecular sciences](https://doi.org/10.3390/ijms19113377) · Eqs. (1)–(10), Table 1, §2.3 and Fig. 4A–D

**Registered target**  It remains unclear, however, what are the best radiation fractionation protocols to maximize the therapeutic benefits of this synergy.

**Scope before proof**  Two sites, day 32 summed volume, daily equal fractions from day 12 and concurrent immunotherapy. Fixed total dose and BED with θ=20, including the 40 and 60 comparisons and uncertainty about best protocols beyond tested ones.

**PARTIAL**  The immunogenic jump has a unique optimum under the fitted interpolation. The physical and BED constraints select distinct schedules. The coupled day-32 objective still requires validation.

These are properties of the mouse model only. Write z=log D and W=−log SF. At the constant delivery rate in Methods, λT=t=kD for k>0 in consistent units, so W=αD+(2β/k²)(t+exp(−t)−1). By Eq. (6) the instantaneous increment in immunogenic volume is C J(D), with J=(1−exp(−W))AI. Total site volume is unchanged at a jump. Between jumps V′=rC−d(Dying+I), so the jump optimum alone cannot determine the later volume.

For the fitted coefficients log AI=min(0,B−(z−z₀)²/ρ), z₀=μ−ρ/2=2.332, B=log γ−μ+ρ/4>0. Up through the right cap edge z₀+√(ρB), J strictly increases. On its right the second z derivative of log(1−exp(−W)) is W″/(exp W−1)−exp(W)(W′/(exp W−1))²≤4. Indeed W″≤4W since for H=t+exp(−t)−1, 4H−(t∂t)²H has zero initial value and derivative and second ordinary derivative t(5−t)exp(−t) up to 5. Beyond 5 its first derivative 3+(t²−3t−3)exp(−t) is positive. Since 2/ρ>4 there is a unique maximum, at the edge if the right logarithmic derivative is nonpositive, otherwise at the unique subsequent root W′/(exp W−1)=2(z−z₀)/ρ. Both endpoint limits of J are zero.

The schedule constraint for n equal fractions is D=S/n for fixed physical total and D=√(100+20S/n)−10 for fixed BED. At S=60 the pair of ranges n∈{4,5}, D∈[10,13] therefore allows only n=5 in the former and n=4 in the latter. At BED 40 and n=2 one gets √500−10 as in the rounded example. This clarifies the rounded Fig. 4 discussion without asserting every pair in a range was intended. A full ranking needs the initialization of both sites and immune counts, units for repair and the calibrated event calendar propagated through Eqs. (3)–(10), then separated enclosures for the day-32 sums or a tie proof.

**Machine coverage**  [Lean](../lean/BioProblems/Proofs/TwoSiteFractionation.lean) proves the following. Volume conservation, BED uniqueness, dose-window separation, recruitment cancellation and curvature inequality. [SymPy](../certificates/optimal-radiation-dose-induce-90ijms19113377/verify.py) checks the following. Repair derivatives, log-normal cap, inverse BED and jump identities.

**Open**  Certify the coupled terminal-volume rankings for the tested total and BED schedules and address the broader optimum within a specified admissible class.
