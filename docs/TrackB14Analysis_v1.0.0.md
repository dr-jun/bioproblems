# Track B · Mathematical audits 14

Each section retains the registered question. A refutation addresses an explicit assertion under its published hypotheses. A verification applies to the stated mathematical target. Numerical simulations and clinical generalizations receive no such endorsement. The analytic arguments below require human review. Formal verification covers only the linked theorems and certificates. The snapshots and original questions are bound by the hashes in each record. No priority claim is made.

## TumorHarmonicBranch · 비괴사 종양의 원형 대칭이 깨지는 조건

[Joachim Escher & Anca-Voichita Matioc (2010), Bifurcation analysis for a free boundary problem modeling tumor growth, arXiv:1003.1216](https://arxiv.org/abs/1003.1216) · eq:problem, eq:conditions, eq:symbol, uniculu, L:pre, eq:feri and BifTh

**Registered target**  We re-express the mathematical model as an operator equation and by using a bifurcation argument we prove that there exist stationary solutions of the problem which are not radially symmetric.

**Scope before proof**  Smooth increasing uptake, 0<A<f(1), nonresonant constant mode. Nonradial stationary solutions, each specified symmetry, threshold, amplitude and exclusion of other high bifurcations in that symmetry class.

**VERIFIED**  Noncircular stationary solutions exist at the specified high symmetry modes. The O(n⁻²) bound on the auxiliary radial value is false, but a corrected logarithmic derivative estimate supplies the spectral separation.

Write R for the steady disk radius. For clarity, on a unit disk solve Δv=R²f(v) with boundary value 1. Sub- and supersolutions 0,1, strict monotonicity and elliptic comparison give a unique positive radial solution. Its mean uptake 2∫₀¹ r f(v)dr is strictly decreasing in R by comparison, varies continuously from f(1) to zero, and equals A exactly at R_A. For the last limit use min f(s)/s>0 on [0,1] with the continuous endpoint value. Comparison with the corresponding linear modified Bessel solution bounds v by a function tending to zero in the interior. The divergence theorem gives ψ′(R)=AR/2 and the disk pressure is constant. This constructs the radial branch for 0<A<f(1).

**Repair to L:pre.** Put Q=R²f′(v)>0. The initial value equation uniculu gives
u_n′(r)=r ∫₀¹ t^(2n+1) Q(rt) u_n(rt) dt.
The Volterra series is positive and increasing in r. Thus 0≤u_n′/u_n≤r sup Q/(2n+2) and 1≤u_n(1)≤exp(sup Q/(4n+4)). When R=1 and f(s)=s the first nonconstant iterate alone gives u_n(1)≥1+1/(4n+4). No fixed M can satisfy the second estimate eq:est for every n>M. The needed asymptotics still hold. In fact q_n=Q(1)/(2n+2)+O(n⁻²) by the integral formula at r=1, since Q(t)u_n(t)/u_n(1) has uniformly bounded derivative. Consequently D_n→f(1)−A>0 and D_(n+1)−D_n=O(n⁻²). The cubic numerator increment 3n(n+1) then dominates the O(n) denominator correction in cross multiplication. This proves strict eventual increase of G_n. The stated G_bullet covers all earlier nonzero-denominator modes ≥2. A zero denominator there cannot yield a kernel.

**Shape calculation.** Work in the paper's little Hölder spaces h^(4+α)→h^(1+α) of even 2π/l-periodic graphs. Smooth pullback to the disk holds near zero by the cut-off radial diffeomorphism. The linearized Dirichlet operators Δ−f′(ψ) and Δ are invertible with zero trace by the maximum principle and Schauder theory, giving a smooth residual map by implicit differentiation. For a unit normal displacement cos(nθ), the nutrient variation has boundary value −AR/2 times that mode and radial profile (r/R)^n u_n(r/R)/u_n(1). The pressure variation is harmonic with boundary coefficient (n²−1)/R²−AGR/2. Differentiate the normal equation using ψ″(R)=f(1)−A/2. The tangential derivative of a radial base field vanishes. The resulting symbol per unit displacement is −(n³−n)/R³+G D_n. A relative displacement Rρ scales the residual derivative by the common R and leaves the roots unchanged.

The linear map is Fredholm of index zero. The leading operator is a nonzero multiple of |D|³, which is invertible on mean-zero modes between the indicated spaces by the periodic Hilbert transform and integration. The constant mode has equal finite defect and the lower-order terms are compact by the Hölder embeddings (the nutrient Dirichlet-to-Neumann term loses only one derivative). For G above the cutoff, eq:feri removes the constant mode, symmetry removes translations and strict separation leaves only cos(klθ) at G_kl. Its coefficient functional annihilates the range, which has codimension one. The mixed derivative on this kernel has coefficient D_kl≠0 up to the same scale. The simple eigenvalue bifurcation theorem now gives a smooth local branch G=G_kl+O(ε), ρ=ε cos(klθ)+O(ε²) after amplitude normalization. A disk invariant under this rotation would have to be centered at the origin, so the new shapes are genuinely noncircular. At the other high values invertibility excludes bifurcation in this symmetry class. No exclusion in unrelated symmetry classes is implied.

**Machine coverage**  [Lean](../lean/BioProblems/Proofs/TumorHarmonicBranch.lean) proves the following. Obstruction to the printed estimate, cubic spacing and transversality algebra. [SymPy](../certificates/bifurcation-free-boundary-problem-tumor-10031216/verify.py) checks the following. First Volterra iterate, pressure derivative, root and multiplier identities.

## VascularPitchfork · 혈관화 종양 경계의 갈림 분기

[Xinyue Evelyn Zhao & Junping Shi (2025), On determination of the bifurcation type for a free boundary problem modeling tumor growth, arXiv:2502.15065](https://arxiv.org/abs/2502.15065) · System (A), shi, main1, Mn, Mn-sign and final theorem of Section 4

**Registered target**  These models present unique challenges, notably the nonlinear coupling between the solution and the boundary, which complicates the identification of bifurcation types.

**Scope before proof**  Determine the type for every even mode n≥2 on the radial branch under the definition in Section 2. Audit the radius range and constant multiplier. Distinguish the nonzero second derivative question.

**VERIFIED**  The parameter of every even-mode branch is locally even in the normalized amplitude. This gives the paper’s pitchfork criterion, without asserting a direction. The disk requires a threshold below one and the constant multiplier needs a plus sign.

Here r_j=I_(j+1)(R)/I_j(R). By integration, 2r₀/R is the mean of the nutrient I₀(r)/I₀(R) on the disk. It decreases strictly from one to zero by comparison on the unit disk as in the preceding argument with f(s)=s. Thus the phrase “any positive” in main1 must retain the 0<σ̃<1 restriction discussed before the stationary equations. With the outward pressure derivative convention the constant multiplier is μ(2r₀/R−1+r₀²), obtained by differentiating μ(σ̃R/2−r₀) at fixed σ̃. The printed minus before r₀² below Mn-sign would give a negative quantity. The corrected expression is positive since the derivative of the normalized mean is strictly negative (differentiate the Dirichlet equation and apply the strong maximum principle).

For completeness, r_j solves r′=1−(2j+1)r/R−r². Treat the order j≥0 as real. The series at zero starts R/(2j+2), and the first-order comparison equation gives ∂_j r<0. Also ∂_j r≥−1/R for j>0, since j+Rr is the boundary logarithmic derivative of the normalized radial mode, the minimum of ∫₀¹ [s v′²+(j²/s+R²s)v²]ds with v(1)=1 and finite energy. This minimum increases with j. Differentiating the Riccati equation twice in j gives a linear equation for ∂²_j r with forcing −2(∂_j r)(∂_j r+2/R)>0 and positive small-R initial sign. The derivatives exist by the Bessel series. Hence r_j decreases convexly in j. The recurrence gives M_n=r₀(r₁−r_n)>0 for n≥2, so M_n/(n−1) is nonincreasing. Thus μ_n=n(n²−1)/(R³M_n) strictly increases.

Indeed the nutrient shape coefficient is −r₀ I_n(r)/I_n(R) for unit displacement. Since p+μσ−μσ̃r²/4 is harmonic with boundary curvature plus μ minus μσ̃r²/4, differentiating its normal derivative gives the pressure symbol n(n²−1)/R³−μM_n. Translation is n=1. Restrict to even functions of angle with period 2π/n for even n≥2. The third-order principal operator and lower-order compact terms give index zero as above. The constant is nonzero, the kernel is the single cosine and its parameter derivative −M_n is transverse. The smooth branch is locally unique apart from the disk when parametrized by its nth cosine coefficient ε. This subspace is contained in the paper's even-mode space and gives the same branch by simple-kernel uniqueness there.

Rotation by π/n preserves this subspace, changes ε to −ε and commutes with every equation and boundary condition. Uniqueness forces μ(−ε)=μ(ε), proving the zero derivative and hence the type by the stated Section 2 definition. It does not determine the sign or nonvanishing of μ″. The two signs of amplitude describe rotated shapes.

**Machine coverage**  [Lean](../lean/BioProblems/Proofs/VascularPitchfork.lean) proves the following. Derivative at zero of an even function, strict radius test and the wrong constant sign. [SymPy](../certificates/determination-bifurcation-type-free-boundary-250215065/verify.py) checks the following. Corrected radial derivative, translation cancellation and rotation symmetry identities.

## VascularDelayCone · 두 가지 시간 지연이 있는 종양의 진동

[Haihua Zhou et al. (2021), Hopf bifurcation of a free boundary problem modeling tumor growth with angiogenesis and two time delays, arXiv:2109.05246](https://arxiv.org/abs/2109.05246) · xb-415–xb-418, xb-433, thm-2.1, mainth-t434 and thm-3.1

**Registered target**  We study the stability of stationary solutions and find that Hopf bifurcation occurs under some conditions, which extends the results of Xu.

**Scope before proof**  The two-delay radius problem for positive histories. Test both equilibrium regimes, stability and the Hopf assertions, including whether the zero branch can produce physical periodic solutions.

**DISPROVED**  The zero-state Hopf conclusion in part (ii) fails for nonnegative radii. The delayed loss can even destroy positivity.

Use the volume ω=(√Γ R)³, a=3μσ∞ and Λ=σ̃/(3σ∞). With x=ω^(1/3), g=coth x−1/x, p=g/x and l=αp/(α+√Γ g), the partial fraction expansion p=2Σ_{j≥1}1/(x²+π²j²) decreases from 1/3 to zero. Also g increases since sinh x>x. Hence l strictly decreases from 1/3 to zero. Besides zero there is exactly one positive steady volume if Λ<1/3 and none otherwise. In the former case the linear characteristic at zero, λ−(a/3)exp(−λτ₁)+aΛexp(−λτ₂), has a positive real zero by the signs at zero and infinity.

In the latter regime integrate xb-433 over any period. The two translations leave both integrals unchanged. Every nonzero nonnegative continuous orbit would have ∫l(ω^(1/3))ω < ∫ω/3 ≤ Λ∫ω, contradicting zero integrated derivative. This includes the threshold and rules out the physical periodic branch for every pair of delays in thm-3.1(ii).

In particular set Γ=α=μ=σ∞=1, σ̃=2, τ₁=1/2 < π/(2√3), τ₂=1. Use smooth positive volume history equal to 1 on [−1,−3/4], decreasing to 1/10 by −1/2, then constant. On [0,1/4] the right side is at most 3(1/30−2/3)=−19/10. Volume reaches zero by time 1/19 with strictly negative slope. Thus positivity cannot be presumed for arbitrary positive histories either. A Hopf statement for a signed extension or the separate positive steady branch does not evade the obstruction for physical radii at zero.

**Machine coverage**  [Lean](../lean/BioProblems/Proofs/VascularDelayCone.lean) proves the following. First-step bound, period-integral obstruction and stationary balance. [SymPy](../certificates/hopf-bifurcation-free-boundary-problem-210905246/verify.py) checks the following. Delay inequality, rate, period bound and characteristic modulus.

## NonlocalDoseInfimum · 비국소 고형암 모형의 최소 투약 비용

[Bouhamidi Abderrahman et al. (2025), Optimal Control of Medical Drug in a Nonlocal Model of Solid Tumor Growth, arXiv:2503.09208](https://arxiv.org/abs/2503.09208) · system0, Jcost, OC_problem, assumptions A1–A9 and thm:optimal_control

**Registered target**  The optimal control problem is then formulated to minimize tumor size while accounting for drug toxicity constraints.

**Scope before proof**  Box-constrained time inputs and positive weights, spatial domain R^N. Test attainment of the full objective with exactly the assumptions cited by the optimal-control theorem.

**DISPROVED**  Under A1–A9 as printed the full cost need not attain its infimum. A10 is not invoked in the existence theorem.

Use one spatial dimension, T=1, unit weights, D=1, V=K=F=0, p₀=d₀=exp(−x²), admissible interval [0,1]. Set Γ(I,d)=1_{I>0}d and C(d,p)=d₊ p/(1+d₊). Both are uniformly Lipschitz in their second argument. No regularity in the control is imposed by A3. The exact heat solution G above gives d(t,x)=G(t,x)exp(∫₀ᵗ1_{I(s)>0}ds) and p(t,x)=p₀(x)exp(−∫₀ᵗ d(s,x)/(1+d(s,x))ds). These solve the triangular problem uniquely by an integrating factor and scalar integration, with Gaussian decay for the required spatial derivatives. A4 and A7, evaluated at d(t,x),p(t,x) as printed, hold uniformly in all inputs with g=e exp(−x²/5) and h=p₀. Smooth initial data, zero kernel and zero velocity meet the other requirements.

If the squared norm of the control is positive, halving it preserves the state and quarters the energy. A zero control gives strictly larger tumour cost than every constant 1/n because d is strictly smaller for all t>0. The always-active state minimizes the tumour terms pointwise over all controls. Its tumour cost is therefore the exact infimum by the sequence 1/n, but cannot be attained. This refutes existence for the stated cost even including the terminal term.

The pointwise envelope above uses the state arguments explicitly displayed in A4. A stronger bound for every independent constant d and every x would force spatially homogeneous Γ to vanish for each fixed pair of scalar arguments by square integrability on the line. That interpretation gives a degenerate different problem. For a concrete repair in this example take Γ=Id on the box. A minimizing sequence has a weak-star convergent subsequence in the box, with primitives converging uniformly by equicontinuity and interval testing. Both tumour terms converge by the formulas with I replacing the indicator and Gaussian domination. Weak lower semicontinuity of the energy now gives an optimum.

**Machine coverage**  [Lean](../lean/BioProblems/Proofs/NonlocalDoseInfimum.lean) proves the following. Box scaling, strict energy gain, infimum separation and convex quadratic comparison. [SymPy](../certificates/optimal-control-medical-drug-nonlocal-250309208/verify.py) checks the following. Heat profile, active solution, cost scaling and limiting energy.

## MultiphaseNullcline · 종양·정상·면역세포 평형의 존재 조건

[Veli Shakhmurov (2018), On the dynamics of a cancer tumor growth model with multiphase structure, arXiv:1801.05389](https://arxiv.org/abs/1801.05389) · Eqs. (1.3)–(1.6), Theorem 3.1, Condition and Lemma 4.1, Eq. (4.2)

**Registered target**  Mathematical analysis of the model equations with multipoint initial condition, regarding to dissipativity, boundedness of solutions, invariance of non-negativity, nature of equilibria, local and global stability will be investigated.

**Scope before proof**  Original multipoint problem including zero multipliers. Test the conjunction of positivity, boundedness, dissipativity, equilibrium list and local and global stability with each result’s own hypotheses.

**DISPROVED**  An equilibrium in Lemma 4.1 violates the immune equation under Condition 4.1. The missing quadratic condition gives a corrected full branch test.

All multipoint coefficients may be zero, so constant states must in particular solve the ordinary equations. Take r₂=1, a₂₁=2, a₁₂=a₁₃=k₃=a₃₁=d₃=1 and r₃=5. Then 5>1+1 and (5−1−1)²>4. The listed (r₂/a₂₁,0,(a₂₁−r₂)/(a₁₃a₂₁)) gives (1/2,0,1/2). Tumour and host drifts vanish but z′=(1/2)(5/3−1/2−1)=1/12. Taking these values as ordinary initial data is admissible.

For positive rates the exact list is obtained by intersecting the following alternatives and retaining nonnegative coordinates. Either x=0 or x+a₁₂y+a₁₃z=1. Either y=0 or y=1−a₂₁x/r₂. Either z=0 or the quadratic above vanishes, since x+k₃ is positive. These factorizations prove necessity and sufficiency including repeated roots. For the example x=(3−√5)/2, y=0, z=1−x works. Stability of the original nonstationary point is impossible.

The separate small-r₃ condition of Section 3 is different. For r₃<k₃a₃₁ the immune per-capita growth is bounded by −d₃. Positivity follows by integrating each per-capita equation and the first two variables are bounded above by their logistic comparisons. Differentiating the first component for a divergence test also contributes −a₁₃z. These facts do not justify the disputed equilibrium in Section 4.

**Machine coverage**  [Lean](../lean/BioProblems/Proofs/MultiphaseNullcline.lean) proves the following. Nonzero residual, restored quadratic equivalence for the example and immune decay inequality. [SymPy](../certificates/dynamics-cancer-tumor-growth-multiphase-180105389/verify.py) checks the following. All three drift components, discriminant and corrected root.

## ChemoStableDimension · 약물 농도를 포함한 종양 평형의 안정성

[Veli Shakhmurov et al. (2018), The local and global dynamics of a cancer tumor growth and chemotherapy treatment model, arXiv:1803.05330](https://arxiv.org/abs/1803.05330) · Eqs. (1.3), (1.8)–(1.11), Remark 3.1, Theorems 4.1–4.2

**Registered target**  Mathematical analysis of the model equations with multipoint initial condition, regarding nature of equilibria, local and global stability have been investigated.

**Scope before proof**  Multipoint model and ordinary initial-value subcase. Equilibrium feasibility, local and global stability, stable and unstable dimensions for the stated drug thresholds.

**DISPROVED**  Theorem 4.2 predicts an unstable direction at a strict sink. The drug initial term also needs a decaying exponential.

Set the multipoint weights to zero, all base rates to one, gᵢ(u)=2(1−exp(−u)), υ=u₀=log 4 and d₂=1. Thus u is constant and every gᵢ=3/2. Both strict inequalities in the high-kill case hold. At the reduced origin the diagonal derivatives are −1/2, −1/2, −5/2 with zero cross derivatives. Restoring the drug adds −1. Hyperbolicity gives stable and unstable dimensions 3 and 0 in the reduced model, 4 and 0 in the full model at (0,0,0,log 4). In particular the claimed one-dimensional unstable direction cannot exist. The remaining axial candidates from Remark 3.1 would have negative cell counts.

Indeed the first two per-capita growth rates are at most −1/2 for nonnegative states and x/(x+1)−x≤0 bounds the third by −5/2. Integration proves global convergence on the constant-drug slice. For any nonnegative initial concentration, u approaches log 4 exponentially, so after finite time the kills exceed 5/4 and the same comparison with weaker negative rates applies. Finite-time boundedness follows first from logistic bounds and the immune inequality.

For general input the corrected initial term in (1.9) is exp(−d₂(t−t₀))u₀ plus the convolution with exp(−d₂(t−s)), by the integrating factor. At t₀=0, d₂=u₀=1 and zero input the printed constant initial term would have derivative zero instead of −1 at zero.

**Machine coverage**  [Lean](../lean/BioProblems/Proofs/ChemoStableDimension.lean) proves the following. Spectral exclusion, component decay and failure and repair of the unit elimination law. [SymPy](../certificates/local-global-dynamics-cancer-tumor-180305330/verify.py) checks the following. Full Jacobian characteristic polynomial, drug term, axial feasibility and initial law.
