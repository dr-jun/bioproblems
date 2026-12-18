# Track B · Mathematical audits 16

Each section retains the registered question. A refutation addresses an explicit assertion under its published hypotheses. A verification applies to the stated mathematical target. Numerical simulations and clinical generalizations receive no such endorsement. The analytic arguments below require human review. Formal verification covers only the linked theorems and certificates. The snapshots and original questions are bound by the hashes in each record. No priority claim is made.

## HematopoiesisHopfWindow · 만성 골수성 백혈병 모형에서 조혈세포의 주기 진동

[Mostafa Adimy et al. (2009), A mathematical study of the hematopoiesis process with applications to chronic myelogenous leukemia, arXiv:0904.2493](https://arxiv.org/abs/0904.2493) · problem, parameters, uniformlaw, systempureimaginaryroot, conditionhopfbifurcation and theoremhopfbifurcation

**Registered target**  It is also shown that the nontrivial equilibrium, the most biologically meaningful one, can become unstable via a Hopf bifurcation.

**Scope before proof**  Determine whether the positive equilibrium can lose stability by Hopf bifurcation. Test the uniform [0,7] case with the stated δ,γ,β₀ as n varies. Distinguish existence from generic and exceptional kernels and audit the reported frequency.

**VERIFIED**  The positive equilibrium can indeed undergo Hopf bifurcation. The first crossing for the seven-day uniform kernel is unique, simple and transversal. Exact enclosures recover the reported exponent and limiting period.

Take K=e^(−γs)f(s), C−iS its Fourier transform, and c₀ its mass. Equilibrium requires B=β(x*)=δ/(2c₀−1) in (0,β₀). For the Hill law x*=θ(β₀/B−1)^(1/n); differentiation of xβ(x) gives the displayed b. The resting-cell equation is autonomous and the other equation has only an additional stable exponent −γ. Differentiating the integral of cells still in cycle, or solving the linear y equation with periodic forcing, lifts periodic solutions to the pair. The survival-weighted integral gives a positive y near equilibrium.

For the published uniform kernel c₀ is between .538 and .54, so B is interior. For 0≤b≤.39 any right-half-plane root satisfies |Im λ|≤2bc₀, |λ|≤δ+b+2bc₀. Zero is never a root since D(0)=δ+b(2c₀−1). Thus every imaginary candidate with positive frequency satisfies 7ω<3<π. On this interval C and S/ω are strictly decreasing by differentiating under the integral and sin x−x cos x>0 on (0,π). The two imaginary equations are equivalent to F=0 and b=ω/(2S). In particular this b is increasing in ω.

The certificate integrates the Taylor polynomial through order 25 for exp(−(7/5+7iω)t) on [0,1]. The segment integral remainder has modulus at most 2²⁶/27! because the exponent has nonpositive real part and modulus below two. Rational interval comparisons give F(.193289)>0>F(.193290). Therefore .38813<b_c<.38815, 2.528<n_c<2.529 and 32.5<2π/ω_c<32.6. These bounds are independent of a time discretization.

At b=0 there is only a stable root. The uniform root bound and the argument principle exclude earlier loss for increasing b. From n>0 up to b=0 the positive derivative β* of the feedback is <B, so |λ+δ+β*|≥δ+β*>2β*c₀ excludes unstable roots. At the crossing D_λ=1−2b S′−2ib C′ has positive real part since S′<S/ω and positive imaginary part since C′<0. The numerator 1−2C+2iS in dλ/db has both parts positive. The real speed is positive and db/dn>0. Thus the smooth retarded equation at the interior state has a simple, isolated crossing with no higher resonance. The Hopf theorem for retarded equations gives nearby nonconstant periodic solutions. This proves the registered possibility and the first crossing in the example, without asserting a nonconstant solution exactly at the rounded critical parameter.

For the paper's more general strictly decreasing weighted kernels, the sine transform is positive by pairing consecutive half-waves. The analytic equation F=0 has a positive root by its endpoint signs and only finitely many, since F tends to −1/2. At the smallest b retain **all** tied frequencies. Outside the critical values Λ in Remark 2, F′≠0 and the two real equations have nonsingular derivative in (ω,b), because eliminating b uses 2S≠0. This implies a simple characteristic root with nonzero real speed, necessarily positive by stability before the first crossing. In case of a tie the highest frequency has no higher integral multiple and gives the nonresonant periodic bifurcation by restricting the periodic problem to periods near its own. This argument requires a smooth feedback family varying b transversally, as provided by the Hill law. The exceptional set and a classification of criticality are not required for the existence question.

**Machine coverage**  [Lean](../lean/BioProblems/Proofs/HematopoiesisHopfWindow.lean) proves the following. Zero-set elimination, strict comparison, frequency cutoff and crossing sign. [SymPy](../certificates/mathematical-hematopoiesis-process-application-09042493/verify.py) checks the following. Rational complex Taylor enclosures, frequency signs, slope, Hill parameter, period and crossing numerator.

## QuadrupoleInstability · 구형 첫 비구형 종양 분기의 불안정성

[Junying Chen & Ruixiang Xing (2026), Linear stability of the first bifurcation in a tumor growth free boundary problem via local bifurcation structure, arXiv:2601.15647](https://arxiv.org/abs/2601.15647) · (1.1)–(1.5), result1, result2, principle, 8 eigenvalues and d eigenvalue

**Registered target**  Real World Appl. 2017(35), 483-502] have shown that for each $μ_n$ ($n$ even) in a strictly increasing sequence $\{ μ_n \}(n\geq 2)$, there exists a stationary bifurcation solution $(σ_n(\varepsilon),p_n(\varepsilon),r_n(\varepsilon))$ with $μ= μ_n(\varepsilon)$ bifurcating from $μ_n$.

**Scope before proof**  Quasistatic nutrient, constant positive transfer, axial degree-two branch and general nonradial perturbations. Determine linear stability on both punctured sides and distinguish the zero amplitude limit.

**VERIFIED**  Both signs of small nonzero amplitude give an unstable nonradial direction. The zero-amplitude sphere has a neutral cluster.

Use the elliptic domain reduction and the sign theorem result1 from the source as analytic inputs, in particular μ₂′(0)<0. By DR H and B_n>0 the spherical derivative is diagonal and its isolated zero group consists of degrees one and two. In degree two the mixed derivative equals −B₂ I, B₂>0. Project the stationary equation differentiated twice onto the normalized axial direction. If a is the projected second shape derivative on two such inputs, then a=2B₂μ₂′(0)<0.

Here is a direct calculation of the splitting without choosing a basis for all eight eigenvectors. Inversion separates the odd translations from the even quadrupoles at first order. Identify real degree-two harmonics with symmetric traceless matrices via xᵀQx, scaling so the axial harmonic corresponds to Q=diag(−1,−1,2). The spherical problem is rotation and reflection equivariant. Its projected quadratic map must be proportional to the traceless part of Q². Indeed diagonal inputs give diagonal outputs by axis sign changes. Permutation symmetry and zero trace then leave only the combination of each squared eigenvalue minus their mean. Orthogonal diagonalization covers every input. As the traceless part of this Q² equals Q, polarization gives the first term of the displayed formula. Variation of μ contributes −B₂μ₂′ I=−aI/2.

Axial, rotational and biaxial slopes are a/2, zero and −3a/2. In particular their two nonzero slopes have opposite signs. The isolated finite-dimensional spectral projection of the analytic family has derivative on the kernel given by the compressed derivative, since the unperturbed operator vanishes there and is diagonal. Thus the eigenvalues have these slopes up to o(|ε|), also for the repeated biaxial slope by convergence of the scaled block. For either sign of nonzero small ε, the evolution generator −H has a positive real part on one of the nonradial modes, proving result2 in its punctured neighborhood. At zero this mechanism supplies only zero eigenvalues. The sign and existence of the radial branch itself rely on the cited Bessel computations, outside Lean.

**Machine coverage**  [Lean](../lean/BioProblems/Proofs/QuadrupoleInstability.lean) proves the following. Opposite signs and selection of a growing direction, axial and biaxial slopes. [SymPy](../certificates/linear-stability-first-bifurcation-tumor-260115647/verify.py) checks the following. Projected traceless matrix actions and spherical moments.

## AngiogenesisMitosisGap · 혈관신생 모형의 무제한 성장 조건

[Jiawei Chu et al. (2021), Global dynamics in a chemotaxis model describing tumor angiogenesis with/without mitosis in any dimensions, arXiv:2106.11525](https://arxiv.org/abs/2106.11525) · system, initial, GB, GB-1, LT and the χ=0 corollary

**Registered target**  First, we find three qualitatively simple sufficient conditions for qualitative global boundedness, and then, we establish two types of global stability for bounded solutions in qualitative ways.

**Scope before proof**  All three boundedness alternatives with a,μ,χ nonnegative and positive ξ₁,ξ₂,θ,d. Test the uniform bounds and both stated convergence regimes, including zero loss.

**DISPROVED**  With positive mitosis but zero damping, the first two sufficient conditions both allow exponential mass growth. This also refutes the unconditional zero-chemotaxis corollary.

For n≥2 the witness satisfies all regularity, Neumann and mean-zero conditions in system and initial. Every spatial flux vanishes. The equations reduce to u′=u and v′=u−v, giving the displayed solution. Since χ=0, the right sides of the two threshold tests are both zero regardless of the proposed positive constants. Nevertheless u is unbounded as time tends to infinity. Indeed integrating over the domain already forces exponential mass growth for every nontrivial datum when μ=0<a. The failure concerns uniform boundedness over unbounded time, not finite-time existence.

A necessary repair is to exclude this case. For χ=0 this suffices for the basic sup bounds on u and v. When μ>0 the u maximum cannot cross max(sup u₀,(a/μ)^(1/θ)), since at the maximum the extra drift is ξ₁u(average u−u)≤0. The same maximum bound by initial data holds at a=μ=0. For v, comparison after a transient uses decay of the spatial mass deviation of u, or directly the following argument. At a positive minimum of u the drift has the reverse sign, so from any positive time strong positivity and the scalar logistic comparisons squeeze u to the positive carrying level when a>0. When a=0<μ the maximum decays to zero. For a=μ=0 the positive minimum cannot decrease and the maximum and minimum approach the conserved mean by their differential inequalities. Thus ξ₂(average u−u) is eventually below 1/2 uniformly and the v maximum satisfies v′≤sup u−v/2. Finite earlier times have a bounded linear coefficient. At a=0<μ spatially constant data decay only algebraically, so any exponential statement there requires independent attention to the definition of Λ. The universal GB claim already fails on the explicit branch above. It does not invalidate the separate strict-damping results.

**Machine coverage**  [Lean](../lean/BioProblems/Proofs/AngiogenesisMitosisGap.lean) proves the following. Initial values, both evolution derivatives, failure of every uniform bound and damping comparison. [SymPy](../certificates/global-dynamics-chemotaxis-describing-tumor-210611525/verify.py) checks the following. Homogeneous substitution, mean removal and corrected logistic decay.

## NutrientInterfaceRigidity · 종양 포화면과 영양 고갈면의 공통 확대 극한

[Damião J. Araújo et al. (2026), Tumor growth models with nutrient consumption, arXiv:2610.37144](https://arxiv.org/abs/2610.37144) · NewSystem, optimal growth theorem, blow-up limit, rigidity, joint blowup and equality of regular sets

**Registered target**  We further show that intrinsic regularity of the saturation interface can occur only at joint free boundary points, where half-space blow-ups of either component determine a unique joint blow-up profile.

**Scope before proof**  Bounded nonnegative weak solutions, positive γ and 0<θ<1. Half-space limits of either defect or nutrient at the stipulated joint points, uniqueness at all scales in both time directions, and the converse from a regular defect point.

**VERIFIED**  The joint profile is unique. A Gaussian flux identity removes all integer-degree caloric remainders. A regular density defect forces a joint point and a regular nutrient profile.

Here cβ=[β(β−1)]^(−1/(1−θ)). Use the source's optimal growth and compactness lemmas and its scalar nutrient regularity input (AFSW22, Proposition 4.5 and Theorem 6.4). At a joint point regular for v, every sequence has a locally uniformly convergent subsequence of the pair. The second limit is V with its unique normal. Subtract the displayed particular solution from the first limit. For negative time the remainder H is caloric with growth O(R^α) in every backward cylinder about zero. Interior derivative estimates at any fixed point on cylinders growing to infinity force every derivative of parabolic order greater than α to vanish. Thus H is a caloric polynomial. Shrinking the centered cylinders kills every term of degree below α. Only the integer case with exactly homogeneous H needs attention.

Rotate to ν=e₁. On x₁<0, H≥0 because the particular solution vanishes. Set h(x)=H(x,−1) and L=Δ−x·∇/2. Homogeneity yields Lh=−αh/2. For q=−x₁ on that half-space, Lq=−q/2. Green's identity with Gaussian density G=exp(−|x|²/4) gives
(1−α)∫qhG/2 = ∫_{x₁=0} hG,
since q vanishes and its outward derivative is −1. Polynomial growth removes the outer boundary and continuity gives nonnegative trace. Therefore the left integral vanishes. A nonnegative polynomial on an open half-space with zero weighted integral vanishes identically. Homogeneity removes H at all past times. For future times the source compactness argument gives polynomial growth on two-sided cylinders. Heat uniqueness with zero initial value follows by Gaussian representation on each finite strip, or comparison with exponentially growing higher-degree polynomial barriers. All subsequential limits agree.

Conversely at a regular u point the scaled defect is bounded on compact sets along the defining sequence. If v were positive at the center, testing Δu_r−∂tu_r=r^(2−α)v^γ on a positive compactly supported test would diverge on the right while the left stays bounded. Hence v vanishes there, and the earlier positive points for u ensure a joint boundary point. Extract the nutrient limit by joint growth. The limiting first equation forces V^γ=Aα(α−1)(x·ν)₊^(α−2). Nonnegativity and γ>0 determine V. Its own equation fixes its coefficient to cβ, and hence A to the displayed value. This proves the regular-set equality and all-scale uniqueness using the scalar regularity result, independently of an assumption that a subsequence already gives uniqueness.

**Machine coverage**  [Lean](../lean/BioProblems/Proofs/NutrientInterfaceRigidity.lean) proves the following. Scaling gap, profile coefficient and sign obstruction for the half-space integral. [SymPy](../certificates/tumor-growth-nutrient-consumption-261037144/verify.py) checks the following. Second derivative, Gaussian drift and Green identity.

## ControllerGradientProjection · 종양 치료 제어기의 학습과 최적성 조건

[Zhang W et al. (2026), From forward-backward sweep to backpropagation for optimal control in tumor-immune dynamics, Journal of mathematical biology](https://doi.org/10.1007/s00285-026-02475-2) · Eqs. (11)–(15), (19)–(22) and Theorem 1

**Registered target**  Optimal control problems in mathematical biology are commonly solved by the forward-backward sweep on the Pontryagin's Maximum Principle necessary conditions.

**Scope before proof**  Continuous-time parameterized control with smooth data. Does zero loss gradient imply Hamiltonian criticality at every time as asserted, even before time discretization?

**DISPROVED**  Stationarity in a neural controller’s parameters only tests the Hamiltonian residual against the available parameter directions. The claimed pointwise conclusion of Theorem 1 fails even with exact integration.

Use the smooth scalar dynamics y′=u−y with y(0)=0, no terminal payoff and the displayed loss on [0,1]. Here σ denotes the logistic sigmoid. The terminal condition and λ′=λ force the unique adjoint zero. At zero parameters u=1/2 and the four parameter derivatives are constants 0,0,1/8,1/4 in order w,b,v,d. Each gradient in (21) integrates a constant times 1−2t to zero. But at t=1/4 the Hamiltonian derivative is 1/2. The admissible time control t has zero cost compared with 1/12. Thus the inference (21) to (22) fails for an interior, differentiable example even before discretization.

The corrected necessary statement is orthogonality of the residual Hᵤ to the span of the time functions ∂u/∂pᵢ. If its closure contains Hᵤ, taking limits gives ∫|Hᵤ|²=0 and continuity then gives the pointwise conclusion. Alternatively allow arbitrary smooth compactly supported time variations and use the fundamental lemma. A finite set of parameter derivatives need not satisfy that test. This example addresses the general theorem, without inferring failure of any specific trained trajectory.

**Machine coverage**  [Lean](../lean/BioProblems/Proofs/ControllerGradientProjection.lean) proves the following. All constant-direction integrals via an antiderivative, pointwise failure and a zero-square criterion. [SymPy](../certificates/forward-backward-sweep-backpropagation-optim-00285026024752/verify.py) checks the following. All four exact parameter gradients, residual, cost gap and missing test.

## AdhesionFiniteSensing · 암세포 부착과 공간 무늬의 발생 조건

[Katerina Kaouri et al. (2020), Adhesion-driven patterns in a calcium-dependent model of cancer cell movement, arXiv:2003.00612](https://arxiv.org/abs/2003.00612) · KernelTranslateGauss, Nondim_AtriCellsDiff_nonlocal, lin_stability, lambda1_ss and Figs. 1–2

**Registered target**  Performing a linear stability analysis, we identify parameter regions corresponding to ADI.

**Scope before proof**  Full linear advection-driven instability test for both homogeneous cell states, calcium subsystem and attraction/repulsion strengths, including zero attraction, finite sensing radius and neutral boundary. Test the Gaussian substitution used to plot regions.

**VERIFIED**  An exact union of half-planes determines the complete linear instability region. The finite sensing transform differs strictly from the whole-line Gaussian formula even with the tabulated kernel.

First solve h=1/(1+c²) and μK₁h(b+c)/(1+c)=Γc/(K+c) for each nonnegative calcium equilibrium. Put r=r₁(1+r₂c²/(r₃+c²))>0 and H=S(c)/R in the dimensional-kernel convention, equivalently the coefficient multiplying the unweighted difference integral after putting F₀ back in the scaled equation. Keep qₐ and qᵣ inside that integral so that zero attraction is meaningful. The background is u=0 or u=1. The calcium block has trace τ₀−D_c k² and determinant Δ₀+D_c k² since the h diagonal is −1. Thus τ₀<0 and Δ₀>0 test its strict stability for all k. If either fails, a strict advection-induced loss from a stable homogeneous state cannot be attributed to cell motion alone.

The background difference of two translates vanishes, so perturbing S contributes zero to first order. Translation by ±r multiplies by exp(±ikr), and spatial differentiation multiplies by ik. At u=0 the rate r−Dᵤk² is already positive at zero. At u=1 the exact cell rate is the displayed λ. For a stable calcium block the desired open region is the union, over allowed k>0, of
2kH(qₐIₐ(k)−qᵣIᵣ(k)) > Dᵤk²+r.
Intersect this with the specified parameter ranges. Use k=2πj/L for a periodic interval of length L, or all real positive frequencies for the continuum analysis. Both signs of each sine transform are allowed. The boundary test is maximum λ equal to zero, excluding any simultaneous positive mode. Since |Iⱼ|≤1 for the normalized Gaussian, k≥2|H|(qₐ+qᵣ)/Dᵤ gives strict decay. Continuity and λ(0)<0 therefore suffice for the maximum test. This is a complete parameter criterion including neutral cases, without reading contour pixels.

For the stated witness center the integration at the attraction mean. The part on [−1,1] cancels and the remainder integrates −sin(πx) against the strictly decreasing Gaussian on [1,4]. The interval [1,2] dominates the negative translate [2,3], and [3,4] contributes positively. The full-line expression in lambda1_ss instead gives zero. Retaining the finite integral repairs the plotted dispersion law. Linear growth by itself does not prove a particular nonlinear pattern.

**Machine coverage**  [Lean](../lean/BioProblems/Proofs/AdhesionFiniteSensing.lean) proves the following. Half-plane equivalence, uniform-mode value, finite frequency cutoff and strict correction. [SymPy](../certificates/adhesion-driven-patterns-calcium-dependent-200300612/verify.py) checks the following. Block determinant, sine cancellation, tail pairing and slope correction.

## SuppressedImmuneTiming · 면역 억제 유무에 따른 항암·면역 치료 시점

[Kim KS et al. (2014), Optimal treatment strategy for a tumor model under immune suppression, Computational and mathematical methods in medicine](https://doi.org/10.1155/2014/206287) · Eqs. (1), (3)–(5), (8)–(16), Theorems 1–2, Figures 3–4

**Registered target**  Using optimal control theory and numerical simulations, we obtain appropriate treatment strategies according to the ratio of the cost for two therapies, which suggest an optimal timing of each administration for the two types of models, without and with immunosuppressive effects.

**Scope before proof**  Box controls, 50 days, both initial tumour counts and both suppression settings, positive relative weights. Existence, necessary conditions, globally minimizing timing and the figure-specific cost comparisons.

**PARTIAL**  Both settings admit global minimizers and a convergent schedule construction. Both inputs are positive close to terminal time in the positive response setting. The reported relative durations are not certified.

Use Eq. (1) as printed and, for the no-suppression version, the stated removal of suppressive pathways. The nonnegative faces are inward. Write the effector-dependent killing fraction as E²/((E+eT)(E+g₁G)) times dT/(1+S/s₁), with its continuous value at E=0 for positive T. T has a logistic upper bound and remains bounded below on the finite horizon by its initial value times a decaying exponential, since N satisfies a linear upper comparison and both killing fractions are bounded. The remaining sources are bounded, saturated or at most linear on this horizon. If both E and G vanish the map E²/(E+g₁G) extended by zero is Lipschitz by its bounded partial derivatives on the nonnegative quadrant. This gives the compact bounds and Lipschitz hypothesis for both positive initial T values, including zero immune components. The nominal forcing and positive activation give E>0 on the terminal interval.

For the finite-horizon global construction take the exact flow on each cell under a constant action and integrate the given running cost there. With n uniform cells and actions from {0,1/n,…,1}² define V_n(n,x)=0 and recursively minimize cell cost plus V_n(j+1,next state) over this finite grid. Choose the lexicographically first minimizer. This recursion specifies a time and state policy, and propagation from the given initial state specifies open-loop times. The following error argument avoids a local stationarity assumption. The controls enter as a constant matrix G and the drift is L-Lipschitz on the common compact trajectory set. Replace any control by cell means and round within 1/n. In max norm the difference of primitives is at most 2T/n (at most T/n within one cell and T/n accumulated rounding). Thus the state error is bounded by 2T‖G‖exp(LT)/n by Gronwall. The state part of the cost changes by at most this quantity times T times its Lipschitz constant. The quadratic action cost decreases under averaging and increases by at most 2T times the sum of the action weights divided by n from rounding. The recursion hence encloses the global infimum within explicit O(1/n) error. Exact flows here define a mathematical algorithm. No numerical trajectory is assumed to have reached the bound.

The controls have a weakly converging subsequence in L² with limit in the closed convex box. Uniform boundedness of state derivatives gives a uniformly converging subsequence of states. Interval tests pass the additive controls to the limit, and continuity passes the drift. Lower semicontinuity makes the limit optimal. Convergence of costs and strict positive weights give convergence of weighted norms and therefore strong L² convergence on this subsequence. Reapplying the principle of optimality at every remaining horizon gives the feedback value. Any optimal trajectory minimizes every tail, since replacing a worse tail would improve the original cost. Neither this construction nor the adjoint conditions presume uniqueness.

The adjoint in vector form is −λ′=A e₁+Dfᵀλ, λ(50)=0, for the uncontrolled part f. The additive columns are ω₁e₃ and ω₂e₁₁. Minimization gives the displayed clips onto [0,1]. Differentiate the D_U loss in (1) with its actual m_H, giving −γ₁/(1+D_U/m_H)², whereas the printed adjoint substitutes u₁ from the separate D_L influx. At D_U=1,m_H=2,u₁=1 the normalized discrepancy is 7/36. The D_L derivative of the helper source also retains D_U in the squared denominator. The Jacobian formula removes both defects.

With τ=50−t, λ₁=Aτ+o(τ) and λⱼ=A(∂ⱼ f₁)(50)τ²/2+o(τ²) for j=3,11. Both derivatives are strictly negative when terminal T,E and the killing coefficients including e are positive. Thus both controls decay to zero but remain positive near the end in that case. Comparing two global objectives differing only in B and adding their optimality inequalities proves that increasing B cannot increase ∫u_E², and similarly for C. This is an energy result. Ordering the lengths of positive or saturated dosing intervals is a different question.

**Machine coverage**  [Lean](../lean/BioProblems/Proofs/SuppressedImmuneTiming.lean) proves the following. Strict pointwise minimization, terminal positivity, cost tradeoff and a denominator mismatch. [SymPy](../certificates/optimal-treatment-strategy-tumor-immune-11552014206287/verify.py) checks the following. Effector and drug derivatives, saturation derivative, terminal integration and comparison.

**Open**  Decide the reported duration ordering on both figures at both initial tumour sizes for each cost pair, with and without suppression.

## DualDrugHorizon · 항암제와 혈관신생 억제제의 투약 일정

[Khalili P et al. (2021), Optimal control methods for drug delivery in cancerous tumour by anti-angiogenic therapy and chemotherapy, IET systems biology](https://doi.org/10.1049/syb2.12010) · Eqs. (1), (7)–(13), (21)–(23), Remark 4 and numerical comparison

**Registered target**  Two optimal control strategies, an open-loop (calculus of variations) and a closed-loop (state-dependent Riccati equation), are applied on the system in order to find an optimal time scheduling for each drug injection.

**Scope before proof**  Five states, stated initial values, two bounded controls, fixed treatment horizon and free terminal states. Test both the SDRE feedback and open-loop claims under their respective published costs.

**PARTIAL**  The two costs are distinct. A convergent global schedule construction works for each and two state derivatives are absent from (22). The published policies have not been shown to attain those optima.

With x(0)=(0.6,0.6,0,0,0), T=250 and the physical nonnegative killing and loss coefficients, the last two coordinates stay in [0,T]. The first coordinate is bounded by logistic comparison. The second is bounded above by its free exponential, the third then by the corresponding forced linear equation. Each nonnegative face is invariant. The smooth rational drift has positive denominators on this compact box. In the notation below the two columns inject into y and w. Use separately the weights in (13) and (21) with the numerical k values.

For the finite-horizon global construction take the exact flow on each cell under a constant action and integrate the given running cost there. With n uniform cells and actions from {0,1/n,…,1}² define V_n(n,x)=0 and recursively minimize cell cost plus V_n(j+1,next state) over this finite grid. Choose the lexicographically first minimizer. This recursion specifies a time and state policy, and propagation from the given initial state specifies open-loop times. The following error argument avoids a local stationarity assumption. The controls enter as a constant matrix G and the drift is L-Lipschitz on the common compact trajectory set. Replace any control by cell means and round within 1/n. In max norm the difference of primitives is at most 2T/n (at most T/n within one cell and T/n accumulated rounding). Thus the state error is bounded by 2T‖G‖exp(LT)/n by Gronwall. The state part of the cost changes by at most this quantity times T times its Lipschitz constant. The quadratic action cost decreases under averaging and increases by at most 2T times the sum of the action weights divided by n from rounding. The recursion hence encloses the global infimum within explicit O(1/n) error. Exact flows here define a mathematical algorithm. No numerical trajectory is assumed to have reached the bound.

The controls have a weakly converging subsequence in L² with limit in the closed convex box. Uniform boundedness of state derivatives gives a uniformly converging subsequence of states. Interval tests pass the additive controls to the limit, and continuity passes the drift. Lower semicontinuity makes the limit optimal. Convergence of costs and strict positive weights give convergence of weighted norms and therefore strong L² convergence on this subsequence. Reapplying the principle of optimality at every remaining horizon gives the feedback value. Any optimal trajectory minimizes every tail, since replacing a worse tail would improve the original cost. Neither this construction nor the adjoint conditions presume uniqueness.

The open-loop necessary equations must use −P′=∇ℓ+DfᵀP, P(T)=0 and the projections of −P₄/(2k₂),−P₅/(2k₃). As pᵢ=pᵢ₀+pᵢ₁x₃+pᵢ₂w, add ΣᵢPᵢpᵢ₁xᵢ y/(aᵢ+xᵢ) to the right side of P₃′ and ΣᵢPᵢpᵢ₂xᵢ y/(aᵢ+xᵢ) to P₅′ in (22), i=1,2. Unit arguments give a nonzero 1/2 for each omitted unit term. The bounded minimizer at terminal time has limiting value zero because all costates vanish there. For (13) the state penalties include y and w, and the finite-horizon dynamic programming problem has zero terminal value. A pointwise algebraic Riccati equation omits both time dependence and derivatives of the matrix with respect to state. Consequently no equivalence with the value recursion has been established for the specific schedules.

**Machine coverage**  [Lean](../lean/BioProblems/Proofs/DualDrugHorizon.lean) proves the following. Nonzero missing sensitivity, adjoint repair, endpoint sign and averaging inequality. [SymPy](../certificates/optimal-control-methods-drug-delivery-01049syb212010/verify.py) checks the following. Drug and vessel derivatives, two-state repair and action variance.

**Open**  Compare the actual saturated SDRE and steepest-descent trajectories on the given horizon with certified optimal values for their own costs, including the numerical schedule comparison.
