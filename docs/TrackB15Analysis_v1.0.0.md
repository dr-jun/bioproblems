# Track B · Mathematical audits 15

Each section retains the registered question. A refutation addresses an explicit assertion under its published hypotheses. A verification applies to the stated mathematical target. Numerical simulations and clinical generalizations receive no such endorsement. The analytic arguments below require human review. Formal verification covers only the linked theorems and certificates. The snapshots and original questions are bound by the hashes in each record. No priority claim is made.

## QuiescenceTransportDecay · 증식세포와 휴지세포가 섞인 종양의 회복 속도

[Shangbin Cui (2007), Asymptotic Stability of the Stationary Solution for a Hyperbolic Free Boundary Problem Modeling Tumor Growth, arXiv:0712.2484](https://arxiv.org/abs/0712.2484) · (1.1)–(1.9), Theorem 1.1, (2.23), Lemmas 6.2–6.4 and §7

**Registered target**  In this paper we study asymptotic behavior of solutions for a free boundary problem modeling the growth of tumors containing two species of cells: proliferating cells and quiescent cells.

**Scope before proof**  Theorem 1.1 under (1.7)–(1.9) with positive initial radius, cell sum N and the two stated weighted derivative bounds. Check simultaneous exponential return of both populations, their weighted gradients and the radius.

**VERIFIED**  Theorem 1.1 follows with a time-difference repair in the evolution estimate. The printed two-parameter estimate itself is false.

Take the original analytic rates and stationary state of (1.7)–(1.9). Write p=P/N on the normalized radius and z=log R as in Section 2. In X=C[0,1]×ℝ and its weighted domain X₀ from Section 2 let U denote the departures of (p,z). The initial norm in X₀ is ≤C₀ε because log is Lipschitz near the positive R*. The paper's stationary linear decay and transport estimates are analytic inputs here, specifically Lemmas 6.2–6.3 and the characteristic bounds through (6.32). We detail how to use them without the erroneous two-time inequality.

In (6.23)–(6.24), set s=t. The propagator is the identity, whereas the proposed bound tends to zero, already with V=0. For the repair choose μ<ν<μ*. Under (6.22), conjugate transport from time s to stationary transport as in (6.27)–(6.31). The characteristic substitution and inverse have uniformly bounded norms on both spaces by their weighted derivative bounds. In either space the transformed perturbation has norm ≤Cε by (6.32). Duhamel with Lemmas 6.2–6.3 gives, after multiplication by exp(ν(t−s)), a constant times the initial norm plus Cε times the integral of this weighted norm from s to t. Gronwall gives rate ν−Cε>μ in **elapsed** time. The starting time is arbitrary, so the same constants control all subintervals.

For a candidate V with sup exp(μt)‖V(t)‖_X ≤ Bε solve (7.2). By (3.9) its weighted X₀ running supremum Y obeys Y≤C₁C₀ε+C₂Y²/μ by integration of exp(−μs). With B=2C₁C₀ enlarged if needed, choose C₂Bε/μ<1/4. Continuity excludes the first crossing of Bε. The local construction of Section 4 continues indefinitely. For two candidates the difference equation has the additional source (A(V₁)−A(V₂))U₂. Its X norm is ≤C‖V₁−V₂‖_X‖U₂‖_X₀ because the transport speed difference vanishes at both endpoints with bound C r(1−r)‖V₁−V₂‖_X. The smooth remainder has local Lipschitz constant C B ε exp(−μt) by (2.23) and Taylor's formula. The weighted output distance is bounded by C B ε/μ times the sum of input and output distances. Taking this coefficient below 1/3 yields contraction on the complete X ball with prescribed initial value. Its fixed point inherits the X₀ bound.

For continuous initial profiles with bounded weighted derivative but without endpoint derivative traces, approximate in the logit coordinate log(r/(1−r)) by clamping far tails and smoothing. This converges uniformly and preserves the derivative bound for the departure by the Lipschitz inequality in that coordinate. The estimates in X for differences include at most C times the initial difference, so they pass to a uniform limit. Characteristic uniqueness identifies this limit with the given solution. The Lipschitz inequality passes to the limit for every pair of interior points and hence bounds the derivative wherever defined. Convert back by boundedness of exp on the resulting compact z interval and Q=N−P, including the complementary weighted derivative. Increasing the final constant gives the strict bounds of Theorem 1.1.

**Machine coverage**  [Lean](../lean/BioProblems/Proofs/QuiescenceTransportDecay.lean) proves the following. Diagonal obstruction, shifted identity, bootstrap closure, uniqueness bound and complement error. [SymPy](../certificates/asymptotic-stability-stationary-solution-hyp-07122484/verify.py) checks the following. Shift composition, characteristic coordinate, time convolution, cell balance and radius sensitivity.

## AlleeFoldAndCenter · 종양의 저밀도 성장과 면역 반응의 분기

[Eymard Hernández-López et al. (2023), Generalized Hopf Bifurcation in a Cancer Model with Antigenicity under Weak and Strong Allee Effects, arXiv:2306.16655](https://arxiv.org/abs/2306.16655) · Panne_Jr_a, PC1, Pcritical, HopfTeo, BTToe, BAUTT and Conclusion

**Registered target**  The Hopf and generalized Hopf bifurcation curves get analyzed through hyper-parameter projections of the model, where it gets observed that with a strong Allee effect, more tumor control persists as it has higher antigenicity, in contrast to the weak Allee effect, where lower antigenicity gets observed.

**Scope before proof**  Both weak and strong Allee regimes, all biologically positive coefficients with β=0 in the weak case. Test the critical-point classification, positive fold exclusion and the Hopf and generalized-Hopf comparison, including the claimed interpretation of control.

**PARTIAL**  The strong model has a positive fold and can have two positive equilibria. At β=0 the origin need not be stable. These facts invalidate the critical-point list and the claimed exclusion of feasible folds.

Take α=g=a=b=r=μ=1. Then x′=x(P−y)/(1+x) and y′=cx−y. With β=1/4, at c=1/6 the positive zeros are 1/3 and 3/4 with y=cx. At c=1/4 there is a double positive zero x=1/2. There Wₓₓ=−2 and W_c=−1/2, while the nonzero eigenvalue is −11/12. Elimination by y′=0 is regular, so these are the nondegeneracy and unfolding tests for a saddle-node. Increasing c beyond the fold leaves no positive zero. All states at this bifurcation are interior. This contradicts both the count before PC1 and the biological exclusion in the conclusion. At β=0, 0<c<1, the center graph y=cx+O(x²) gives x′=(1−c)x²+O(x³), hence repulsion from the right. Negative eigenvalues for strictly positive β do not extend to the weak endpoint.

For a corrected spectral screen in this slice keep μ free and write h=x/(1+x). At a positive equilibrium c=μP/x. The trace is hP′−μ and the determinant is μh(x−β/x). Require vanishing trace and x²>β together before testing a focal coefficient. An eliminated polynomial alone retains nonphysical points.

**Machine coverage**  [Lean](../lean/BioProblems/Proofs/AlleeFoldAndCenter.lean) proves the following. Exact fold, pair, upper exclusion and weak-case sign. [SymPy](../certificates/generalized-hopf-bifurcation-cancer-antigenici-230616655/verify.py) checks the following. Planar drift, rank loss, nonzero eigenvalue and unfolding derivatives.

**Open**  Certify the first and second focal coefficients and the projected antigenicity comparison, including the two-cycle claim for the actual figure parameters.

## InvasionEnergyWindow · 산성 환경에서 종양과 정상세포의 장기 공존

[Fang li et al. (2023), Global Stability of a PDE-ODE model for acid-mediated tumor invasion, arXiv:2302.04765](https://arxiv.org/abs/2302.04765) · model, ini, thm1–thm3, P_h-matrix, ec_differentiate and group1r

**Registered target**  The approach relies on the construction of suitable Lyapunov functionals and upper/lower solutions.

**Scope before proof**  All three global convergence theorems with the original positive data, domain and Neumann conditions, including each alternative, borderline case of the non-strict inequalities and the exponential uniform rate.

**VERIFIED**  One simultaneous matrix criterion proves all the stated sufficient alternatives for exponential convergence, including the non-strict cuts.

Use the positive bounded data, smooth bounded domain and no-flux conditions of ini and model. Take the local existence and continuation lemma of the paper. Comparison gives 0<u<1 and bounds v by max(1,sup v₀), then w by the larger of that bound and sup w₀. On any finite interval u is bounded above by the unforced logistic solution starting below one, hence ellipticity there is positive. This gives global continuation by the same lemma. The three targets are coexistence with V=W=(1−b)/(1+h−b(a+d)), U=1−(a+d)V, tumour only with U=0,V=W=1/(1+h), and healthy with U=1,V=W=0.

Use H(s,S)=s−S−S log(s/S), with H(s,0)=s. Integrate H(u,U)+(B/r)H(v,V)+e(w−W)²/(2c). In the first case put δ=1, in the second δ=(a+d)/(1+h)>1. For deviations X,Y,Z, the negative derivative dominates the integral of
δX²+B Y²+e Z²+(a+bB)XY+dXZ+(Bh−e)YZ.
Indeed the discarded diffusion terms are nonnegative and the second case uses (δ−1)u≥(δ−1)u². In the healthy case use instead weights B/b in place of B on the tumour entropy, δ=1, and in this quadratic replace b,h by 1,h/b. This follows from v≤1 and (b−1)v≥(b−1)v².

Write A=a+bB with the effective parameters. Choose e=Bh+2B−A(A+d)/(2δ). For the symmetric matrix Q of this quadratic,
16δ det Q = (4δB−A²)(4δB(1+h)−(A+d)²).
The two strict tests displayed above give positive leading minors and e>0 by the arithmetic-geometric mean. Here are explicit checks of all windows. Put S=a+d.

* For δ=1 require 1−√(1−ab)<b√B<1+√(1−ab). Minimize (S+bB)²/(4B) in that open interval. Its unrestricted minimum bS is at B=S/b, above the lower endpoint since S>a. Below or at the upper cutoff S=(1+√(1−ab))²/b, approximate that minimizer from inside. Otherwise use the limiting upper endpoint, giving (bS/(1+√(1−ab))+1+√(1−ab))²/4. For coexistence, S≤(1+√(1−ab))²/(1−√(1−b))² is exactly the range where the infimum is at most S, by solving the quadratic in √S. Beyond it the second displayed expression is larger. This yields thm1(i),(ii) since b<1 and 1+h>S in the first range. For the healthy case the effective b is one, giving exactly d¹ʳ and d²ʳ of thm3 with h divided by the original b.
* For tumour only require (1−√(1−b))√S<b√B<(1+√(1−b))√S from the second test. Minimize (a+bB)²/(4B) here. Its minimum ab at B=a/b lies below the upper endpoint and is accessible up to the lower cutoff S=ab/(1−√(1−b))². Above that cutoff the infimum divided by S is (j+ab/(jS))²/4 with j=1−√(1−b). Thus δ must exceed one and the infimum. Before the cutoff this is thm2(i). After the cutoff the infimum stays ≤1 precisely up to S=(1+√(1−ab))²/j² for ab<1, by solving j√S+ab/(j√S)≤2 on this increasing side. This gives (ii), then (iii). For ab≥1 the infimum is at least one and the lower endpoint gives (iv). All endpoint approximations are permitted by the strict inequalities on h.

For completeness the passage to uniform convergence uses no eventual ellipticity in the healthy case. The energy inequality first gives finite space-time squared error. The heat formula for Z over the previous unit interval implies uniform decay. For the initial term use a starting time between one and two time units earlier with small L² norm. For the forcing integrate the L² to sup estimate away from the final short interval and use boundedness on that short interval. If W>0 then u is eventually bounded strictly below one by logistic comparison. For v the uniformly parabolic divergence equation with bounded right side and Neumann data gives uniform space-time Hölder continuity on late unit slabs by boundary reflection and the parabolic Hölder estimate. A fixed-size excursion would cost a fixed amount of squared error. Thus v converges uniformly, and the driven scalar logistic equation gives u→U uniformly since 1−aV−dW is positive or strictly negative. In the latter case u decays exponentially. The energy is now comparable to squared errors for positive components and linear in the extinct one. Retain half the surplus (δ−1)u(1−u) in the latter case, which controls u for late times. Gronwall gives exponential energy decay. The same uniform Hölder estimate interpolated on space-time balls turns this into exponential sup decay of v, then of w by the heat formula and of u by scalar variation of constants, reducing the rate if necessary.

If W=0, put L=limsup sup v≤1. The logistic comparisons after w→0 give liminf inf u≥1−aL>0 and L≤max(0,1−b+abL). The affine expression is strictly below L on [0,1] by its two endpoint gaps since b>1 and a<1. Hence L=0 and u→1. The growth coefficient of v is then uniformly negative. Comparison gives exponential decay of v and w and the equation for 1−u gives the same conclusion. No assertion of necessity of the sufficient windows is needed.

**Machine coverage**  [Lean](../lean/BioProblems/Proofs/InvasionEnergyWindow.lean) proves the following. Three-variable determinant factorization and positivity, boundary gain and scalar square identity. [SymPy](../certificates/global-stability-pde-ode-acid-230204765/verify.py) checks the following. Entropy quadratic, optimizing vertex, endpoint factorization and healthy-state scaling.

## NecroticAnnulusTransfer · 괴사핵을 둘러싼 얇은 종양층의 모양 변화

[Min-Jhe Lu et al. (2022), Bifurcation analysis of a free boundary model of vascular tumor growth with a necrotic core and chemotaxis, arXiv:2212.06389](https://arxiv.org/abs/2212.06389) · linpde, bifurcation, bifurcation_point, lemma:L2 and the final kernel and range check

**Registered target**  In this paper, we continue to carry out a bifurcation analysis on such a vascular tumor model with a controlled necrotic core and chemotaxis.

**Scope before proof**  Two-dimensional annulus, controlled core, positive Robin coefficient and chemotaxis. Test the entire mode argument including monotonicity, positivity, the limiting thin layer and nonradial bifurcations for simple or coincident modes.

**PARTIAL**  The monotonicity lemma has the opposite sign for admissible thin annuli. A corrected sign criterion and high-mode bifurcations survive.

Let H_l be harmonic of angular order l on the radial interval with derivative zero at R₀ and value one at R. For l>0 it is (r^l+R₀^(2l)r^(−l))/(R^l+R₀^(2l)R^(−l)), and H₀=1. Let G_l solve the modified equation G″+G′/r−(1+l²/r²)G=0 with G(R₀)=0 and G′(R)+βG(R)=1. Both functions are positive inside and strictly decrease there with increasing l by subtracting their equations and using the maximum principle with the homogeneous difference boundary conditions. Integrating [r(HG′−GH′)]′=rHG identifies the entire three-term f(l) in lemma:L2 with the stated positive strictly decreasing integral. Thus L₂ increases exactly when D>0, is constant if D=0 and decreases if D<0.

Take R=1, β=1/2 and inner nutrient 1/10. As the thickness tends to zero the outer nutrient and slope approach 1/10 and 9/20. This follows by continuous dependence of the radial initial value problem integrated backwards with slope β(1−σ(R)). The derivative of the inner-value map in the outer value tends to one. Thus D→−1/8. For all sufficiently thin positive layers the profile increases throughout, so the outer value exceeds its radial area average A and the hypothesis of lemma:L2 holds. Every pair of orders then reverses the asserted inequality. The zero mode also retains the inner derivative term in the Wronskian, even when its threshold is zero.

For such a fixed annulus and positive surface tension the normal velocity has the same first variation at the base circle as the radial velocity, since the base is radial. The radial and normal operators generally differ beyond first order. For a boundary r=ρ(θ) the unnormalized normal derivative is ∂r−ρ′∂θ/ρ². Use this operator for the stationary condition. Separation in linpde gives Q_l=−D G_l, hence the derivative multiplier L₁−P L₂ with H′_l(R) in L₁ and the Wronskian expression in L₂. Since 0<G_l(R)≤1/(β+l/R) by comparison with the regular harmonic power with matching Robin data, f_l=O(l⁻²) by integrating H_l≤2(r/R)^l. With gap σ(R)−A positive, P_l=C l³+O(l), C=1/(𝒢 R³ gap)>0. Thus the high modes are distinct from each other and from finite lower thresholds. Here L₂>0 even at zero. Pullback to the annulus by a radial cutoff gives smooth dependence on the graph by invertible mixed elliptic problems. The derivative from even little Hölder order 3+α to α is Fredholm of index zero by the curvature and Dirichlet-to-Neumann principal symbol, a positive multiple up to sign of |ξ|³, with lower-order terms compact. Each high threshold has kernel cos(lθ) and range missing exactly this coefficient. Its parameter derivative there is −L₂≠0. Crandall–Rabinowitz gives the corresponding nonradial solutions.

**Machine coverage**  [Lean](../lean/BioProblems/Proofs/NecroticAnnulusTransfer.lean) proves the following. Thin-layer sign, reversed and corrected order, and mode quotient. [SymPy](../certificates/bifurcation-free-boundary-vascular-tumor-221206389/verify.py) checks the following. Harmonic transfer with inner Neumann data, Wronskian and limiting radial jet.

**Open**  Decide the full low-order kernel and resonant branches outside the simple cases. The false monotonicity assertion alone does not settle those branches.

## MacrophagePolarizationThreshold · 대식세포 상태 전환과 종양 소멸 문턱

[Haifeng Zhang et al. (2026), Mathematical model of tumor-macrophage interactions: Elucidating the tumor-driven macrophage phenotype reprogramming, arXiv:2603.02757](https://arxiv.org/abs/2603.02757) · Model, thm2.1 through thm2.1_e, tre0, sec:sec3_2, Fig_bif1–2 and tab:table1

**Registered target**  Bifurcation analysis further identified the polarization rate of M1 type macrophages $κ$ and the baseline level of resting macrophages $M_0$ as critical determinants of the system's dynamical behavior.

**Scope before proof**  Positive rates, fraction p, allowed zero β23 at the tumour-free equilibrium. Test the analytic threshold and the two-parameter equilibrium and stability picture as κ and M0 vary, retaining the nominal numerical diagrams and degenerate boundaries.

**VERIFIED**  The analytic threshold and a complete equilibrium and stability diagram for the tabulated two-parameter family follow by a scalar reduction. M2 abundance reverses its reported trend near the fold.

For the general positive model, boundary drifts and integrating factors preserve positivity. The sum of the macrophages satisfies a linear upper differential bound with source M₀(κ+γ(1+λ)) and decay min dᵢ. C cannot increase above K. At fixed C the macrophage matrix has nonnegative off-diagonals and strictly negative column sums. Its negative has a nonnegative inverse by integrating the positive semigroup. At zero, direct triangular solution yields tre0, including β₂₃=0. Linearization adds the tumour per-capita rate at zero to the stable macrophage spectrum, giving the exact strict threshold. Above it the reduced tumour rate is positive at zero and negative at K, so a positive root exists by continuity. This first test alone does not decide equality.

For the entire nominal diagram use the actual table, in particular β₃₁=β₂₃=0. In millions of cells set M=M₀/10⁶, y=C/(3·10⁶), d=0.056, t=y/(2(1+y)), g=0.1(1+y/(2(10+y))), A=0.431(1−y/100). At equilibrium m₁=Mκ/(d+t), m₃=Mκt/(d+t)², m₂=M(g+κ(t/(d+t))²)/d. Hence n=Σmᵢ=M(κ+g)/d and P=m₁+m₃/2=MκU with U=(d+1.5t)/(d+t)². The cancer growth rate multiplied by 1000d is MD(K(y,M)−κ), using the curve above. All positive equilibria have 0<y<100.

Put y=100z/(1+z). The exact certificate proves positivity of D by positive polynomial coefficients. For K_y the denominator is positive and the numerator coefficients from highest to lowest have four negative then five positive signs for every M>0. By Descartes and the endpoint signs there is exactly one simple critical point y_f, a maximum. Thus below κ₀=K(0,M) there is one descending root with unstable zero state. At κ₀ the zero state repels on the positive side and the descending root remains. Between κ₀ and κ_f=K(y_f,M) there are two positive roots and a stable zero state. At κ_f there is a double root. Above it only stable zero remains. K_M<0 by the displayed formula so horizontal and vertical sections follow from the same diagram.

For stability use coordinates (y,n,−m₁,−P). The subsystem has n′=M(κ+g)−dn, m₁′=Mκ−(d+t)m₁ and P′=Mκ−(d+t)P+t m₁/2. The cancer per-capita growth is A(1+(n−P)/1000)−11P/1000. The Jacobian at each positive equilibrium has nonnegative off-diagonal entries and is irreducible. Its three-dimensional lower block B is triangular stable. With coupling row r and column b and top entry a, the real spectral bound has the sign of a+r(−B)⁻¹b, the reduced derivative, since λ−a−r(λI−B)⁻¹b increases strictly for λ above the spectral bound of B. Thus the descending root is stable and the ascending one unstable. At the double root the simple zero eigenvalue has positive time factor 1/(1+r B⁻²b). The scalar reduction has strict negative second derivative and nonzero κ derivative, giving a fold attracting from above. At κ₀ the lower block stays stable, and the first nonzero center term at zero is a positive multiple of y² because K_y(0,M)>0. This establishes the boundary cases.

The figure discussion of simultaneous increases in all macrophages requires a correction. At fixed κ and M the derivative of the steady m₂ expression in y is strictly positive. Along the stable branch y_κ=1/K_y tends to negative infinity as κ approaches κ_f from below. The fixed-y κ derivative remains finite. Thus m₂ decreases on a nonempty interval there. The same argument uses y_M=−K_M/K_y for variation of M. The exact two-parameter diagram determines counts and stability for every slice, independently of plot resolution. No fit to new animal data is inferred.

**Machine coverage**  [Lean](../lean/BioProblems/Proofs/MacrophagePolarizationThreshold.lean) proves the following. Macrophage transfer cancellation, threshold comparison, change with resting supply and fold sign. [SymPy](../certificates/mathematical-tumor-macrophage-interactions-elu-260302757/verify.py) checks the following. All steady balances, transformed polynomial signs, one-turn criterion and M2 derivative.

## CarMemoryHopfExclusion · 기억 CAR-T 세포와 종양 진동의 발생 조건

[Artur Cesar Fassoni & Denis Carvalho Braga (2024), Nonlinear dynamics of CAR-T cell therapy, arXiv:2410.08034](https://arxiv.org/abs/2410.08034) · sys2, nondimpars, thmstb, equz, lemmaB, thmhop, paramuphopf and thmbt

**Registered target**  We perform a comprehensive stability and bifurcation analysis, examining model equilibria and their dynamics over the entire parameter space.

**Scope before proof**  The entire stated parameter space w>s, v>1 with positive parameters. Test the equilibrium and bifurcation classification and whether the Hopf curve under Lemma B must split each region. Respect the restricted hypotheses for the double zero case.

**DISPROVED**  A full allowed family has no Hopf split of the control branch, despite satisfying the trace lemma. Both positive-equilibrium regions occur.

For any c≥1 let z be a feasible smaller simple root on the control branch, so φ′>0. Indeed z²φ′=w−p(z/(k+z))²−s(z/(m+z))² is strictly decreasing, and φ starts at negative infinity. At equilibrium y=sx/[q(m+z)], x=(1−z)(c+z)/(v+z−1). Write the Jacobian by rows as (−a,qz,h), (s,−b,−d), (−e,0,f) where a=sz/(m+z), b=q(m+z), d=sx/(m+z), e=vz(c+z)/(c+x+z)² and f=z((1−z)/(c+x+z)−1)<0. Using φ=0 gives h=x(w/z−pz/(k+z)²) and bh−qzd=bxzφ′>0. Thus h>0. With ab=qzs the cubic has coefficients d₂=a+b−f, d₁=eh−(a+b)f, d₀=e(bh−qzd), all positive. The displayed gap is strictly positive as well. Routh–Hurwitz proves stability everywhere on this branch. At coalescence d₀=0 with d₁,d₂ positive, so no pair is gained there either.

The example meets condition 1 of lemmaB everywhere. With p=19 and u=9 the cleared equation is −9(z−1/3)(z−2/3)=0, producing two interior states. With u=7 the value of φ at one is positive, giving just one feasible root. Neither region is split by a Hopf arc. Thus thmhop fails under its stated hypotheses, while the restricted double-zero calculation for other parameters need not be contradicted. A corrected test retains the positive coefficients, gap equality and a derivative along the equilibrium branch, including dz/dp=−1/((k+z)φ′) at fixed u. A partial derivative in p alone does not test crossing.

**Machine coverage**  [Lean](../lean/BioProblems/Proofs/CarMemoryHopfExclusion.lean) proves the following. Strict Hurwitz gap, imaginary-pair exclusion, slope and two interior roots. [SymPy](../certificates/nonlinear-dynamics-car-cell-therapy-241008034/verify.py) checks the following. Jacobian polynomial, all three state equations and stability signs at two roots.

## NutrientLogisticControl · 종양 속 영양물질의 유한 시간 발산 방지

[Elisabetta Rocca et al. (2022), On a Cahn-Hilliard-Keller-Segel model with generalized logistic source describing tumor growth, arXiv:2202.11007](https://arxiv.org/abs/2202.11007) · CH2, nutr, A1–A4, b:logi2, THM:WEAK, wf:sigma, THM:WEAK:2d3d and sig:infty

**Registered target**  Note that, in order to prevent finite time blowup of $σ$, we assume a chemical source term of logistic type.

**Scope before proof**  Logistic source on a bounded domain under the published weak-solution assumptions in dimensions two and three including both lower exponents. Determine what finite-time blow-up is excluded in the mass and entropy classes. Keep the stronger regularity and pointwise question separate and explicit.

**PARTIAL**  The logistic term controls total mass and gives finite cumulative p-power on every finite interval. Weak entropy control does not establish a general pointwise continuation theorem.

On the weak solutions in THM:WEAK take w=1 in wf:sigma. The total m is absolutely continuous. Since |φ|≤1, β lies in [b₀,B]. Put a=Bκ₀ and b=b₀κ∞. Then m′≤am−b∫σ^p, and Jensen gives the displayed inequality. Thus m≤M=max(m(0),|Ω|(a/b)^(1/(p−1))) by scalar comparison, including zero data by Gronwall. Also b∫₀ᵀ∫σ^p ≤ m(0)+aMT. These estimates work at p=3/2 in dimension two and p=8/5 in dimension three and throughout both closed intervals up to two. THM:WEAK further gives a bounded entropy integral on each finite interval. Consequently the mass above concentration K>1 is uniformly bounded by (sup∫σ log σ+|Ω|/e)/log K. We invoke that theorem for existence and the entropy estimate, not for a pointwise conclusion.

The printed BC uses the gradient of σ in the mobility flux of CH1, whereas wf:phi requires the gradient of μ. On a unit disk take constant mobilities, constant positive σ and φ=(1−r²)²/4, with F′ linear on this range (a convex quadratic on the admissible closed interval suffices). Then both printed gradients have zero normal component, while Δφ=−2+4r² gives ∂νμ=−8 at unit interfacial coefficient. This is a boundary-operator test, not a solution of the time evolution. The corrected no-flux condition on μ removes the integration-by-parts term.

The stronger sig:infty result uses THM:REG:2 in dimension two with p=2, the paper's growth and constant-mobility restrictions, its stronger initial conditions and bounded initial concentration. Even a uniform bound reaching time zero cannot hold under the basic entropy assumption alone. A nonnegative cut-off of |x|^(−d/2) near an interior point has finite entropy but is unbounded. Uniform boundedness for positive times all the way to zero would contradict the weak initial trace by testing nonnegative smooth functions. This does not exhibit an interior-time singularity.

**Machine coverage**  [Lean](../lean/BioProblems/Proofs/NutrientLogisticControl.lean) proves the following. Barrier and cumulative estimates, flux square and missing boundary constraint. [SymPy](../certificates/cahn-hilliard-keller-segel-generalized-220211007/verify.py) checks the following. Radial boundary counterexample, mobility identity, exponent endpoints and quadratic mass law.

**Open**  Establish or refute a general interior-time pointwise bound with only weak data and the full exponent and mobility ranges. The mass estimate is insufficient for this.
