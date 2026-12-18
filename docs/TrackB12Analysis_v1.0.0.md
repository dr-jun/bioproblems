# Track B · Mathematical audits 12

Each section retains the registered question. A refutation addresses an explicit assertion under its published hypotheses. A verification applies to the stated mathematical target. Numerical simulations and clinical generalizations receive no such endorsement. The analytic arguments below require human review. Formal verification covers only the linked theorems and certificates. The snapshots and original questions are bound by the hashes in each record. No priority claim is made.

## ImmuneCriticalWedge · 면역 반응이 늦을 때 종양 소멸의 경계

[Bi P et al. (2017), The Dynamical Behaviors for a Class of Immunogenic Tumor Model with Delay, Computational and mathematical methods in medicine](https://doi.org/10.1155/2017/1642976) · Eqs. (5)–(7), (25)–(27), Theorems 2, 8 and 9

**Registered target**  The dynamic behaviors of this model are studied, which include the existence and stability of the equilibria and Hopf bifurcation of the model with discrete delays.

**Scope before proof**  Positive rates, nonnegative data, delay zero and positive. Test the joint equilibrium existence, stability including f=σ/δ, and delay bifurcation assertions including their spectral basis.

**DISPROVED**  Both the boundary stability assertion and the phase prescription for positive equilibria fail for admissible rates.

At positive equilibrium x=f(1−βy), so exactly the roots of H in (0,1/β) count. The undelayed trace is −σ/x−fβy and determinant yH′. At y=0 the eigenvalues are −δ and f−σ/δ. At equality the center graph has x=f+f(α−μ)y/δ+O(y²). Thus y′=f((μ−α)/δ−β)y²+O(y³). Even if the quadratic term vanishes, put u=x−f(1−βy). The equation is u′=H(y)+(αy/(1+y)−μy−δ−fβy)u and y′=−yu. Comparing the first nonzero Taylor term on the center graph gives u∼H/δ (the numerator cubic has positive leading coefficient). Hence positive leading H attracts on the physical side and negative repels.

For an elementary counterexample with all rates one except μ=3, take 0<y≤1/10 and 0≤x≤1−3y/2. At x=0 the derivative is positive. On the slant (1+y)(x′+3y′/2)=y(21y²+9y−2)/4<0. Inside, y′≥y²/2. Points arbitrarily near (1,0) therefore leave through y=1/10 in finite time. This refutes Theorem 2 even under μ>α.

There is also a direct delay counterexample. Write A=δ−αy/(1+y), B=A+fβy, C=Afβy+αxy/(1+y)², D=μy, E=μy(fβy−x) at the equilibrium. These follow by differentiating (25), retaining y in the expanded B numerator's −αy term. At (7,1) for the second parameter set the characteristic function is λ²+4λ+10+(2λ−12)exp(−λτ). Here C²<E². For ω>0 the only possible square is z=4+2√15 in (11,12). Multiplication by the conjugate requires
cos(ωτ)=[E(z−C)−DBz]/Q and sin(ωτ)=ω[D(z−C)+BE]/Q with Q=E²+D²z. Both are strictly negative. The second line of (29), an odd multiple of π minus arccos, instead gives positive cosine. It is not an imaginary root at those delays. Use the angle atan2(sin,cos) modulo 2π, adding every nonnegative full turn. For a simple crossing the real part of the inverse eigenvalue derivative has sign of 2z+B²−2C−D² (differentiate (26), giving this numerator over Q). This spectral correction does not by itself determine nonlinear direction. The two exact counterexamples refute the joint published assertion, without a claim about each simulated orbit.

**Machine coverage**  [Lean](../lean/BioProblems/Proofs/ImmuneCriticalWedge.lean) proves the following. Inward barrier, strictly positive quadratic escape, phase sign and corrected sine and cosine equations. [SymPy](../certificates/dynamical-behaviors-class-immunogenic-tumor-15520171642976/verify.py) checks the following. Two exact equilibria, wedge derivative, delayed determinant and phase obstruction.

## ImmuneCubicCrossing · 방사선이 없을 때의 암세포 진동과 혼돈

[Samanta S et al. (2024), Cancer model and its possible control-A Z-type control approach, MethodsX](https://doi.org/10.1016/j.mex.2024.102895) · System (1), Eqs. (4)–(12), Theorems 6–7 and numerical simulations

**Registered target**  By performing a linear stability analysis of the equilibria and investigating the Hopf bifurcation in relation to the immune cell growth rate, we reveal the possibility of chaotic behavior when radiation is absent.

**Scope before proof**  Nonnegative states, positive rates and no radiation. Interior branches, stability, the claimed Hopf equivalence as e varies and actual existence of chaos.

**PARTIAL**  Theorem 7 fails even with no radiation. The spectral and derivative tests are repaired, while the possibility of chaotic motion remains open here.

Let C=c, N=1−c, T=(1−c)/2, e=(5c+1/2)(c+1/2)/c. This is a smooth positive equilibrium branch through c=1/2 where de/dc=4. The cubic at that point is (λ+1)(λ²−1/8). Thus H=0, yet all three eigenvalues are real and simple. Along the branch the partial derivative of the cubic in e at fixed λ is −λ/8. Every real root has nonzero speed λ/(8p′(λ)), and H′=−1/8. Both readings of the printed derivative test pass. There cannot be Hopf bifurcation there.

For any positive interior point the real and imaginary equations at iω with ω positive require ψ₂=ω² and ψ₃=Aψ₂, and conversely. Only then does implicit differentiation give real crossing speed −H′/[2(A²+ψ₂)], with the opposite sign from (12). At such a simple isolated crossing the third root is −A. Away from the crossing, the strict Hurwitz conditions are A, ψ₂, ψ₃, H positive. Neither this criterion nor numerical period doubling proves chaos.

**Machine coverage**  [Lean](../lean/BioProblems/Proofs/ImmuneCubicCrossing.lean) proves the following. Exact steady balances, real factorization and the corrected imaginary-root equivalence. [SymPy](../certificates/cancer-its-possible-control-type-jmex2024102895/verify.py) checks the following. Full Jacobian determinant along the moving equilibrium and exact slope of H.

**Open**  Establish or exclude chaos for the no-radiation flow in the registered parameter study, beyond local equilibrium and spectral information.

## ItoTumorRotation · 무작위 변동과 종양·면역 평형의 안정성

[O. Chis & D. Opris (2009), Mathematical analysis of stochastic models for tumor-immune systems, arXiv:0906.2794](https://arxiv.org/abs/0906.2794) · LaTeX labels 3–8, Figs. 13–14, Appendix A1 equations aap1–aap5

**Registered target**  Their dynamics are studied in terms of stochastic stability in the equilibrium points, by constructing the Lyapunov exponent, depending on the parameters that describe the model.

**Scope before proof**  Test the stochastic stability classifications as a function of noise, including the stated simulations at both equilibria of the first system, its Itô exponent formula and all real α.

**DISPROVED**  The stated tail instability fails for the displayed noise matrix at α=10. The corrected radial Itô drift is strictly negative at the coexistence point in every direction.

Use the actual positive equilibrium of (3) as in the unambiguous expression following the displayed matrices. Substituting x=b₁(1−b₂y) gives opposite signs for the first drift at 20 and 30. Its derivative is positive as long as x>0 and a₂>a₃y, and a root requires this latter inequality. At that root A has diagonal −a₂+a₃y and −b₁b₂y, both negative. Before substitution the second diagonal is b₁−2b₁b₂y−x, retaining b₁. The sum of off-diagonals a₃x−y has modulus below 30. Thus uᵀAu≤15 for every unit vector.

With J a quarter turn, the actual displayed B=10I+2J in the first experiment gives radial projection 10, squared norm 104. The Hessian of log norm gives (104−2·100)/2=−48, not the expression with an unsquared q₂ following (aap3). Thus the top linear exponent is at most −33 since W(t)/t→0 almost surely. This uses neither the stationary density nor an approximation to it. In the centered nonlinear system the residual adds O(r) to log drift. Stop at radius ρ sufficiently small for drift ≤−32. Escape from r₀<ρ requires sup(10W(t)−32t)≥log(ρ/r₀), with probability at most (r₀/ρ)^(64/100) by the exponential martingale. On no escape r tends to zero almost surely, and hitting zero is absorbing. This proves local stochastic asymptotic stability in the usual probability sense, inside a neighborhood of positive cell counts. The claimed instability for every α>1.8 is false already at the matrix used in the paper.

There is a separate issue with Fig. 13 under the appendix family B=αI+βJ. At α=0, β=2 the rate of log determinant of the linear flow at P₁ is tr A+4>0 by the Itô determinant formula. The larger exponent is positive, contradicting uniform negativity. This latter test concerns linear exponents, not positivity of the noisy quadrant. No continuation of the classification to all other models is inferred from either counterexample.

**Machine coverage**  [Lean](../lean/BioProblems/Proofs/ItoTumorRotation.lean) proves the following. Radial Itô correction, uniform dissipativity, missing square and corrected second diagonal. [SymPy](../certificates/mathematical-stochastic-tumor-immune-systems-09062794/verify.py) checks the following. Exact parameter brackets, derivative and noise projections, including the zero-noise-dilation trace test.

## HerTwoDoseEnergy · HER2 양성 유방암의 두 약물 병용 일정

[Lima EABF et al. (2022), Optimizing combination therapy in a murine model of HER2+ breast cancer, Computer methods in applied mechanics and engineering](https://doi.org/10.1016/j.cma.2022.115484) · Eqs. (1), (3)–(5), (13)–(17), Fig. 5

**Registered target**  However, an open problem in treatment design is to determine the therapeutic regimen that optimally combines these two treatments to yield optimal tumor control.

**Scope before proof**  Selected 3CLM0, both fixed-total and reduced-dose objectives, delivery days and daily caps, experimental benchmark, all 200 posterior cases including dose and burden comparisons.

**PARTIAL**  The selected model permits exact interval propagation and a convergent global search on a fixed daily grid. The second criterion penalizes squared doses and need not order schedules by total dose.

In (1) with λ_d=0 and (3), let D,Y be the two concentrations immediately after a pulse. Over an interval s with no administration the log odds change by
r s−λ_t Y F(τ_t,s)−λ_td DY F(τ_t+τ_d,s), where F(q,s)=(1−exp(−qs))/q, F(0,s)=s. The concentrations are multiplied by their respective survival exponentials, then incremented by the next doses, with the antibody increment multiplied by exp(−λ_di ψ_d). A coincident impulse requires specifying the left or right concentration or a finite pulse convention. Zero and carrying capacity are invariant. Equation (13) integrates the square, whereas (17) integrates the first power. Squaring a Dirac distribution in (16) is not an ordinary integral. For equal rectangular pulse widths the energy is proportional to the sum of squared doses.

For the daily interpretation and any fixed continuous jump convention, box controls on finitely many days form a compact set. Impose each fixed sum exactly by intersecting this box with the corresponding hyperplane. For (13) minimize on successively finer nets of this polytope. For (16) keep the antibody sum and intersect mesh boxes with the level of (17) by retaining every box whose outward interval for integrated burden includes the target. Uniformly vanishing enclosure widths follow from the explicit continuous propagation on compact intervals, subdividing time as well as controls. Minimize the energy lower bound across retained boxes. No feasible point is lost and every convergent subsequence of minimizing box centers limits to a feasible minimizer by continuity. Infeasibility causes eventual exhaustion by compactness. This gives a limiting global method, without an error bound for dose reduction at the published stopping tolerance.

There is a genuine distinction even on equal burden levels. Fix antibody pulses first, with a positive tail. Allow two later doxorubicin dates t₁<t₂ before the end. With positive interaction and an interior tumor fraction, the marginal reduction of integrated burden from the first dose exceeds the second. Indeed the exposure sensitivity at time t is proportional to the integral of Y(s)exp(−τ_d(s−t_j)) from t_j to t, or zero before t_j. It is strictly larger for the earlier date because the antibody tail decreases, and the derivative of the logistic inverse is positive. At doses (a,0) with a interior, the implicit function theorem therefore gives the same burden at (a−h,k(h)), with k(0)=0 and k′(0)>1. For small positive h the total rises and the energy falls. This is an ordering counterexample on a family of model levels. It does not identify the actual experimental level.

**Machine coverage**  [Lean](../lean/BioProblems/Proofs/HerTwoDoseEnergy.lean) proves the following. Logit derivative, interaction algebra, energy reversal criterion and saturated doses. [SymPy](../certificates/optimizing-combination-therapy-murine-her2-jcma2022115484/verify.py) checks the following. Integrated kernel, first variation and daily energy and dose comparison.

**Open**  Certify the two global optima for the 200 parameter draws and the actual experimental comparator, including the coincident-delivery convention and reported reductions.

## HypoxiaDoseEnvelope · 저산소 두경부암의 방사선 분할 최적화

[Fu A et al. (2026), Optimal radiotherapy dose scheduling with variable fraction sizes and breaks via sequential mixed-integer convex programming, Physics and imaging in radiation oncology](https://doi.org/10.1016/j.phro.2026.101003) · Eqs. (1)–(13), Supplement references A and B

**Registered target**  Materials and methods We formulated the dose scheduling problem as a finite-horizon optimal control problem.

**Scope before proof**  Finite treatment horizon, nonnegative doses and breaks, BED and linear caps, three post-treatment configurations and two cell labels. Solve the global scheduling problem and check what the proposed approximation certifies.

**DISPROVED**  The printed constraints fail to encode label conservation. With the log domain and total counts of Eq. (1), any feasible path with at least two steps admits a strict improvement, so no best path exists in that formulation.

See [supplement A–D](https://pmc-oa-opendata.s3.amazonaws.com/PMC13235518.1/mmc1.pdf), SHA-256 e2f5a66da9975924bee1d6e0a694fb972d7e43faad3dc0686de46d7f009deeaf. The counterexample concerns the equations as published and uses totals, not an assumption about the software.

In (S15)–(S17) only the three sums of viable and doomed counts are constrained after redistribution. They equal min(p₀,m), min(i₀,max(0,m−p₀)) and max(0,m−p₀−i₀) for total m and capacities p₀,i₀. On a tie either adjacent case produces the same totals. Use the intended disjunction, or an inactive big M large enough for the bounded horizon as stipulated in A.2.

Take any feasible solution of (9) with T≥2 and finite logs as in S8, S10 and S12. At the start of T, let p be total P and x its viable part. Necessarily x>0. Keep the entire schedule and earlier pre-redistribution states fixed. At the output of T−1 replace x by x/2 and add x/2 to its doomed label. All constraints up to that output are unchanged. At T the P total after irradiation and growth is c₁sx+c₂(p−sx) by S1–S2. Here s>0 for any finite dose, c₁>c₂ for Table S2. Recompute these two entries, leaving I and H unchanged. The new P total is strictly smaller by (c₁−c₂)sx/2. Logs remain finite. Repack the new terminal total according to the displayed map with any nonnegative split. No further log is needed. BED, daily limits, linear constraints, prescribed breaks and horizon are identical, but (1) is strictly smaller. Hence any feasible schedule-state pair is beaten. This also applies to the stated multi-day horizons. The defect is not a question of the numerical stopping tolerance.

Even if the intended objective counts only viable cells, the unconstrained terminal split can assign all cells to the doomed label, giving zero at unchanged dose. If logs at zero are replaced by continuous exponential identities, the assignment defect persists. Thus the claim that (3), (4), (8) fully characterize these dynamics fails. In mere redistribution, introduce nonnegative transfers for each label with row sums equal to that label's pre-transfer counts and combined column sums equal to the capacity map. At minimum both label totals then persist. A physical transport rule must further specify which cells move. This refutation does not rank clinical schedules or claim that code used the defective split.

**Machine coverage**  [Lean](../lean/BioProblems/Proofs/HypoxiaDoseEnvelope.lean) proves the following. Strict improvement at the final step, label nonconservation, a repair and the capacity map. [SymPy](../certificates/optimal-radiotherapy-dose-scheduling-variabl-phro2026101003/verify.py) checks the following. Surviving and doomed mass identities, capacity boundary, and sign of the growth gap.

## LymphomaClearanceEdge · 림프종의 면역 회피와 소멸 문턱

[Nazanin Mokari & Bryce Morsky (2026), Strategies for Tumor Elimination and Control Under Immune Evasion and Chemotherapy Resistance, Bulletin of mathematical biology](https://doi.org/10.1007/s11538-026-01794-1) · Eqs. (1), (7)–(11), Table 1 and Proposition 1

**Registered target**  The evolutionary and ecological dynamics of tumors under immune responses and therapeutic interventions pose major challenges to long-term treatment success.

**Scope before proof**  Test the claimed thresholds for elimination, persistence and dominance for both resistance mechanisms including equality, varying recruitment, with or without chemotherapy.

**DISPROVED**  At equality in Proposition 1 a reduced-antigen example is asymptotically stable with no nontrivial equilibrium. Equation (9b) also needs a sign change.

Use reduced antigen presentation (8), so ρ₁=θ₁ρ and μ₁=θ₁μ. Put α=1.636, ζ₁=0.4908, θ₁=0.7, ζ₂=χ=0, κ=500, δ=0.3743, ρ=1.131, η=20.19 and μ=0.00311. Vary recruitment to σ=δα as allowed in the threshold analysis. Then α₁=0.7α and both entries of the maximum in Proposition 1 equal E₀=α. Each per capita growth rate is its immune coefficient times α(1−T/500)−E. For two positive types log T₁−0.7 log T₂ is constant.

At a nonzero equilibrium 0<T<500 and E=α(1−T/500). Put w=0.7T₁+T₂. The effector derivative divided by α is wg(T)(1−T/500)+δT/500. For T≤340 the gain is positive. For 340≤T<500 one has −g(T)≤μ−ρ/(500+η)<δ/[500(1−340/500)]. Using 0<w≤T gives strict positivity again. Thus there is no such equilibrium. More generally (9b) requires σ divided by total losses minus stimulation, since the source enters with a plus sign.

For stability take T initially small. While T≤340, (α−E) positive part is bounded by its initial value times exp(−δt), by comparison. Therefore T′≤T[(α−E)₊−0.7αT/500]. The exponential of the integral of the first coefficient bounds the growth factor and closes this neighborhood by continuation. Dividing T by that integrating factor gives an upper bound tending to zero by scalar quadratic decay. For small T, |wg|≤constant times T and δ−wg≥δ/2. The linear equation for E−α then yields stability and convergence to zero of that deviation. This proves asymptotic stability in the nonnegative state space, even though the linear test is inconclusive. The strict iff and the promised alternative are both false. One admissible mechanism suffices to disprove that universal threshold. This does not negate separate numerical therapy comparisons.

**Machine coverage**  [Lean](../lean/BioProblems/Proofs/LymphomaClearanceEdge.lean) proves the following. Activation bounds and exclusion inequality, including the corrected steady-state sign. [SymPy](../certificates/strategies-tumor-elimination-control-11538026017941/verify.py) checks the following. Threshold equality, two nullclines and exact parameter inequalities.
