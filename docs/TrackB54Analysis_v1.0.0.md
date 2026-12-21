# Track B 54 | 원문 대조와 수학 논증

등록 당시의 질문, 수학 명제, 필수 분기를 각 레코드에 보존했다. 분석은 인용된 판본의 수학 모형 범위에 한정한다. 형식증명과 인증서가 맡은 범위는 별도로 기재했다.

## 종양 침윤에서 조직 유도 이동의 영향이 사라지는 속도 · negligibility-haptotaxis-effect-chemotaxis-hap-200910423

**부분 해결**  [원문](https://arxiv.org/abs/2009.10423) · CH-study, initial data-con, main thm B1–B5, CH-H-com20 and M-def

**등록 범위** Smooth bounded planar domain, χ,ξ>0, τ=0 or 1, nonnegative data as stated. Preserve existence, boundedness, supercritical alternative and both convergence branches, including order of quantifiers over χ and rate.

원고 B5에서 하나의 양의 감응도 상한으로 모든 감쇠율을 보장한다는 결론에 비선형 반례를 구성했습니다.

On the unit disk take τ=η=0, fixed ξ>0, first nonzero Neumann eigenvalue l and an associated real eigenfunction φ normalized in L². Fix c>2l so large that m=c|Ω| makes the positive integral in eta-small0 times m exceed l. Take u₀=c, τv₀=0 and w₀=δ(L+φ), L>‖φ‖∞. These are fixed admissible data with χm<4π for all sufficiently small χ>0. The comparison pair is exactly (c,c). Write z=u−c, K=(1−Δ_N)⁻¹. Then z has mean zero, v=c+Kz and w=w₀ exp(−ct−∫₀ᵗKz).

Here are the uniform remainder estimates, needed since a linearized eigenvalue alone does not disprove the assertion. The smooth-domain elliptic W²,p estimate with p>2 bounds K from L∞ to W¹,∞. The Neumann heat divergence bound for tangent fields is C(1+t⁻¹ᐟ²)e^(−lt) in L∞ (integrate the short-time heat kernel gradient estimate, then use zero mass and the spectral gap beyond time one). All fluxes are tangent. Put ρ=3l/4. Up to the first exit of sup e^(ρt)‖z(t)‖∞ ≤ Mδ, the integrated Kz has W¹,∞ norm at most CMδ/ρ. If this is less than one then w differs from w₀e^(−ct) by at most C Mδ²e^(−ct) in W¹,∞. The heat formula applied to −div[(c+z)(χ∇Kz+ξ∇w)] thus bounds that supremum by Cρ[χ(c+Mδ)Mδ+ξ(c+Mδ)δ], with Cρ independent of χ,δ,M. Choose M sufficiently large, χ sufficiently small, then Mδ sufficiently small, to improve the bound to Mδ/2. This closes by continuity and prevents finite-time loss of boundedness. Equivalently the same integral equation extends locally by contraction since the kernel singularity is integrable and the explicit w map is locally Lipschitz.

For Z=∫zφ, self-adjointness gives Z′+μZ=ξcδl e^(−ct)+E(t), μ=l(1−χc/(1+l)), with |E(t)|≤Cδ²e^(−2ρt) by the preceding bounds. Therefore lim e^(μt)Z=ξcδl/(c−μ)+O(δ²)>0 uniformly for one fixed sufficiently small δ, since 2ρ>l≥μ>0. The B5 estimate at (l+μ)/2 would give limit zero. This disproves the printed quantifier order for arbitrary positive cutoffs. For a corrected estimate on the same family keep δ fixed and fix s<l first. In the heat formula the already established bound makes the quadratic terms and tissue forcing O(e^(−2ρt)). The remaining linear flux χc∇Kz costs C_s χc times the truncated s-weighted norm, absorbable for χ small depending on s. This proves the corrected estimate for u and hence v.

**오식·해석 감사** 증명 중 chi0-def의 상수가 목표 감쇠율에 의존합니다. 목표를 먼저 고정하면 아래 자료군에서 보정된 추정이 성립합니다.

**형식증명 (Lean 4)** 첫 모드와 주장한 속도 사이의 간격, 수정된 부등식, 양의 진폭 하한과 빠른 지수 추정의 모순.

**수치·기호 검증 (SymPy)** 선형 강제항의 해와 초기값, 감쇠율 차와 시간 적분.

**남은 필수 분기** B1–B4의 일반 영역과 초임계 질량 분기, 보정된 B5의 일반 자료 확장.

## 원형 조직에서 암세포 집중과 기질 소멸의 문턱 · critical-mass-phenomenon-2d-chemotaxis-261141518

**부분 해결**  [원문](https://arxiv.org/abs/2611.41518) · eq:model, eq:regular-data, eq:remodeling-condition, thm:boundedness, thm:decay, thm:mass

**등록 범위** Radial disk system, subcritical mass χm<8π, support-dependent η bound, exact decay, supercritical data independent of tissue with bounded gradient, arbitrary target time.

8π 전후에서 에너지 하한의 성립과 붕괴를 구분하고, 신호가 지수 수렴할 때 기질의 최적 감쇠율을 얻었습니다.

For m>0, χ>0 and χm<8π choose χm/(8π)<s<1. For smooth radial v, Cauchy–Schwarz gives |v(r)−v(R)|≤G sqrt(log(R/r)/(2π)), G=‖∇v‖₂. For a=χ/s and small d>0, Young's inequality yields log∫exp(av)≤av(R)+a²G²/[8π(2−d)]+C_d by integrating (R/r)^(2−d). Gibbs' inequality bounds s∫u log u−χ∫uv below by sm log m−sm log∫exp(av). Since χ/2>mχ²/[8πs(2−d)] for small d, the trace term is absorbed with room by the H¹ norm. For bounded w this leaves positive multiples of the entropy and ‖v‖²_H¹ up to a constant. At χ=0 only the entropy conclusion is needed. The tissue ODE gives w≤max(1,‖w₀‖∞).

Conversely take a smooth nonnegative radial unit-mass bump supported at scale ε about zero, mix in a uniform fraction log(1/ε)⁻² and multiply by m. Put v₀=(1−Δ_N)⁻¹u₀. Both data are strictly positive, smooth, Neumann and independent of w₀. Scaling gives ∫u₀ log u₀=2m log(1/ε)+O(1). The interior Green singularity −log|x−y|/(2π) gives ∫u₀v₀=m² log(1/ε)/(2π)+O(1), since the rescaled log kernel is locally integrable and the background contributes bounded terms. With w₀(0)=0 and gradient bounded by B the energy is m(8π−χm)log(1/ε)/(4π)+O(1) uniformly in the tissue. Equality cancels this test's leading term.

The radial inverse kernel against s ds is I₀(min(r,s))D(max(r,s)), D=K₀+K₁(R)I₀/I₁(R), by regularity at zero, Neumann at R and the Bessel Wronskian. I₀ increases and D decreases to 1/(R I₁(R)) since (rD′)′=rD>0. Thus the minimum over s is the smaller endpoint in the paper. Its weighted mean is 2/R², strictly above its minimum. In particular η<η⁰ implies η<c=m/(πR²) for nonzero tissue. If v−c is integrable in time in W¹,∞, set A=exp(ηt−∫₀ᵗv). Then w=w₀ A/(1+η w₀∫₀ᵗ A). Multiplication by exp((c−η)t) yields a W¹,∞ limit positive wherever w₀>0, establishing sharpness for nonzero tissue. Zero tissue is identically zero.

**오식·해석 감사** 에너지의 조직 항 부호를 대조했습니다. 에너지 하한의 붕괴만으로 유한시간 폭발을 판정할 수 없습니다.

**형식증명 (Lean 4)** 임계 질량 양쪽의 부호, 엔트로피 분할 여유, 재생률과 에너지 항.

**수치·기호 검증 (SymPy)** 공간상수 기질 방정식과 변형 베셀 함수의 도함수.

**남은 필수 분기** 해의 전역 연장, 지지집합 조건에서 실제 신호의 수렴, 모든 허용 기질에 대해 지정 시간 전 폭발.

## 종양 성장 모형에서 영양분이 양수로 남는 조건 · modified-cahn-hilliard-brinkman-chemotaxis-241112505

**부분 해결**  [원문](https://arxiv.org/abs/2411.12505) · Flog, hp:h, hp:alpha, hp:b, CH1w–brinkw, teo:main and teo:main2

**등록 범위** Weak existence in 2D and 3D, all source and initial constraints, exponents including p>12/11 and q>6/5 for 3D Darcy convergence.

평균 종양분율이 특이 경계에 닿지 않는 조건과 영양분 양성 추정, 3차원 강수렴에 필요한 지수 여유를 도출했습니다.

For smooth nonnegative approximants respecting the displayed equations the mean y of φ solves y′+ℓy=mean(h). Variation of constants bounds |y| by max(|y₀|,H/ℓ)<1. For the nutrient flux α(σ)∇(γ(σ)−χφ)=∇σ−χα(σ)∇φ, test with −1/(σ+ε). Incompressibility and the boundary conditions cancel transport and boundary terms. Since α(σ)≤σ and b≥−b₀σ one obtains d∫−log(σ+ε)/dt + (1/2)∫|∇log(σ+ε)|² ≤ b₀|Ω|+(χ²/2)∫|∇φ|². The upper source bound controls ∫σ by Gronwall. Thus for integrable initial negative log and bounded phase energy the positive part of −log is uniformly integrable in the sense of a bounded integral, and Fatou at an a.e. limit rules out zero on a set of positive measure.

In 3D and 1<p≤2 the gain S>1 is exactly p>12/11. For q≥p the uncapped P₀ is at least 12p/(12−5p)>2 there. Given σ^(q/2) bounded in L∞L² and L²H¹, interpolation gives an L^(10/3) space-time bound for this power and hence σ bounded in L^(5q/3). When q>6/5 this is strictly beyond 2, so convergence a.e. implies strong L² by Vitali. Paired with weak L² velocities this identifies the transport product in distributions. This argument assumes the energy and a.e. convergence inputs.

**오식·해석 감사** 등호에서는 해당 부등식의 엄격한 여유가 사라집니다. 경계에서 해가 없다는 결론은 따르지 않습니다.

**형식증명 (Lean 4)** 평균값의 내부 보존, 이동 항의 인수분해, 두 임계 지수의 필요충분 부등식.

**수치·기호 검증 (SymPy)** 감응도와 엔트로피 도함수의 곱, 지수 경계 차.

**남은 필수 분기** 일관된 근사해 구성, 특이 퍼텐셜과 수송항 극한의 동시 정당화, 전체 약해 존재.

## 흑색종의 MITF 발현 변동과 세포 상태 전환 · quantitative-model-emergent-population-260711820

**부분 해결**  [원문](https://arxiv.org/abs/2607.11820) · eqn: rhat, eqn: phat, eqn: pi, eqn: <r^2>, eqn: L1, phenotype effective and gaussian

**등록 범위** Stationary moments over all q>0 as claimed, slow phenotype flux, homogeneous attractors and spatial waves.

정상 RNA 분포의 이차 모멘트가 유한한 범위를 분류했습니다. q=5/2에서 분산이 발산해 모든 양의 q에서 연속이라는 주장이 깨집니다.

For a,b>0, the normalized no-current marginal is proportional to r^(−q) exp{b[ar^(1−q)/(1−q)−r^(2−q)/(2−q)]} away from 1,2. At zero the singularity is integrable for q<1 and exponentially suppressed for q>1. For q=1 the density is gamma with shape ab and rate b. At infinity all moments exist for q<2. At q=2 the inverse gamma density is proportional to r^(−2−b) exp(−ab/r), giving E r²=ba²/(b−1) exactly when b>1 and divergence otherwise. For q>2 the exponential tends to one. Thus the second moment exists precisely for q>3 within this region, with logarithmic divergence at 3. For q>2 the limit L of r^q f at infinity is positive. Integrating the current equation gives E r=a−L/b, so even a finite second moment here does not justify dropping the boundary term.

In the ordinary finite-variance, vanishing-boundary regime (in particular 1<q<2), write V=Var(r). The stationary equations give Cov(r,p)=Var(p)=λp V/(λr+λp). Lagged covariances against p(0) solve U′=−λr U and W′=λp(U−W) with U(0)=W(0)=Var(p). Hence ∫₀^∞W=V/λr even at equal rates. This reproduces the proposed diffusion prefactor after multiplication by εγ². For smoothly varying a in slow time the two exponential filters have mean lags ε/λr and ε/λp, giving the stated first-order drift after the initial layer by Taylor expansion. The density flux must be γ(p−φ)ψ, linear and zero at ψ=0. Without ψ the derivative is −γ for all inputs.

**오식·해석 감사** L₁에서 밀도 ψ가 빠지면 영함수에 −γ를 반환합니다. 밀도를 곱해 보정하고 유한 분산 구간의 확산계수를 독립적으로 유도했습니다.

**형식증명 (Lean 4)** 꼬리 지수 판정과 반례, 역감마 분포의 필요조건, 영함수 반례와 보정된 선형 흐름, 공분산 계수.

**수치·기호 검증 (SymPy)** 정상 확률 흐름, 특이 지수의 해, 발산 적분과 누락된 밀도 인자.

**남은 필수 분기** 느린 시간 근사의 오차, 전체 집단의 끌개와 공간 진행파 검증.

## 종양 면역세포의 탈진과 누적 살상 효과 · multiscale-modeling-exhaustion-mathema-nalpcbi1014690

**부분 해결**  [원문](https://doi.org/10.1371/journal.pcbi.1014690) · PMC13541251, Eqs 1–9 and spatial response analysis

**등록 범위** Delayed antigen windows, functional, progenitor, terminal, helper and regulatory pools, cancer burden, spatial heterogeneity and combined interventions.

지연 이력을 보존한 채 주어진 면역 경로에서 종양 소멸의 필요충분조건을 얻었습니다. 순성장률이 0이어도 포화항으로 대수적 소멸이 가능합니다.

Let S=Tf+Tp+Tt. For nonnegative bounded initial histories and admissible nonnegative rates with positive denominators and death rates, each past-window integral is continuous and locally Lipschitz on bounded histories for Hill powers ≥1. The vector field points inward at each zero component since every outgoing transition contains its donor. Equations 2–4 cancel both transfer rates identically, without freezing either history. For S≥KT all net proliferative contributions are nonpositive, so S′≤Jmax−dmin S, yielding the bound max(S₀,KT,Jmax/dmin). C≤max(C₀,KC). Helper and regulatory equations have at most linear growth on finite intervals given these bounds, ensuring continuation of the nonspatial system under those hypotheses.

For C₀>0, Y=1/C satisfies Y′+aY=k. The integrating factor gives exactly Y=e^(−A)(1/C₀+k∫exp(A)). Clearance is equivalent to this expression tending to infinity. A→−∞ suffices, and a≡0 gives C=C₀/(1+kC₀t) for k>0. A positive limiting a gives C→lim(a)/k by comparison with the two constant logistic equations at lim(a)±ε. Zero initial cancer stays zero. For a constant antigen history c on the whole window, the half-saturation equation is cτᵢ=Eᵢ. Two histories with the same endpoint but distinct positive window integrals therefore need not give identical transfers, even when the current tumor burden agrees.

**오식·해석 감사** 탈진은 세포의 총수 방정식에서 직접 상쇄되지만 유형별 살상률이 서로 달라 살상 효과는 상쇄되지 않습니다.

**형식증명 (Lean 4)** 탈진 단계 전이 상쇄, 역수 표현, 감소의 필요충분조건과 양성.

**수치·기호 검증 (SymPy)** 지연 전이 상쇄, 상수 계수 해와 순성장률 영점의 극한.

**남은 필수 분기** 면역계와 결합한 지연계의 장기 경로 선택, 공간 이질성과 복합 개입의 전체 비교.

## 잔존 백혈병 줄기세포 수와 재발 예측의 한계 · cellular-automata-modelling-leukaemic-1098rsos241202

**부분 해결**  [원문](https://doi.org/10.1098/rsos.241202) · PMC11734627, Eqs 2.1–2.2, Table 1, Figs. 7–8

**등록 범위** Post-induction cell counts and relapse, detection thresholds, persistence, spatial competition and dwell-time summaries across all reported simulation files.

표 1의 109회 모의실험에서 50회 재발했습니다. 초기 세포 수만 쓰는 결정 규칙은 최소 38회 틀리며 그 하한이 달성됩니다.

The Table 1 initial HSC/LSC pairs are (74,1),(75,2),(125,3). Counts of cure versus relapse are (25,4),(20,20),(14,26). Each pair is fixed within its simulation group, so any deterministic rule using only these counts pays at least the smaller count per group, namely 4+20+14=38. The third-group-only rule attains this, and randomization cannot reduce expected loss by linearity. Relapse fractions increase strictly and the ratio of the third to first is 377/80. The observed negative-detection category is therefore heterogeneous within these simulations. This is neither a causal estimate for LSC number with HSC number held fixed nor a clinical rate.

For two visits the difference between dwell-weighted and simple centroids is (u−v)(a−b)/(2(u+v)). For positive dwell times equality requires equal times or equal coordinates. Equation 2.2 is invariant to independent positive rescaling of the nonzero vectors and to simultaneous coordinate permutations. Grouping into bins also loses all within-bin positions. Thus distinct spatial tracks can have identical distance summaries, and a zero vector would require a separate convention.

**오식·해석 감사** 식 2.1은 체류시간 가중평균입니다. 체류시간이 1 대 3이고 위치가 0과 2면 중심은 1.5로 단순 평균 1과 다릅니다.

**형식증명 (Lean 4)** 가능한 8개 결정 규칙 전체의 최적 오차, 재발 비율 순서와 비, 가중 중심과 산술 중심의 차.

**수치·기호 검증 (SymPy)** 표 1의 정확한 빈도와 위험비, 코사인 거리의 비식별성.

**남은 필수 분기** 원래 시간별 세포 궤적으로부터의 지속성, 경쟁 기전과 공간적 인과 가설 검증.
