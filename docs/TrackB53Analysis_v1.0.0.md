# Track B 53 | 원문 대조와 수학 논증

등록 당시의 질문, 수학 명제, 필수 분기를 각 레코드에 보존했다. 분석은 인용된 판본의 수학 모형 범위에 한정한다. 형식증명과 인증서가 맡은 범위는 별도로 기재했다.

## 종양 혈관과 조직의 압력 차가 사라지는 깊이 · asymptotic-biphase-tumor-fluid-flow-210103400

**완전 증명**  [원문](https://arxiv.org/abs/2101.03400) · eq:pbp through eq:pbPtilde, prop:estim0, prop:expodec, prop:estimexpan, prop:pfrakk and prop:peps

**등록 범위** Shared positive definite tensor on a smooth tumor domain, positive α, β, Dirichlet data H^(s+1/2), ε→0, exponential interior decay and all finite boundary layer orders for smooth coefficients and data.

두 압력의 가중평균이 모든 양의 ε에서 정확히 조화해임을 이용해 내부 지수감쇠와 임의 차수의 경계층 오차를 재증명했다.

Let L=−div(E grad) in the smooth bounded domain of the paper, with its common uniformly positive tensor. Weight the first equation by B and the second by A and add. Thus LW=0 exactly with trace (Bπ_t+Aπ_c)/s, and the independent difference equation is the screened equation displayed above with trace h=(π_t−π_c)/2. Reconstruction gives p_t=W+2Aq/s and p_c=W−2Bq/s, also when A=B or h=0. This proves equivalence in both directions. The Dirichlet lift and coercivity on zero trace give unique weak solutions. For fixed ε the usual elliptic regularity with smooth coefficients gives H^(1+j) for H^(1/2+j) traces. For 0<ε≤1, testing against q minus a bounded H¹ lift and using Young's inequality bounds ε²‖∇q‖²+s‖q‖² by a constant times the squared H^(1/2) trace norm. Together with the harmonic lift estimate this yields both preliminary bounds.

For the inner domain Ω_d put I(t)=∫_{dist>t}(ε²|∇q|²+q²). Use a Lipschitz cutoff η increasing from zero to one between distances t and t+L₀ε, and test with η²q. Absorbing the mixed term by ellipticity gives I(t+L₀ε)≤C I(t)/L₀² with C independent of t and ε. Choose L₀ so the factor is below 1/2. Iterating floor(d/(L₀ε)) times and absorbing ε⁻¹ into a slightly smaller exponential proves the stated interior H¹ bound for every fixed d>0, including trivially empty inner domains. This also gives the same interior limit for each pressure.

For smooth data work in inward tubular distance z, tangential coordinate y, ρ=z/ε. Pull back ε²L+s, retaining the Jacobian, mixed derivatives and coefficient variations. Taylor expansion in z gives operators L_j at orders ε^j. L_0=−E_nn(y)∂ρ²+s. Each higher L_j has smooth surface coefficients and polynomial ρ factors from Taylor expansion. Define q₀ as displayed and, successively, L_0 q_j=−Σ_{i=1}^j L_i q_{j−i}, with zero trace for j>0 and decay at infinity. At fixed y every forcing is an exponential times a finite polynomial, because differentiating the exponential in y only inserts polynomial factors. After division by E_nn write it as exp(−γρ)Σ b_iρ^i. Solve for exp(−γρ)Σ c_lρ^l with c₀=0 by descending from the highest term, setting absent coefficients zero and
2γl c_l=l(l+1)c_{l+1}+b_{l−1} for l≥1.
The decaying homogeneous solution with zero trace vanishes. Uniqueness makes the local profiles agree on overlaps in normal coordinates. Smoothness and compactness give uniform exponential domination for each finite set of derivatives. For the order k cutoff sum Q, all coefficients through k cancel. On the collar the residual of (ε²L+s)Q is bounded by C ε^(k+1)(1+ρ)^m exp(−cρ) for some m and c>0 by the finite Taylor remainder, with cutoff derivatives exponentially small away from zero. Its L² norm is O(ε^(k+3/2)) by dz=ε dρ. The error has zero trace. Testing its equation against itself gives ‖q−Q‖₂+ε‖∇(q−Q)‖₂≤C ε^(k+3/2). This implies the stated L² order k+1 and H¹ order k+1/2 for all k≥0. Multiplication by (A−B)/s gives the p remainder exactly. No infinite-series convergence is needed.

Source checks. The convention zeroing q_j for j≤0 would erase the nonzero trace at index zero. Only negative indices vanish by convention. In the proof after eq:HK the b_l in the descending formula must be b_{l−1}. For γ=1, forcing 4ρ has c₂=1 and c₁=1, whereas c₁=3 gives a spurious constant 4. The correct mean factor is (A−B)/s=(A−B)/(E_nn γ²), not (A−B)/γ² at arbitrary normal conductivity. A=3,B=1,E_nn=2 gives 1/2 versus 1. For constant traces on the isotropic unit ball set k=√s/ε. Then q=h sinh(kr)/(r sinh k), q(0)=hk/sinh k and p=W+(A−B)q/s with W constant. Both derivatives vanish at zero by the even expansion. The printed denominator sinh(√s ε) fails at r=1 when √s=1 and ε=1/2. Finally (rf)″=rf″+2f′ requires the factor two in the displayed radial difference identity, already detectable on f=r. These corrections preserve the registered asymptotic conclusion.

**오식·해석 감사** 공개 원고의 단위구 분모, 계수 점화 지수와 일부 텐서 배율을 고쳤다. 평균 압력도 단위구에서 명시해를 갖는다.

**형식증명 (Lean 4)** 가중 압력의 조화 방정식으로의 소거, 두 압력 복원, 에너지의 영점, 구면 경계·계수 점화식·방사형 연산자의 반례와 보정식을 증명했다.

**수치·기호 검증 (SymPy)** 두 모드의 분리, 다항식 점화의 작용, 경계층 적분, 구면 해의 미분방정식을 확인했다.

## 종양 휴면과 재발 사이 주기궤도의 충돌 · tumour-immune-singular-bt-unfolding

**부분 해결**  [원문](https://arxiv.org/abs/2609.26327) · full_single_epsilon, scalingC_reduced_again and Sec. 6.2.1

**등록 범위** Keep all three parameters, global SNPO count, fixed-ray selection, h→0 and ∞ and both extreme ratios ε/β₁. Distinguish actual positive ε from the singular limit.

원래 3차원 모형에서 ε/β₁이 0 또는 무한대로 가는 경로도 포함해 원점 근처의 허수 고유값 교차가 하나임을 보였다.

Divide full_single_epsilon by M+δ>0. With m=M the third equation gives EM=rC. Adding that equation to the second and to the first gives the positive branch displayed above, and the tumour-free branch has E=rα₁/b. The intersection is α₁=cb. The derivative of the positive-branch supply at m=0 is −c(b+F(0)), strictly negative for the listed parameter regime. Write the characteristic polynomial of the divided field as λ³+T₁λ²+T₂λ+T₃. The exact Jacobian has rows
(−m−r²b, −E+r³F′C, r+r³F), (−m, −E+r²cg(1−2m), r−r²g), (m,E,−r).
At m=0 the zero root is simple since T₂=br³(1+c−rcg)>0. This does not exclude a singular degeneracy in the joint limit.

At small positive m,r,b, T₁=m+r[1+c(1−m)]+O(r²)>0, and T₃=−gm r⁵ α₁′(m)>0. The principal minors give T₂/r²=−cg m+O(m²+rm)+rb(1+c+O(m+r)). Therefore T₂>0 implies m≤C rb throughout a sufficiently small fixed neighborhood, uniformly in the ratio of the two small parameters. Any nonzero pure imaginary pair requires T₂>0 and T₁T₂=T₃. Insert m=rb y. The divided expression (T₁T₂−T₃)/(br⁴) extends analytically to the joint origin in r,b on bounded y, with limit (1+c)(1+c−cg y). Its y derivative tends uniformly to −cg(1+c). The implicit function theorem and boundedness just proved give exactly one such y near the origin for all sufficiently small r,b>0. Indeed the limit root is positive, α₁ remains positive there, T₂=T₃/T₁>0 and the cubic factors into (λ+T₁)(λ²+T₂). The third root is separated for each positive r,b, and the nonzero derivative of the determinant condition yields a transverse spectral crossing. This addresses both extreme ratios for the local spectrum only.

There is no periodic-orbit count in a spectral test. The earlier certificate evaluated a canonical potential and a log-concavity identity without deriving a return map for this field. In particular V″(3/4)=−1/2, and positive curvature on (0,1) must be restricted to (0,1/2). The original reduction tree is retained for inspection. No identification of its h with a particular physical parameter is imposed.

**오식·해석 감사** 기존 인증서는 보조 다항식 항등식만 확인했다. 주기궤도 선택의 유일성을 증명했다는 표시는 부분 해결로 바로잡았다.

**형식증명 (Lean 4)** 양의 평형을 원래 식에 대입하고 단순 영근의 계수, 허수근 조건과 극한식의 유일근, 이전 볼록성 주장에 대한 반례를 증명했다.

**수치·기호 검증 (SymPy)** 원래 3차원 계의 특성다항식과 평형 기울기, 두 작은 모수의 비율에 무관한 극한 및 기존 보조식의 반례를 검산했다.

**남은 필수 분기** 실제 계에서의 고정 비율 주기궤도 선택과 전역 귀환, h의 양 극한을 포함한 주기궤도 안장마디 곡선의 개수.

## 다능성 회복 과정의 유전자 전환 순서 · single-reveals-stochastic-phase-nalpone0095304

**부분 해결**  [원문](https://doi.org/10.1371/journal.pone.0095304) · PMC3990627, Figures 4–5 and Methods dNormal and AICc

**등록 범위** Uniform and one or more Gaussian event distributions, inferred productive trajectory, activation and inactivation order, gene dependence and finite-sample comparison.

각 전환 곡선을 정확히 알아도 세포 안에서 유전자들이 독립적으로 바뀌는지 정할 수 없다. 이상적 자료에서 곡선의 구성 성분을 복원할 조건을 구했다.

A finite signed sum of normal CDFs with distinct (μ,σ), σ>0 and nonzero weights, is identifiable up to permutation from its exact curve on an open interval. Subtract two representations, continue the analytic equality and differentiate. In the putative nonzero sum of Gaussian densities choose largest σ and then largest μ. Dividing by that density and sending t to positive infinity kills all other terms, forcing its coefficient to vanish. Iterate and recover the constant. Duplicate components merge. A nonconstant affine uniform ramp on an interior interval cannot equal such a bounded analytic function there.

At any stage with marginal probabilities a,b, the four joint probabilities can be z,a−z,b−z,1−a−b+z exactly for max(0,a+b−1)≤z≤min(a,b). Even whole marginal time courses leave dependence unresolved: apply the two inverse CDFs to a common uniform random variable or to independent uniforms. The former orders equal-variance shifted Gaussian switches perfectly and the latter permits either order. For positive MSE and n>k+m+1 the additional m parameters require n log(MSE_old/MSE_new)>2n(n−1)m/[(n−k−1)(n−k−m−1)] to strictly improve AICc. This does not establish the effective sample count.

**오식·해석 감사** 가우스 분포의 평균 순서만으로 개별 세포의 전환 순서를 확정할 수 없다.

**형식증명 (Lean 4)** 주변확률을 고정한 결합확률의 정확한 상하한과 모형 복잡도 보정항의 차이를 증명했다.

**수치·기호 검증 (SymPy)** 서로 다른 결합분포가 같은 유전자별 빈도를 주는 반례와 보정항 차이를 확인했다.

**남은 필수 분기** 실제 중첩 관측 구간과 측정 오차를 반영한 유전자별 모형 선택, 두 단계 기전의 검증.

## 폐암 표적치료 기간과 내성세포의 증가 · modeling-resistance-recurrence-pattern-85472can193883

**부분 해결**  [원문](https://doi.org/10.1158/0008-5472.CAN-19-3883) · PMC7669719, Methods Eqs 1–14 and authors' Dynamic_resistancelib

**등록 범위** Local and distant Gompertz compositions, mutation from persisters, chemotherapy and radiation, induction length and population recurrence endpoints.

내성세포가 없는 초기 상태에서도 유효한 연속 모형의 전환식을 구하고 인쇄된 이산식과 공개 구현을 구분했다.

Compare the displayed formula image in PMC with [the authors’ continuous equations](https://github.com/bomcclatchy/Modeling-Multimodal-TKI-ChemoRadiation/blob/e2000c223f11a00246065db8e89c4a38b295e537/Dynamic_resistancelib.ipynb), functions GompertzMutation and EGFRkineticsGompertz_opt2. At each site between cytotoxic pulses with fixed persister growth rate set A=ρ, k=μρ_P, B=ρ_P−k. The common clock u removes the log factor wherever 0<N<K. Variation of constants gives the displayed R and P=P₀ exp(Bu). For A=B use R=exp(Au)(R₀+kP₀u). The sensitive component is multiplied by the exponential of the integrated drug-modified growth coefficient in this clock. At N=K the growth terms vanish. Pulses of equal log kill multiply each type by the same factor within one site, so they preserve the instantaneous composition while changing the subsequent clock.

For R₀>0 the printed step R₀ exp[(A+kP₀/R₀)Δu] agrees only through linear order in general. With kP₀Δu>0 it diverges as R₀ tends to zero, for example by exp(x)≥x²/2. The continuous solution is finite and nonnegative even at zero. Mutation cancels in the derivative of R+P. No divergent numerical output is attributed to the authors’ implementation.

**오식·해석 감사** 식 7·10의 내성세포 수 분모는 0에서 정의되지 않는다. 저자의 공개 연속시간 함수는 이 경우도 처리한다.

**형식증명 (Lean 4)** 변환 항의 보존, 초기 내성세포 수가 0인 경우의 식과 지수식의 특이성을 증명했다.

**수치·기호 검증 (SymPy)** 독립변수 변환 후 해와 중복 지수 극한, 인쇄식의 일차 일치와 영점 발산을 확인했다.

**남은 필수 분기** 실제 분포·방사선 일정·유지요법과 국소 및 원격 재발을 함께 고려한 유도 기간 최적화.

## 소아의 체격에 따른 항응고제 노출 차이 · use-real-world-data-i101002cpt2618

**부분 해결**  [원문](https://doi.org/10.1002/cpt.2618) · PMC9504927, Eqs 1–6b, Table 4

**등록 범위** Age-stratified enoxaparin anti-Xa exposure, total and fat-free mass scaling, treatment and prophylaxis, simulated versus observed exposure.

모의실험의 4시간 항응고 활성 중앙값 차이는 제지방량 기준에서 여섯 비교 모두 작아졌다.

For each stratum take the simulated median with obesity divided by the median without obesity. In age order Table 4 gives treatment ratios 60/52,70/59,86/71 and 40/41,48/46,56/50. The prevention ratios are 30/27,36/30,44/36 and 21/21,24/23,28/27. Comparing distances from one gives six strict reductions for the reported rounded values. For fixed age and sex the numerator in FFM/W is positive and independent of BMI, while both denominators are positive increasing affine functions. Hence FFM/W decreases strictly with BMI. The scaled renal clearance formula independently depends on filtration and free fraction. Equal ratios of amount to clearance require equality of the cross products for positive clearances. This scalar check alone cannot determine a four-hour concentration or an equivalence margin.

**오식·해석 감사** 표 4는 모의실험의 중앙값과 사분위 범위다. 임상 동등성 한계나 개별 환자의 투여 지침으로 해석하지 않았다.

**형식증명 (Lean 4)** 세 연령층과 두 목적 모두에서 중앙값 비율의 편차가 줄어드는 부등식과 제지방률의 체질량지수 의존성을 증명했다.

**수치·기호 검증 (SymPy)** 표 4의 열두 쌍을 유리수로 비교하고 체격 보정식을 점검했다.

**남은 필수 분기** 실측 노출 분포 전체의 동등성 및 생리기반 모형의 개인별 불확실성.

## 흑색종 세포가 모이고 떨어지는 속도의 구분 · quantifying-phenotype-clustering-behav-260424673

**부분 해결**  [원문](https://arxiv.org/abs/2604.24673) · eqn:generalode, eqn:IC, eqn:total_cells_final and Parameter estimation

**등록 범위** All 16 single-phenotype variants, observable S0 S1 S2, reported truncations, co-cultures and the inferred mechanisms for invasive and proliferative phenotypes.

16개 단일 표현형 모형에서 실제 작동하는 속도 계수를 세 초기 미분값으로 복원하고, 다른 크기 법칙까지 구별할 조건을 얻었다.

Fold an absent mechanism into a zero effective rate and use f₁=1 for every active proliferation law. With monomer-only initial data the initial dimer derivative is A=bn²/2+pn. Coagulation removes one cluster per collision, proliferation conserves cluster count, and each shedding makes one additional cluster. The special double monomer term for dimers is essential. This gives the displayed derivatives. Thus b and p are fixed by the first two observations and q by the third when shedding is present and A>0. The same jets hold at every reported cutoff ≥3 since clusters of size four cannot appear in the first two orders. At cutoff two one must specify the boundary rule. Blocking overflow events adds bnA to C″ relative to the infinite equation. Dropping escaping products while retaining losses instead subtracts (bn+p f₂^α)A. These follow from monomer–dimer collisions and dimer proliferation respectively. Both corrections are known for a fixed model.

For the untruncated equations M″=p[ψ₁′+f₂^α A] identifies the proliferation law when p>0. The third derivative C‴=−b[(C′)²+nC″]+q[f₂^β ψ₂″+f₃^β ψ₃″] then determines q f₃^β, since ψ₃″=(bn+p f₂^α)A>0 and ψ₂″ uses only already recovered quantities. For active shedding the ratio f₃^β/f₂^β distinguishes 1,(3/2)^(2/3),3/2. These finite jets use smooth finite-moment solutions. Equivalently the first orders follow by the reaction graph since a size i requires at least i−1 elementary joining or growth events. When b=p=0, no multimers occur and arbitrary shedding rates give identical outputs. Inactive parameters cannot be inferred.

**오식·해석 감사** 합체와 증식이 모두 없으면 분리 속도를 알 수 없다. 모형 안의 식별 가능성과 자료에서 모형을 고르는 문제는 구분했다.

**형식증명 (Lean 4)** 초기 미분값에서 세 유효 계수의 유일성과 군집이 생기지 않는 퇴화 반례를 증명했다.

**수치·기호 검증 (SymPy)** 단량체에서 시작한 두 모멘트의 미분과 이량체·삼량체의 첫 출현 항을 검산했다.

**남은 필수 분기** 실제 혼합배양의 표현형별 추정과 모형 선택, 관측 잡음에 따른 불확실성.
