# Track B · 28 · 원논문 수식과 해결 범위

공개 질문과 수학 명제의 원문은 각 JSON에 그대로 두었다. 아래의 해석적 논증은 별도로 작성했으며 Lean과 SymPy의 검증 범위는 항목별로 명시했다. 판정에는 원문의 보조정리와 아래의 별도 수학 논증도 포함된다. 기계 검증은 항목별로 표시한 명제와 계산에 한정된다. 오식은 연결된 arXiv 판을 기준으로 하며, 학술지 판과의 일치나 연구 우선권을 주장하지 않는다. 인용 수는 2026년 12월 20일 OpenAlex 조회 기록이다.

<a id="GrowthLawIdentity"></a>

## 종양 크기에서 성장 법칙 구별하기 · `comparison-catalog-intrinsic-tumor-growth-13124857`

[문제 분해 (로드맵)](../problems/comparison-catalog-intrinsic-tumor-growth-13124857.json) · [A Comparison and Catalog of Intrinsic Tumor Growth Models](https://arxiv.org/abs/1312.4857) · [원문](https://arxiv.org/src/1312.4857) · [OpenAlex 인용 158회](https://openalex.org/W2166966371)

ODE Tumor Growth Models, Eqs. (1)–(5), model comparison and power-law discussion.

All five growth functions, finite positive carrying capacity, power exponent including unity, saturation, finite and ideal observation, fitted errors and choice across tumor types.

어떤 종양에 어떤 성장식을 적용할 수 있는가?

다섯 성장식에서 잡음 없는 비정상 궤적은 네 번의 관측으로 법칙을 구별할 수 있다. 세 번으로는 부족하다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/GrowthLawIdentity.lean) 범위는 롤 정리의 두 단계 적용, 도함수 계수의 유일성, 세 관측 반례이다.
- [수치·기호 검증 (SymPy)](../certificates/comparison-catalog-intrinsic-tumor-growth-13124857/verify.py) 범위는 다섯 속도의 미분, 두 정확해와 평형 중복이다.

### 유한 관측에서 가능한 구별

원문의 다섯 식과 양의 성장률 및 유한한 양의 K를 사용한다. 양의 비정상 궤적이 서로 다른 네 시각에서 일치하면 두 모형의 속도 함수가 같다. 서로 다른 법칙이 정확히 겹치는 경우는 거듭제곱 지수 a=1과 지수성장이다. 포화 평형 P=K는 세 포화식 모두에서 일정하므로 제외가 필수다.

실제로 일차원 자율계의 유일성 때문에 비정상 궤적은 엄격히 단조이고 중간 구간에 평형이 없다. 감소 궤적은 크기순으로 정렬한다. x=log P 좌표의 다섯 속도는 r, r exp((a−1)x), r−(r/K)exp(x), rK exp(−x)−r, r(log K−x)이다. 두 속도 역수 차의 원시함수 F는 통과 시간 공식에 의해 네 점에서 같은 값이다. 롤 정리로 세 내부점에서 속도 차 G가 0이고 다시 두 점에서 G′=0이다. 개별 속도의 도함수는 0 또는 m exp(kx)이다. 0인 쪽이 있으면 양쪽 모두 0이며, 나머지 경우 두 점의 일치로 k와 m이 각각 같다. 따라서 G는 상수이고 0이다. 원래 식의 계수를 비교하면 지수 a=0 또는 2에서 도함수의 지수가 다른 법칙과 같더라도 절편이 다르다. r=0까지 허용하면 상수 궤적이 추가된다.

세 점은 부족하다. P=(1+t)²는 r=2, a=1/2인 해다. 로지스틱 K=88/7, r=log(27/5), P(0)=1이면 오즈 P/(K−P)가 매 단위시간 27/5배가 된다. 두 해는 시각 0,1,2에 1,4,9로 일치하지만 시각 3에는 16이 이미 K를 초과한다. 반면 유한한 관측 구간에서는 K를 키운 로지스틱 P₀exp(rt)/(1+P₀(exp(rt)−1)/K)가 지수해에 균등히 가까워진다. 따라서 잡음이 있으면 네 점만으로 균일한 판정 여유를 보장할 수 없다. 원문의 종양별 잔차 순위와 BIC는 관측 자료와 적합 규칙에 의존한다.

관측 오차와 혼합 자료를 반영한 종양 종류별 모형 선택은 미해결이다.

<a id="ControlGrowthDomain"></a>

## 종양 제어에서 이차 성장 부등식의 범위 · `second-order-optimal-control-problem-200907574`

[문제 분해 (로드맵)](../problems/second-order-optimal-control-problem-200907574.json) · [Second-order analysis of an optimal control problem in a phase field tumor growth model with singular potentials and chemotaxis](https://arxiv.org/abs/2009.07574) · [원문](https://arxiv.org/src/2009.07574) · [OpenAlex 인용 27회](https://openalex.org/W3086246599)

C1–C4, definition of U, foc:first, hinreichend and THM:SECOND:SUFF, displayed domain of the conclusion.

Full well-posedness and control problem with singular potentials, differentiability, necessary conditions and second-order sufficient conditions. Distinguish all nearby U from the feasible box, including degenerate boxes.

종양 상태가 잘 정의되는가? 이차 조건은 어떤 제어의 비용 증가를 보장하는가?

허용 상자 밖의 제어까지 포함한 결론에 반례가 있다. 허용 변위와 헤시안 하한을 명시하면 비용 하한을 복원한다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/ControlGrowthDomain.lean) 범위는 모든 반경에서의 반례와 활성집합 분할 후의 충분조건이다.
- [수치·기호 검증 (SymPy)](../certificates/second-order-optimal-control-problem-200907574/verify.py) 범위는 헤시안과 비용 잔차, 고정된 상자이다.

### 종단 추적이 없는 경우에도 필요한 제약

b₀=1, b₁=b₂=0, 첫 상자 [1,2], 둘째 [0,1], 기준 (1,0)을 택한다. α=β=χ=1, P=h=1, F₁(s)=s²/2, F₂=0, 모든 초기 자료와 목표를 0으로 놓으면 S 조건과 C1–C4가 성립한다. 충분히 큰 열린 제어 공 안에서 상태가 존재한다. 비용은 공간·시간 점마다 (x²+y²)/2이고 수반은 0이다. 일차 조건과 임계 원뿔 위 헤시안 하한은 물론 전체 방향의 단위 헤시안 하한도 성립한다. 그러나 원문의 Theorem THM:SECOND:SUFF 결론에 쓰인 모든 근방 제어에는 (1−t,0)이 포함된다. 0<t<min(1,반경)이면 비용 변화는 영역 부피와 시간의 곱에 −t+t²/2를 곱한 음수다. 상자 내에서는 반대로 정확한 잔차가 x−1≥0이다. 이 오류는 arXiv 수식의 양화범위에 한정된다.

### 충분조건 보정

결론의 제어는 허용 상자와 근방의 교집합으로 한정하고 본문 hinreichend의 δ,τ>0 하한을 명시한다. 원문 D2RED의 L² 유계 이차형과 균등 나머지 o(‖v‖₂²)를 사용할 때 다음으로 충분하다. 변위 v를 각 성분별로 |기울기|>τ인 집합의 부분 w와 나머지 z로 나눈다. 허용성 및 일차 부등식의 점별 부호로 z는 임계 원뿔에 있고 고정된 좌표도 0이다. D≥τ‖w‖₁이다. 헤시안 노름이 B이면 영의 부등식으로 Q≥δ‖z‖²/2−M‖w‖², M=B+2B²/δ이다. ‖v‖∞≤τ/(M+δ)이면 D≥(M+δ)‖w‖²이다. 나머지를 δ‖v‖²/8 이하로 잡으면 테일러 전개로 δ‖v‖²/8의 성장이 따른다. 이 반례로 상태의 강한 적정성이나 제약 안의 최적성을 반박하지 않는다.

특이 잠재함수 전 범위의 강한 적정성과 이차 미분 및 균등 나머지의 독립 검증이 남는다.

<a id="FractionalTumorEnergy"></a>

## 분수 거듭제곱을 쓰는 종양 모형의 제어 · `distributed-control-problem-fractional-tumor-190710452`

[문제 분해 (로드맵)](../problems/distributed-control-problem-fractional-tumor-190710452.json) · [A distributed control problem for a fractional tumor growth model](https://arxiv.org/abs/1907.10452) · [원문](https://arxiv.org/src/1907.10452) · [OpenAlex 인용 24회](https://openalex.org/W2963990441)

prima–cauchy, hpz, Wellposedness, cost, defUad, compat, Goodnc.

General three selfadjoint operators and domains, state separation, control existence, derivatives, adjoint with terminal terms and variational inequality for all allowed weights.

서로 다른 세 분수 거듭제곱 연산자에서 최적 제어와 일차 필요조건을 어떻게 구하는가?

기존 결과의 재검증이다. 상태 추정을 토대로 미분 나머지, 수반 존재와 유일성, 최적해와 종단 항을 따로 논증했다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/FractionalTumorEnergy.lean) 범위는 쌍대 소거와 사영, 영 가중치, 역시간 에너지와 두 오식의 보정이다.
- [수치·기호 검증 (SymPy)](../certificates/distributed-control-problem-fractional-tumor-190710452/verify.py) 범위는 세 수반 계수 및 종단 부호, 상자 경계이다.

### 서로 다른 연산자를 유지한 제어 문제의 재검증

A,B,C와 지수는 원문의 hpexponents–hpBs, 잠재함수와 반응은 hpDF–hpP, 초기 자료는 hpz를 따른다. H=L²(Ω), V_A,V_B,V_C는 각 단일 거듭제곱의 그래프 공간이다. A의 첫 고유값이 양수이며 세 공간은 L⁴에, D(A^(2ρ))는 L∞에 매장된다. 아래에서 A₂,B₂,C₂는 각각 A^(2ρ),B^(2σ),C^(2τ)를 뜻한다. 각 연산자의 고유기저가 일치할 필요가 없다. 상태에 관한 원문 Wellposedness의 분리·stimasoluz·contdep 및 선형 초기값 문제 Wellposednessl을 보조정리로 사용한다. 최적해, 미분 가능성 및 수반 존재는 다음과 같이 따로 얻는다.

1. **최소점.** 제어 상자는 L²에서 약콤팩트하다. 최소화열의 φ,S는 시간 H¹H와 각각 L∞V_B,L∞V_C에서 유계이므로 C([0,T];H)에서 부분열 강수렴한다. 계수는 공통 분리 구간 위에서 유계이고 거의 어디서나 수렴한다. μ와 각 연산자 항의 약수렴을 써서 고정 시험함수와 곱한 계수의 강수렴으로 상태식을 통과시킨다. 네 추적 항은 연속, 제어 제곱항은 약하반연속이다. 가중치가 전부 0이거나 상자가 한 점이어도 최소점이 존재한다.

2. **미분.** 증분 h의 L² 노름을 ε라 한다. Δ는 상태 차분이고 δ는 차분에서 선형해를 뺀 값이다. contdep로 Δφ=O(ε) in L∞V_B, ΔS,Δμ=O(ε) in L²V_C,L²V_A이다. 반응을 뺀 잔차는
   P′(φ)(S−μ)δφ+P(φ)(δS−δμ)+R이다. R은 [P(φ+Δφ)−P(φ)−P′(φ)Δφ](S−μ)와 [P(φ+Δφ)−P(φ)](ΔS−Δμ)의 합이다. 첫 항은 L²L^(4/3), 둘째는 L²H에서 O(ε²)다. f의 테일러 잔차는 L²H에서 O(ε²)다. 첫째 차분 잔차식을 δμ, 둘째를 ∂ₜδφ, 셋째를 δS로 시험해 더한다. 시간 미분의 혼합항이 지워지며 P|δμ−δS|²가 남는다. ‖δφ‖² 미분을 더하고 V_A의 강제성과 세 L⁴ 매장으로 R을 흡수한다. 구체적으로 E=‖δφ‖²_VB+‖δS‖²이면
   E(t)+c∫₀ᵗ(‖δμ‖²_VA+‖∂ₜδφ‖²+‖δS‖²_VC) ≤ C∫₀ᵗ E+C ε⁴.
   δS의 H 항은 오른쪽 E로 보완한다. 그론월 부등식과 선형해의 유계성으로 defY 노름의 잔차는 O(ε²)다. 이는 모든 방향에 공통이다.

3. **수반의 존재.** 시간을 뒤집고 M=P(φ), D=P′(φ)(S−μ), R=(A₂+M)⁻¹라 쓰면 q=R(p+Mr)이다. R은 H에서 D(A₂)로 균일 유계이고 양의 자기수반이다. M은 시간 W¹∞H, D는 L∞L⁴이다. 곱셈으로서 M′는 D(A₂)에서 H로 유계이므로 차분 역원 공식으로 R′=−RM′R이다. p,r만 B,C의 첫 n개 고유함수로 각각 투영하고 q는 위 역원으로 유지한다. p의 질량행렬은 I+R의 압축이므로 ≥I이다. r의 초기값은 κ₄(S(T)−S_Ω)의 C 투영으로 compat 덕분에 V_C에서 유계다. (I+R)p의 B 투영 초기값은 κ₂(φ(T)−φ_Ω)−RMr의 투영으로 정한다. 따라서 p 초기 H 노름도 균일 유계다. 유한차원 선형계에 가측 유계 계수와 적분 가능한 강제가 주어져 절대연속 해가 존재한다.

   r 식을 r와 r′로 시험하면 r의 V_C 에너지 도함수 및 ‖r′‖²가 C(‖p‖²+‖r‖²+‖g₃‖²)로 제어된다. 여기서 g₁,g₃는 각각 두 내부 추적 잔차다. p 식을 p로 시험할 때 (p+q)′의 기여는 ⟨(I+R)p,p⟩의 도함수 절반에 ⟨R′p,p⟩/2+⟨(RMr)′,p⟩를 더한 값이다. 마지막 항은 ‖M′r‖₂ 자체를 요구하지 않는다. ⟨M′r,Rp⟩는 ‖M′‖₂‖r‖₂‖Rp‖∞로 제어된다. 나머지는 ε‖r′‖²+Cε(‖p‖²+‖r‖²)로 제어된다. D(q−r)는 L²에서 C(‖p‖+‖r‖_VC) 이하이다. 따라서 그론월 부등식으로 p∈L∞H∩L²V_B, r∈H¹H∩L∞V_C∩L²D(C₂), q∈L∞D(A₂)를 균일하게 얻는다. C₂r은 r 식을 투영해 제어한다. 부분열 약극한에서 시간 미분은 초기 자료를 포함해 시험함수로 옮긴다. 고정 계수와 유계 선형 역원 때문에 약극한에 곱의 손실이 없다. B 투영은 V_B에서 강근사하므로 (q+p)′∈L²V_B*도 얻는다.

   유일성에는 영 자료 차분의 두 번째 식을 역전 시간 0부터 s까지 적분하고 p와 짝짓는다. 첫 식은 q로, 셋째는 r로 시험한다. pq가 지워진다. F(s)=∫₀ˢ(‖q‖²_VA+‖p‖²+‖r‖²_VC)+‖∫₀ˢp‖²_VB+‖r(s)‖²라 쓰자. w=D(q−r)−f′p에 대해 ‖∫₀ˢ w‖²≤CT F(s)이다. ∫⟨∫w,p⟩ 및 V_B 노름을 보완하는 ∫⟨∫p,p⟩에 각각 ‖p‖²의 1/4을 흡수하면 F(t)≤C∫₀ᵗ F가 되어 해가 유일하다.

4. **최적성.** 선형식에 q,p,r을 짝지어 합하면 자기수반성으로 η의 계수는 A₂q−p+M(q−r)=0이다. 나머지는 (q+p,ξ′)와 (r,ζ′)를 포함한다. 약형 secondaav와 r의 부분적분으로 내부 및 종단 추적 변분 합이 ∫rh와 같다. 따라서 h=v−u에 대해 ∫(r+κ₅u)h≥0이다. 가측 부분집합별 경쟁자로 점별 부등식을 얻는다. κ₅>0에서는 −r/κ₅의 사영이고 0에서는 r의 부호에 따라 하한, 상한 또는 자유다. compat가 없을 때에도 선형해를 통한 소거 전 필요조건은 유효하다. 강한 수반 정리는 compat 아래의 주장이다.

### 부호와 상수 감사

원문 Wellposednessa의 추정 직전 등식은 ∫ₜᵀ⟨r,r′⟩=(‖r(T)‖²−‖r(t)‖²)/2로 써야 한다. r(s)=s와 t=0,T=1에서 차이가 확인된다. 유일성 추정의 두 항 차의 제곱에는 일반적으로 계수 2가 필요하다. 1과 −1이 반례이고 (x+y)²≥0이면 보정식이 따른다. 위 증명은 두 수정을 포함한다.

<a id="VanishingTumorLayer"></a>

## 종양 모형에서 완화 계수가 사라지는 극한 · `vanishing-parameter-optimal-control-problem-190304930`

[문제 분해 (로드맵)](../problems/vanishing-parameter-optimal-control-problem-190304930.json) · [Vanishing parameter for an optimal control problem modeling tumor growth](https://arxiv.org/abs/1903.04930) · [원문](https://arxiv.org/src/1903.04930) · [OpenAlex 인용 24회](https://openalex.org/W2921789072)

State system, initial_data, THM_WELLPOSEDNESS_STATE, EQAggprima–terza, DEF_solution and foc_finale.

Fixed positive beta as alpha tends to zero, state and adjoint, possibly incompatible initial chemical potential, variable controls, optimal control approximation and limit stationarity. Include EQprima through ICEQ with all three printed initial values and separately test the trace-free reading.

완화계수 α가 0일 때 원문에 적힌 세 초기값을 모두 만족하는 최적 제어가 항상 존재하는가?

원문 ICEQ의 세 초기값을 실제 흔적으로 해석하면 허용 상태 자체가 없는 자료가 있다. μ의 초기 흔적을 요구하지 않는 약한 정식화는 반례 대상에서 제외된다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/VanishingTumorLayer.lean) 범위는 강제되는 평균 초기값과 모순, 모든 모드의 보정 에너지, 수반 종단 조건이다.
- [수치·기호 검증 (SymPy)](../certificates/vanishing-parameter-optimal-control-problem-190304930/verify.py) 범위는 빠른 모드와 느린 모드, 초기·종단 계수이다.

### 원문에 적힌 초기조건을 그대로 둘 때

EQprima–ICEQ와 THM_existence_of_opt_control을 함께 읽는다. 임의의 매끄러운 유계 영역에서 β=1/2, P=1, F=0, μ₀=1, φ₀=σ₀=0, 상자 [−1,1], b₀=1, 나머지 비용 계수와 목표는 0으로 둔다. 두 잠재함수 성분이 0이므로 defF–F의 비음성, 볼록성, 미분 및 성장 조건을 만족한다. 일반 가정에 이중 우물의 개수를 지정하는 조항은 없다. 모든 초기 자료는 매끄럽고 노이만 조건에 맞는다.

거의 모든 양의 시간에 공간 평균 m=평균 μ, s=평균 σ, f=평균 φ′는 f=s−m과 m=f/2를 동시에 만족한다. 따라서 3m=s이다. 제어가 무엇이든 σ는 H=L²에서 시간 연속이고 s(0)=0이다. 양의 정칙 시각을 0으로 보내면 m의 극한은 반드시 0이다. 약한 평균 의미로도 μ(0)=1은 불가능하다. 그러므로 **세 초기값을 모두 실제 흔적으로 요구하는** 극한 최적화에는 허용 상태가 하나도 없고 최적 제어 존재라는 보편 명제도 거짓이다. 이는 수치적 불일치와 무관하다.

### 올바른 극한 및 원문의 약한 해석

원문의 reg_m은 μ∈L²(0,T;V)만 준다. 한 점의 대표값을 임의로 지정하는 해석에서는 그 조건에 수학적 제약이 없으며 위 반례는 그 약한 정식화를 반박하지 않는다. α>0에서만 μ₀를 주고 극한에서는 φ₀,σ₀만 둔다. 예의 상수 모드에서 영 제어로 αm′=s−3m, s′=m−s, φ′=2m이다. 에너지 (αm²+s²)/2의 도함수는 −(m−s)²−2m²이다. 초기 에너지가 α/2이므로 m은 시간 L²에서, s와 φ는 균등하게 0으로 간다. 모든 노이만 모드 λ≥0에서 (αm²+s²+λφ²)/2의 도함수는 −(m−s)²−(φ′)²/2−λ(m²+s²)이다. α=0에서도 영 초기 자료의 유일성이 따른다. 보정 문제의 유일 최적 제어는 0이다. 두 시정수는 특성식 αz²+(3+α)z+2에서 직접 확인된다.

종단 적분에서 p(αδμ+δφ)−βqδφ=αpδμ+(p−βq)δφ이다. 양의 α에서는 같은 첨자의 pα,qα에 고정 β를 사용한다. 극한에는 DEF_solution처럼 p−βq와 r의 종단값만 남는다. 예컨대 상수 모드에서 q+p=0, p−βq=1이면 p=1/(1+β)이다. 극한에 p(T)=0까지 요구하면 안 된다. 원문이 실제 사용하는 약한 극한에서는 기존 상태·수반 수렴 정리의 가정 아래, 고정 최적점까지의 제곱거리 항과 고정 경쟁자 비교가 제어의 강수렴을 주어 수반 부등식의 곱을 통과시킨다. b₀>0이면 −r/b₀의 상자 사영, b₀=0이면 r 양·음에서 각각 하한·상한, 0에서는 자유다. 이 보정 문제 전체의 독립 재증명은 반례의 근거가 아니다.

또한 CP 요약의 비용 두 번째 인수 μ는 costfunct의 정의와 뒤의 수반식에 따라 σ로 읽어야 한다. s=3, m=1과 목표 0에서 두 제곱 오차는 9와 1이다. 원래 반례는 추적 가중치가 0이어서 이 차이에 영향을 받지 않는다.

<a id="StemOscillationSpectrum"></a>

## 분화 모형에서 진동과 대칭이 갈리는 조건 · `generic-differentiating-stem-cells-reveal-210513702`

[문제 분해 (로드맵)](../problems/generic-differentiating-stem-cells-reveal-210513702.json) · [Novel Generic Models for Differentiating Stem Cells Reveal Oscillatory Mechanisms](https://arxiv.org/abs/2105.13702) · [원문](https://arxiv.org/src/2105.13702) · [OpenAlex 인용 22회](https://openalex.org/W3167492598)

Equations (1)–(3) and appendix Analysis of mathematical concepts in the cross-repressilator.

Symmetric three-component standard, OR and AND models, Hopf spectral conditions, nonlinear differentiation scenarios, broken symmetry, global cycles and higher dimensions. Include zero-frequency degeneracy and the existence of oscillating families.

억제 회로의 진동은 언제 멈추며 세포 운명은 어떻게 갈라지는가?

대칭 OR 모형의 이중 영 고유값에서 이차항을 계산해 불안정성을 보였다. 네 유전자와 다섯 유전자 모형의 첨자도 대조했다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/StemOscillationSpectrum.lean) 범위는 스펙트럼 교차와 퇴화 조건, 중심 투영 및 이차항 크기, 첨자 반례이다.
- [수치·기호 검증 (SymPy)](../certificates/generic-differentiating-stem-cells-reveal-210513702/verify.py) 범위는 특성다항식, 억제함수 미분과 AND 기울기 차이다.

### 교차 억제의 영주파수에서 생기는 현상

대칭 OR 모형에서 기저 발현은 0, d,g,h>0이고 α,β>0이다. x(1+αxʰ)(1+βxʰ)=g/d의 좌변은 0에서 무한대까지 엄격히 증가한다. A=αxʰ, B=βxʰ로 쓰면 대각선 방향 고유값은 −d(1+G), 나머지 실수부는 d(G/2−1), 허수부의 절댓값은 √3 dh|A/(1+A)−B/(1+B)|/2이다. G=h(A/(1+A)+B/(1+B))이다. G는 0에서 2h까지 엄격히 증가하므로 h≤1에서는 교차가 없고 h>1에서는 단 하나다. 한 억제항이 0이면 임계 지수는 2가 되며 둘 다 0이면 진동 교차가 없다. 두 계수가 다르면 교차 속도가 양수이고 주파수는 0이 아니다. 원래 단일 억제식의 교차 주파수는 √3 d이다.

α=β에서 영주파수 조건은 (h−1)A=1이다. 야코비안은 모든 원소가 −d라서 영 고유공간은 합이 0인 평면이고 중복도는 2다. 이 지점에서는 보통의 호프 정리가 적용되지 않는다. 억제 인자 L(z)=1/(1+αzʰ)는 L′/L=−1/x, L″/L=(3−h)/x²이다. 편차 (u,v,w)의 합이 0일 때 첫 식의 이차항은 d[(3−h)(v²+w²)/2+vw]/x이다. 세 식의 평균을 빼면 중심다양체의 이차항은

    d(h−1)/(2x) · (u²−S/3, v²−S/3, w²−S/3),   S=u²+v²+w².

안정 방향의 그래프는 2차부터이고 그 선형 기여는 투영으로 사라진다. 괄호의 제곱 노름은 S²/6이다. 따라서 고차 나머지를 포함해 원점은 국소 고립 평형이다. 두 성분이 같은 불변 부분공간에서 중심선 (2s,−s,−s)에 제한하면 s′=d(h−1)s²/(2x)+O(s³)이다. 양의 작은 s가 빠져나가므로 임계점 자체는 불안정하다. 이 계산은 본문이 후속 분석으로 둔 퇴화점의 국소 판정이다. AND에서는 g₂−g₃에 비례하는 기울기 차가 생기므로 OR 공식을 그대로 옮길 수 없다.

### 첨자 대조

네 유전자 식의 첫 소실항 −d₁x₂는 자신의 농도가 0일 때도 음수가 될 수 있다. 예를 들어 x₂=x₃=x₄=1, 모든 결합계수 1, d₁=1, 첫 행의 일곱 생성률을 각각 1/7, 기저를 0으로 두면 생성은 1/8이다. −d₁x₁으로 고치면 각 좌표의 0 경계에서 도함수가 비음수가 된다. 다섯 유전자 식의 셋째와 넷째 분자에서 다음 이웃의 지수는 분모와 일치시키면 h₃₄,h₄₅이다. 2의 1승과 2승은 분모 5에서도 다르다. 동일 지수 3의 수치 설정에서는 이 차이가 사라진다. 저자가 실행한 코드의 오류까지 추론하지 않는다.

전역 주기 궤도의 종결과 대칭이 깨진 경우 및 고차원 분화 시나리오의 분류가 남는다.

<a id="SparseGroupResolvent"></a>

## 종양 치료 두 경로가 멈추는 정확한 시간 조건 · `optimal-control-problems-sparsity-phase-210409814`

[문제 분해 (로드맵)](../problems/optimal-control-problems-sparsity-phase-210409814.json) · [Optimal control problems with sparsity for phase field tumor growth models involving variational inequalities](https://arxiv.org/abs/2104.09814) · [원문](https://arxiv.org/src/2104.09814) · [OpenAlex 인용 21회](https://openalex.org/W4214747931)

C1–C4, gT2, varin1–varin2, u1sparsity, u2sparsity and projection in final theorem. Remark immediately after it asking whether every optimal control vanishes for sufficiently large kappa.

Obstacle problem, deep quench, adjoints, all time groups in both components, strictly straddling bounds for the time theorem, projection and zero threshold with equality, global vanishing at large time penalty for the obstacle system itself.

이중 장애물 종양 모형에서 시간 벌점이 충분히 크면 두 제어가 모두 사라지는가?

저자가 미결로 둔 질문에 상태 차이의 직접 추정으로 답했다. 유한 상계 이상이면 등호에서도 영 제어가 유일한 전역 최적점이다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/SparseGroupResolvent.lean) 범위는 확산항 양성, 시간 최댓값, 전역 유일성과 성분별 소멸 판정이다.
- [수치·기호 검증 (SymPy)](../certificates/optimal-control-problems-sparsity-phase-210409814/verify.py) 범위는 교차항과 추적 비용 차, 상자 및 등호 검사이다.

### 원문에서 열린 질문과 결론

마지막 시간 희소성 정리 직후의 주석은 이중 장애물 문제 자체에서 벌점이 충분히 커지면 최적 제어가 사라지는지 묻는다. 원문의 상자 조건, 즉 두 성분 모두 하한 < 0 < 상한을 쓴다. 결론은 **유한한 K가 존재하며 κ ≥ K이면 전역 최적 제어는 영 제어 하나뿐**이라는 것이다. 계수와 자료를 고정하고 κ만 바꾼다. 양의 하한을 강제한 상자에서는 영 제어가 불가능하다. 각 성분의 허용 구간에 0만 포함되어도 전역 소멸 증명은 그대로 작동한다.

### 장애물 항을 유지한 직접 추정

H는 공간 L², V는 H¹이다. 원문의 THM:WEAK로 상태가 유일하다. THM:DQ의 고정 제어 극한과 albound, calX에서 μ, σ의 공간·시간 본질적 상한과 φ의 시간 연속성을 얻는다. 이 상한은 상자 전체에 공통이며 제어 비용과 무관하다. 다음 계산에는 기준인 영 제어의 상한만 있어도 충분하다. 장애물 때문에 |φ| ≤ 1이다.

제어 u와 0에 해당하는 상태의 차이를 m,y,z, 장애물 부분미분의 차이를 ξ라 쓰고 w=αm+y, L=1+1/α+χ²로 둔다. 첫째, 둘째, 셋째 차분식에 각각 w,Ly,z를 곱해 공간 적분한다. 경계항은 0이고 ξy ≥ 0이다. 에너지는 E=‖w‖²+βL‖y‖²+‖z‖²이다. 각 공간 방향에서 X=∂w,Y=∂y,Z=∂z로 쓰면 확산 기여는

    (X²−XY)/α + Z²−χYZ + L Y²
    = ((X−Y/2)²+3Y²/4)/α + (Z−χY/2)²+3χ²Y²/4+Y² ≥ 0.

반응 차이는 P(φᵤ)(z−χy−m) + [P(φᵤ)−P(φ₀)](σ₀+χ(1−φ₀)−μ₀)이다. 아래첨자 0은 영 제어 상태다. 따라서 그 H 노름은 C√E 이하이다. F₂′의 차이와 m+χz도 같다. 제어는 −h(φᵤ)u₁과 u₂로만 등장한다. 코시 부등식으로 f=‖u₁‖+‖u₂‖, H₀=max(1,‖h‖∞)에 대해

    E′ ≤ C E + 2 H₀ f √E,     E(0)=0,    C ≥ 0.

시간에 대한 절대연속성은 원문의 상태 공간 또는 V,V* 쌍대 에너지 공식에서 따른다. Y(t)=exp(−Ct/2)√E(t)의 최댓값을 M이라 두면 적분인자로 Y(t)² ≤ 2 H₀ M ∫₀ᵀ f. 최댓점에 적용하면 M=0인 경우까지 M ≤ 2 H₀ g(u). 따라서 sup ‖y‖ ≤ D g(u), D=2 H₀ exp(CT/2)/√(βL)이다. 이 단계에 제어의 시간 L² 노름을 쓰면 짧은 구간에 집중된 제어를 처리할 수 없다.

추적 비용만 J라 쓰자. 제곱차 공식과 |φ| ≤ 1로 |J(u)−J(0)| ≤ K g(u)를 얻는다. 한 가능한 값은

    K = D [ b₁ (T√|Ω| + √T ‖φ̂_Q‖₂) + b₂ (√|Ω| + ‖φ̂_Ω‖₂) ].

따라서 총비용 차이는 (κ−K)g(u)+b₀‖u‖²/2 이상이다. b₀>0이므로 κ=K에서도 비영 제어에 대해 엄격하다. 이는 상계이며 최소 임계값으로 주장하지 않는다. 같은 차분식을 u,v 사이에 쓰면 제어항에 ‖v₁‖∞ Lip(h)‖y‖만 추가된다. 공통 상한을 쓰면 더 큰 공통 K로 v=(1−ε)u 방향의 비용 감소도 얻는다. 이 경우 비영 국소 최소점도 없다.

### 기존 필요조건의 역할

존재성과 필요조건에는 원문 THM:DQ, THM:APPROX, THM:ADJ:LIMIT의 상태 수렴, 근사 최적쌍 및 수반 변수 존재 결과를 보조정리로 사용한다. 이 결과는 위의 κ에 무관한 수반 변수 추정을 전제하지 않는다. 구체적으로 상자는 약별 콤팩트하고 g는 볼록 연속이라 약하반연속이다. 로그 근사 최소점과 고정 경쟁자에 THM:DQ를 적용하면 극한 최소점이 존재한다. 임의의 주어진 최소점에는 그 점까지의 L² 거리 제곱의 절반을 추가하여 같은 비교로 거리 0의 강수렴을 얻는다. 강수렴하는 제어와 약수렴하는 부분기울기의 곱을 극한에 보내면 추가 항이 사라지고 원문의 변분부등식이 남는다.

d₁=−h(φ)p, d₂=r이다. 상자에서 한 성분씩 임의의 가측 시간 집합에 국소화하면 거의 모든 시간에 공간별 선형 변분부등식을 얻는다. L²의 가산 조밀 집합을 상자에 잘라 공통 영집합을 취할 수 있다. 제어가 0이면 양방향의 유계 시험함수를 작게 배율 조정하여 dᵢ+κλᵢ=0이므로 ‖dᵢ‖ ≤ κ이다. 반대로 n=‖uᵢ‖>0이면 λᵢ=uᵢ/n이고 영 경쟁자에 의해 b₀n²+κn ≤ ‖dᵢ‖n이다. 따라서 등호에서도 n=0이다. 고정 λ에 대해서는 −(dᵢ+κλᵢ)/b₀를 각 상자에 사영한다. 이로써 두 성분과 κ=0도 포함한다. κ가 증가할 때마다 지지집합이 포함관계를 이룬다는 별도 추측은 여기서 사용하지 않는다.

<a id="TumorTerminalClock"></a>

## 종양 치료 기간과 제어를 동시에 고르는 조건 · `penalisation-long-treatment-time-optimal-190603460`

[문제 분해 (로드맵)](../problems/penalisation-long-treatment-time-optimal-190603460.json) · [Penalisation of Long Treatment Time and Optimal Control of a Tumour Growth Model of Cahn-Hilliard](https://arxiv.org/abs/1906.03460) · [원문](https://arxiv.org/src/1906.03460) · [OpenAlex 인용 18회](https://openalex.org/W3026739553)

costfunct, DJ_tau, DJ_optim, DJ_optim_espl, ICEQAgg and final_foc_simply.

Full time-dependent state and adjoint, optimal pair, terminal terms, all target times and both endpoints, zero and positive control and time weights, compatibility, full-time effort, necessity versus sufficiency.

치료 시간과 제어를 동시에 선택할 때 최적쌍과 그 필요조건은 무엇인가?

기존 결과를 재검증했다. 종단 비용과 전 구간 제어 비용의 범위를 분리했다. 별도 정칙성 주장에는 초기 경계 호환성이 필요하다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/TumorTerminalClock.lean) 범위는 양 끝과 내부의 동치, 양의 시간 가중치, 수반 합산, 비호환 초기값과 보정 모드 추정이다.
- [수치·기호 검증 (SymPy)](../certificates/penalisation-long-treatment-time-optimal-190603460/verify.py) 범위는 종단 미분, 선형화와 수반의 계수, 경계 반례이다.

### 존재성과 미분에 필요한 자료를 구별한다

이 항목은 원문에 이미 있는 최적쌍 존재와 일차 필요조건의 독립 재검증이다. 영역, 무유속 조건, 초기 분리, F 및 P와 초기 자료는 ab–dtphzeroinH, 제어는 고정 구간 [0,T]의 가측 상자, τ는 [0,T], 비용은 costfunct 그대로다. H=L²(Ω), V=H¹(Ω), W=H²의 동차 노이만 부분공간이다. 원문의 선행 상태 정리 THM_Wp_state_system, 선형 해 정리 THM_Wp_linear 및 THM_Frechet_space의 제어 미분을 보조정리로 사용한다. 이 결과들에 최적쌍의 존재나 시간 미분은 들어 있지 않다.

제어의 최소화열은 약한 L² 부분열을 가지며 닫힌 볼록 상자 안에 극한이 있다. 시간도 부분열로 수렴한다. 상태 정리의 공통 추정으로 φ는 L∞W와 H¹V에, μ와 σ는 L∞V와 H¹H, L²W에 유계다. 공간의 콤팩트 매장과 시간 등연속성으로 세 성분 모두 C([0,T];H)에서 강수렴한다. 분리 구간에서 F′, P가 립시츠이고 P가 유계이므로 약형의 곱 항은 강·약 극한으로 넘어간다. 유일성으로 극한이 해당 제어의 상태다. 움직이는 종단값도 H에서 수렴한다. 적분 상한의 지시함수는 거의 어디서나 수렴하고 추적 제곱 오차는 L¹에서 강수렴한다. 나머지 전 구간 제어 비용은 약하반연속이다. 따라서 최소값이 달성된다.

미분에는 targets_reg와 dtphzeroinV를 추가한다. y=φ′에 대해 βy′−Δy=μ′−F″(φ)y, y(0)∈V이다. 우변은 L²H이므로 노이만 열방정식으로 y∈C([0,T];V)∩H¹H이다. 따라서 τ의 양 끝에서 한쪽 미분을 포함하여

    D = b₁‖φ−φ_Q‖²/2 + ⟨b₂(φ−φ_Ω)+b₄/2, y⟩
        + b₃‖σ−σ_Q‖²/2 + b₅ + b₆(τ−τ*)

이다. 모든 항은 τ에서 평가한다. 전 구간 제어 비용에는 시간 미분 항이 없다. D(s−τ)≥0을 모든 s∈[0,T]에 요구하는 것은 왼쪽 끝에서 D≥0, 내부 D=0, 오른쪽 끝 D≤0과 동치다. Λ=D−b₆(τ−τ*)라 하면 b₆>0에서 각각 Λ≥b₆τ*, τ=τ*−Λ/b₆, Λ≤b₆(τ*−T)이다. b₆=0에서는 D 자체를 쓴다.

### 수반 소거와 퇴화 경계

τ>0일 때 시간을 뒤집고 EQAggprima–terza의 순서대로 q,p,r을 쓴다. p,r의 열방정식 우변은 q와 p,r의 유계 계수 선형결합 및 추적 오차다. 첫 식에서 p′를 소거하거나 p′를 우변에 두고 q에 대한 에너지 추정을 한다. 구체적으로 p,r을 각각 시간 도함수와 자체로 시험해 H¹H 및 L∞V 에너지 미분을 얻고 q를 자체로 시험한다. q 식의 p′q는 ε‖p′‖²+Cε‖q‖²로 흡수한다. P′(σ−μ)(r−p)q는 σ−μ∈L∞L⁶, p,r∈V⊂L³에 의해 C(‖p‖²_V+‖r‖²_V+‖q‖²)로 제어된다. 노이만 고유함수 갈레르킨 근사에 그론월 부등식을 적용하고 약한 극한을 취하면 p,r∈H¹H∩L²W, q∈L²V∩H¹V*를 얻는다. 차이에 같은 추정을 적용하면 유일하다. 종단 자료는 p=r=0, βq=b₂(φ−φ_Ω)+b₄/2∈H다.

선형화 세 식을 p,q,r로 시험한다. 변분을 η,θ,ρ라 하면 종단 쌍은 αpη+(p+βq)θ+rρ이고 초기 변분은 0이다. 공간 경계항이 사라지고 각 내부 계수는 수반 세 식이다. 따라서 상태로부터 오는 비용 변분은 ∫₀^τ⟨r,v−u⟩이다. Lean의 합산에서 A+B는 첫 식의 시간·확산 항, D+E는 그 반응항이다. V+D−X는 둘째 식의 잔차, W+E−H는 셋째 식의 잔차로 묶고, 반응항 분할은 D=0으로 선택해도 된다. K,U는 내부·종단 추적 변분이다. 구체 계수는 인증서가 따로 대조한다.

r을 τ 뒤로 0 확장하면 전 구간에서 ⟨r̃+b₀u,v−u⟩≥0이다. 가측 부분집합에 국소화해 b₀>0이면 −r̃/b₀를 상자에 사영한다. b₀=0이면 r̃ 부호가 양·음일 때 하한·상한이고 0이면 일차 조건이 자유다. τ=0에서는 상태 변분이 처음부터 0이고 r̃=0이라 같은 공식이다. 상하한이 같으면 그 값으로 고정한다. 원문에서 subspace라 부른 집합은 닫힌 볼록집합이다. [1,2]의 영 사영은 1이다. 이 조건은 충분조건을 주장하지 않는다.

### 별도 정칙성 오식

PROP_timeregdue의 μ₀∈H³만으로는 추가 결론 C([0,T];H²)를 얻지 못한다. 단위 공에서 μ₀=|x|², φ₀=σ₀=0, α=β=1, P=0, F=s²/2, 영 제어와 매끄러운 영 목표를 쓰면 dtphzeroinV도 만족한다. 양의 정칙 시각에는 ∫Δμ=0인데 초기값은 6|Ω|이다. H² 연속이면 이 연속 선형 범함수도 연속이므로 모순이다. μ₀∈H³∩W를 요구하면 초기 μ′가 V에 속한다. 첫 식의 시간 미분에서 P′y(σ−μ)+P(σ′−μ′)−y′∈L²H이므로 열방정식 추정으로 μ′∈H¹H∩C([0,T];V)이고 원래 식의 타원 정칙성으로 μ∈C([0,T];H²)다. 위 최적쌍 및 필요조건은 이 추가 정칙성에 의존하지 않는다.
