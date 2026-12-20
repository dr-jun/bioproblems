# Track B · 26 · 원논문 수식과 해결 범위

공개 질문과 수학 명제의 원문은 각 JSON에 그대로 두었다. 아래의 해석적 논증은 별도로 작성했으며 Lean과 SymPy의 검증 범위는 항목별로 명시했다. 원논문의 수학적 주장을 독립적으로 재검토한 결과다. 임상 처방이나 저자가 남긴 미해결 추측의 최초 해결을 주장하지 않는다.

## 종양 영양분을 조절하는 공간별 최적 제어 · `optimal-distributed-control-diffuse-interface-160104567`

[Optimal distributed control of a diffuse interface model of tumor growth](https://arxiv.org/abs/1601.04567) · [원문](https://arxiv.org/src/1601.04567) · [OpenAlex 인용 106회](https://openalex.org/W2394139940)

cost, Uad, ss1–ss5, H1–H6, Theorems 4.1–4.3, Remark 5.

Fixed T, δ=1 as in analysis, Neumann boundary, all allowed weights including zero and measurable spatial boxes including ties. Establish existence and first-order characterization, including the adjoint and degenerate weights.

원문 가정 아래 모든 허용 초기값에서 강한 상태를 갖는 공간별 최적 제어가 존재하고 수반식으로 특징지어지는가?

초기 경계 조건이 빠져서 강한 상태 자체가 존재하지 않는 허용 자료를 구성했다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/NutrientBox.lean) 범위는 약극한의 유량 모순, 호환 예, 가중치 0과 양수인 사영 부등식이다.
- [수치·기호 검증 (SymPy)](../certificates/optimal-distributed-control-diffuse-interface-160104567/verify.py) 범위는 구의 경계 유량, 반응항 전치와 사영이다.

### 강한 상태를 요구하는 원문 문제의 반례

원문에서 잘린 서지 문장을 명제로 새로 만들지 않고 (CP)의 상태 공간을 정리 2.1과 정리 4.1의 증명에서 쓰인 상태 연산자 S로 고정했다. 3차원 단위 공에서 T=1, P=1, F₀(s)=s²/2, F₁=0, σ₀=0, φ₀(x)=|x|², 제어 하한과 상한 및 두 목표는 0, 세 비용 가중치는 1로 둔다. H1부터 H6까지 만족한다. 특히 H3은 H³만 요구한다. H5에서 ρ=2, α₃=α₄=1/2, α₅=α₆=1로 충분하고 H6은 열린 단위 공을 쓰면 된다.

정리 2.1의 강한 해가 있다면 H¹(시간, H¹)에서 초기값으로 강하게 수렴한다. 노이만 조건과 균일 H³ 상한을 동시에 만족하는 양의 시간들을 0으로 보내면 부분열은 H²에서 약수렴하고 그 극한은 φ₀이다. H² 위 연속선형함수 f(v)=∫Ω Δv는 발산 정리에 의해 각 항에서 0이지만 초기값에서는 6|Ω|이다. 이는 불가능하다. 따라서 해당 강한 상태를 갖는 실현 가능한 쌍 자체가 없다. Lean의 solution_no_flux_limit는 이 마지막 약극한 모순을 다루며 함수공간의 콤팩트성, 발산 정리와의 연결은 이 문단의 논증이다. 더 약한 상태공간에서의 해는 배제하지 않는다.

### 보정과 경계

H3에 ∂ₙφ₀=0을 추가해야 이 장애가 사라진다. 예컨대 |x|²−|x|⁴/2는 경계 조건을 만족한다. 더 직접적으로 같은 자료에서 φ₀=0으로 바꾸면 영 상태와 영 제어가 잔차와 비용을 모두 0으로 만든다. 모든 비용 항이 음이 아니므로 전역 최적이다. 이 보정 예시로 일반 강해 정리까지 증명했다고 간주하지 않는다.

정리 4.3의 수반 부등식이 성립하는 경우 임의의 가측 집합에서만 상하한으로 교체하면 점별 부등식이 나온다. 역은 적분이다. βᵤ>0이면 −r/βᵤ를 구간에 사영한다. βᵤ=0이면 r이 양수일 때 하한, 음수일 때 상한, 0이면 전 구간이다. 양 끝이 일치해도 성립한다. 이 필요조건은 비선형 제어 문제의 충분조건으로 사용하지 않았다. 상태 연산자가 처음부터 존재하지 않는 자료로 보편 주장을 반박했으므로 수반계의 별도 일반 존재 정리는 반례에 필요하지 않다.

## 치료 종료 시각을 함께 고르는 종양 모형 · `long-time-dynamics-optimal-control-190107500`

[Long-time Dynamics and Optimal Control of a Diffuse Interface Model for Tumor Growth](https://arxiv.org/abs/1901.07500) · [원문](https://arxiv.org/src/1901.07500) · [OpenAlex 인용 55회](https://openalex.org/W2913832872)

p1–ini, cost:i, Uad:i, P1/P2, F1, U1/U2, C1–C3, longtime, thm:minimizer, difft, necess1.

Both long-time dynamics and optimal control. Original open and half-open times versus closed theorem domain, time-varying nutrient targets, all cost weights, initial and final derivatives.

장기 수렴과 명시한 전 시간대 감쇠 추정, 치료 종료 시각과 제어의 최적화가 모두 명시된 조건에서 성립하는가?

초기 시각 근방에서 화학 퍼텐셜의 균일 감쇠 상계가 불가능하다. 종료 시각 구간에 따라서도 최소값 달성 여부가 바뀐다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/TreatmentTime.lean) 범위는 경계 시험함수의 상계 모순, 시간 구간과 미분의 좌우 차이, 에너지와 조건부 최소점이다.
- [수치·기호 검증 (SymPy)](../certificates/long-time-dynamics-optimal-control-190107500/verify.py) 범위는 방사형 적분, 교환항과 시간 차분이다.

### 장기 추정의 원래 시간 범위

수렴 정리의 마지막 줄은 μ의 L² 오차에 대해 **모든 t≥0**에서 유한 상수를 요구한다. 3차원 단위 공, P=1, F(s)=s²/2, u=0, σ₀=0, φ₀=|x|²는 P1, P2, F1, F2, U2와 초기 공간을 만족한다. 장기 명제에는 초기 노이만 호환 조건이 없다. 마지막 추정이 맞으면 양의 시각에서 μ가 0 근방까지 L² 유계여야 한다. φ도 초기 L² 약연속성으로 유계다. 따라서 −Δφ=μ−φ 역시 L² 유계다.

0으로 가는 좋은 시각의 부분열에서 μ−φ의 약극한을 w라 하자. φ의 H¹ 유계성과 초기 추적으로 모든 매끄러운 v에 대해 ∫wv=∫∇φ₀·∇v다. 그린 항등식에 의해 ∫(w+6)v=2∫∂Ω v. v=|x|²ⁿ을 대입하면 구면적 S로 나눈 우변은 2이고, 좌변 제곱은 M²/(4n+3) 이하이다. 여기서 M=‖w+6‖₂/√S. 충분히 큰 n에서 모순이다. Lean은 이 상계와 2의 양립 불가능성을, SymPy는 반지름 적분을 검사했다. 약극한과 그린 항등식은 별도 해석이다. 초기층을 제외한 양의 시각 이후의 감쇠나 극한 존재를 반박하는 예는 아니다.

### 종료 시각과 보정

같은 P,F에 영 초기값과 영 제어만 허용하고 목표도 0으로 둔다. 유일한 상태는 영이며 β_T=1만 남기면 J=τ이다. 도입부 (0,T)와 바로 아래 설명의 (0,T]에서는 τ/2가 항상 더 낫다. 정리의 [0,T]에서는 0에서 달성된다. 정리의 닫힌 구간 존재 주장 자체에는 이 반례가 적용되지 않는다. 일반적으로 콤팩트한 허용 집합에서 연속인 비용에는 최소점이 있다. 매끄러울 때 끝점에서 필요한 시간 미분 부호는 왼쪽 끝에서 비음수, 오른쪽 끝에서 비양수다.

C2의 σ_Ω를 시간 불변으로 해석할 때와 도입부의 시간별 σ_Q는 구별해야 한다. 후자를 L²(Q)로 허용할 때 T=2, 영 상태, α_Q=2/|Ω|만 양수이고 σ_Q=1_{t>1}이면 J=max(0,τ−1)이다. 좌우 미분이 달라 φ_Q의 매끄러움만으로는 부족하다. 이 항은 σ_Q의 L²(Ω) 값 연속성을 더하면 적분의 기본정리로 미분된다. 전체 원문에서 무조건 성립하지 않는 추정과 시간 범위를 각각 구별했다.

## 두 치료를 중단하는 시점과 위치의 조건 · `sparse-optimal-control-phase-field-200502784`

[Sparse optimal control of a phase field system with singular potentials arising in the modeling of tumor growth](https://arxiv.org/abs/2005.02784) · [원문](https://arxiv.org/src/2005.02784) · [OpenAlex 인용 21회](https://openalex.org/W3023814239)

CP, ss1–ss5, F1–F4, A1–A6, gT, varin1–2, u1sparsity–u2sparsity, generalbound1–2 and spatial/full sparsity.

Two bounded controls, ν,κ positive, general convex penalty and the three sparsity choices, both signs, zero-admitting boxes with interior zero for equivalences, endpoint ties, existence and first-order conditions and uniform thresholds.

주어진 두 제어가 존재하며 언제 어느 위치에서 0이 되는가? 일반 비용과 세 가지 희소 비용의 조건은 어떻게 다른가?

두 제어가 0이 되는 문턱을 확인하고 부분기울기 자체와 최적성 승수의 유일성을 구분했다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/SparseTreatment.lean) 범위는 노름 상계와 영점, 두 부분기울기, 승수 유일성, 한쪽 경계 반례이다.
- [수치·기호 검증 (SymPy)](../certificates/sparse-optimal-control-phase-field-200502784/verify.py) 범위는 변분 부호와 곡률, 결합 노름과 분리 노름이다.

### 두 제어의 문턱과 최적성

상태식에서 두 입력 변분은 −h(φ)k₁, +k₂이다. 원문의 상태 미분 및 수반 해 존재 결과를 전제로 쌍대화하면 비용의 선형항은 d₁=−ψ₁h(φ), d₂=ψ₃이다. 직접비용까지 포함하면 방향 v−u에서 ⟨d+νu,v−u⟩+κ(g(v)−g(u))≥0이다. 이는 선분을 따라 국소 최소 조건과 볼록성을 사용한 결과다. 두 성분의 노름을 더하는 경우에는 별개로 적용한다. 벡터 노름 자체로 묶으면 (3,4)의 길이는 5이므로 κ=4에서 서로 다른 결과가 난다.

시간별 공간 L², 위치별 시간 L² 또는 점별 절댓값을 각각 그룹 노름으로 쓴다. 각 그룹에서 0이 양쪽 상한과 하한 사이에 엄격히 있으면 u=0과 ‖d‖≤κ가 동치다. 충분성은 v=0과 코시 부등식으로 ν‖u‖²≤0을 얻는다. 필요성은 0에서 ±εw를 시험하고 ε를 0으로 보내 얻는다. 가변 경계라면 상하 여유가 1/n 이상인 집합에 제한한 유계 w부터 시작해 절단과 조밀성으로 전 공간에 확장한다. 시간 또는 위치 변수의 임의 가측 부분에서만 바꾸어 각 그룹으로 국소화한다. 등호도 0에 포함한다. 한쪽 경계가 0인 경우 d=5, κ=1, ν=2에서 양의 입력은 모두 비용을 올리므로 역방향이 깨진다. 경계가 같은 경우는 입력이 이미 고정된다.

### 오식과 보정

마지막 절의 ‘부분미분 집합이 한 원소’라는 문구는 그대로는 틀린다. β₁=β₂=0, ν=κ=1, 상자 [−1,1]², g는 성분별 절댓값 적분을 취하면 영 제어가 유일한 최적해다. 상태 자료는 초기값 0, F=s²/2, h=1, α=β=χ=1, 기타 비음수 계수 0으로 잡을 수 있다. 0에서 상수 0과 1은 모두 절댓값의 부분기울기다. 유일한 것은 최적성 부등식을 함께 만족하는 승수이다. 영점에서는 λ=−d/κ, 양수와 음수에서는 각각 1과 −1로 고정된다. 따라서 λ는 −d/κ를 [−1,1]에 사영한 값이다.

### 남은 범위

일반 L∞ 볼록 비용에 대해 L² 연속성을 자동으로 부여하지 않았다. 예컨대 U=(u₁,u₂)에 대해 g(U)=‖1−u₁‖∞로 정하면 L² 연속성을 기대할 수 없다. 제3절의 세 구체적 비용과 서론의 일반 비용은 범위가 다르다. 실제 편미분방정식의 해와 수반계에 관한 균일 추정은 여기서 독립적으로 닫지 않았다.

일반 볼록 비용에서의 존재와 수반계, 전 시간에 공통인 문턱의 균일 추정이 남았다.

## 전이 위험 모형에서 방사선 분할 순서와 횟수 · `minimizing-metastatic-risk-radiotherapy-fracti-13127337`

[Minimizing Metastatic Risk in Radiotherapy Fractionation Schedules](https://arxiv.org/abs/1312.7337) · [원문](https://arxiv.org/src/1312.7337) · [OpenAlex 인용 8회](https://openalex.org/W1958553200)

LinearQuadraticExp, LinearQuadraticExp1, BED, opt, two-state forward recursion and sensitivity discussion.

Positive parameters, 0<ξ≤1, N≥1, all nonnegative fractions satisfying multiple organ caps, times during and after treatment, incubation and switch, low α/β regime, numerical grid and exact objective. Distinguish actual prevention.

인쇄된 동적 계획법으로 원래 위험 목적의 최적 분할을 얻는가? 낮은 종양 α/β에서는 적은 횟수의 분할이 최적인가?

투여 전후를 바꾼 재귀식이 전역 최적해와 다른 순위를 내는 예를 보였다. 낮은 비율에서는 단일 분할의 최적성을 별도로 증명했다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/MetastaticSchedule.lean) 범위는 장기별 제약과 모든 접두 구간 부등식, 교환, 누적 상태와 순위 조건이다.
- [수치·기호 검증 (SymPy)](../certificates/minimizing-metastatic-risk-radiotherapy-fracti-13127337/verify.py) 범위는 두 일정의 실현 가능성 및 엄밀한 정수 거듭제곱 비교이다.

### 원래 목적과 인쇄된 재귀식

치료 중 t일의 비용은 투여 직전의 누적 상태에서 평가한다. 인쇄된 전진 재귀식은 당일분까지 더한다. 이 차이는 해의 순서를 바꾼다. 무차원 수학 예로 N=T=2, Tₖ≥2, ξ=X₀=γ=A=1, 장기 상한 2, α=10 log 2, β=log 2를 쓴다. A는 정상 조직 비율이다. 두 후보 (1,0)과 (0.99,0.029)는 모두 허용된다. k(x)=10x+x²로 두면 원목적은 1+2^(−k(d₁))이므로 첫 후보가 전역 최적이며 첫날에 상한을 소진한다. 반면 인쇄 재귀에서 첫 후보는 2·2⁻¹¹이다. 둘째 후보의 값을 2⁻¹¹로 나누면 2^u+2^(−v)다. u=11−k(0.99)<0.12, v=k(0.029)−u>0.17이므로 1.1+0.9보다 작다. 정수 거듭제곱을 이용한 엄밀한 비교는 인증서에 있다. 이 반례는 논문의 실제 계산 프로그램이 같은 실수를 했다는 뜻이 아니다.

### 보정 및 저비율 정리

U,V는 각각 누적량과 제곱합이다. 초기 비용은 (0,0)에서 0, 나머지는 무한대로 둔다. 각 허용 상태의 전임자 (U−d,V−d²)에 **전임자의** 지수 비용을 더해 d≥0에 대해 최소화한다. 마지막 상태에는 한 번만 사후 적분을 더한다. 마지막 날을 떼어내는 귀납법으로 모든 유한 경로의 최소값과 일치한다. 양의 정상조직 계수와 유한 상한 하나만 있어도 허용 집합은 닫히고 유계다. 두 성장 가지의 정상적인 접합 조건 X₀≤C≤K에서 적분은 누적 살상량에 연속이고 비증가다. 살상량이 크면 지수 가지의 값이 작고 전환 시간이 늦어진다. 한 경로만 전환한 구간에서는 C가 두 값을 가른다. 전환 뒤에는 Gompertz 식의 단조성이 순서를 보존한다. 투여량 격자는 아래로 내림하면 실현 가능성이 보존되어 균등연속성으로 세분할 때 최적값이 수렴한다. 고정된 상태 격자에서 정확도가 보장되지는 않는다.

모든 장기의 단일 허용량 중 최소를 D라 하자. 모든 장기에서 αγᵢ≤βAᵢ라면 첫날 D를 쓰는 경로는 모든 비어 있지 않은 접두 구간의 살상량을 최대화한다. U≤D이면 V≤U²로 충분하다. U≥D이면 D에서 포화하는 장기 하나에 대해 γ[kill(D)−αU−βV]=βA[load(D)−γU−γ²V/A]/γ+(βA−αγ)(U−D)≥0이다. 따라서 모든 0<ξ≤1에서 앞선 해가 최적이다. N=1이고 T=N이면 전부 동률이다. 큰 비율에서도 인접 역전은 앞의 큰 항으로 교환하면 중간 비용만 엄격히 감소한다. 이는 원목적에 관한 결과이며 실제 전이 예방을 보증하지 않는다.

## 주기적 면역치료의 무종양 안정 문턱 · `periodically-pulsed-immunotherapy-mathematic-15520172906282`

[Periodically Pulsed Immunotherapy in a Mathematical Model of Tumor, CD4 + T Cells, and Antitumor Cytokine Interactions](https://doi.org/10.1155/2017/2906282) · [원문](https://pmc-oa-opendata.s3.amazonaws.com/PMC5700558.1/PMC5700558.1.xml) · [NIH iCite 인용 6회](https://icite.od.nih.gov/api/pubs?pmids=29250133)

Equations (1)–(13), Theorems 1–4, Sections 3–4, including text after Theorem 3.

All positive rates and period, no treatment bifurcations including reduced versus full stability, single and dual pulses, threshold equality, local and global distinctions and individual variation.

무치료 분기와 개인차를 고려하면 어떤 주기 면역치료에서 무종양 상태가 안정한가?

축소 모형과 전체 모형의 안정성이 달라지는 예를 찾고 주기 투여의 잘못 적힌 문턱을 보정했다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/CytokinePulses.lean) 범위는 주기 고정점과 문턱 등호, 삼차식과 축소계 반례의 부호이다.
- [수치·기호 검증 (SymPy)](../certificates/periodically-pulsed-immunotherapy-mathematic-15520172906282/verify.py) 범위는 주기 적분, 전체 및 축소 야코비 행렬이다.

### 무치료와 주기 치료를 분리한 계산

x=K에서 면역세포의 침입률은 βK/(k+K)−a다. 내부점에서는 x=ka/(β−a)<K, z=r(1−x/K)(m+x)/δ, y=μz(b+x)/(αx)이다. 야코비 행렬의 행을 (A,0,−B), (C,0,0), (E,F,−μ)로 쓰면 특성식은 λ³+(μ−A)λ²+(BE−μA)λ+BCF이다. 세 계수가 양수이고 첫 두 계수의 곱이 상수항보다 클 때만 모두 음의 실수부를 갖는다. 축소계에서는 대각합 A−BE/μ와 양의 행렬식 BCF/μ만 검사한다. r=K=2, a=4, β=8, 기타 계수 1일 때 (1,4,2)에서 축소계는 안정이지만 전체 계수는 3/2,1,2라 불안정하다. 이는 정리 1 자체를 축소계 밖으로 확장할 수 없다는 뜻이다.

무종양 주기해에서 감쇠율 q인 성분의 투여 직후 값은 d/(1−e^(−qτ)), 직전은 이 값에 e^(−qτ)를 곱한 값이다. 구간은 [nτ,(n+1)τ)이다. 종양 변분은 나머지 두 변분에 의존하지 않아 한 주기 배수는 exp(rτ−δd₂/(mμ))이다. 나머지는 exp(−aτ), exp(−μτ)다. 첫 성분만 주기적으로 더하면 불안정하며, 두 번째만 또는 둘 다 더할 때 엄격한 안정 문턱은 정리 3과 4의 rτμm/δ이다. 정리 3 다음 본문의 rKτμm/α는 K=1, α=4, 나머지 1, d₂=1/2에서 불안정한 예를 안정으로 분류한다.

등호에서는 선형 배수가 1이다. d₁=0인 불변 주기 단면에서 x의 일차 기본해를 p, 주기 사이토카인을 z라 하면 p′/p=r−δz/m이다. 이차항 계수는 ∫p(δz/m²−r/K)=(r/m−r/K)∫p이다. m=K이면 이 항까지 사라진다. 병용 때는 y에 의한 z의 일차 반응 항이 추가되므로 이 단면 계산을 일반화하지 않았다.

병용과 퇴화 문턱에서의 비선형 안정성, 전역 동역학과 무치료 분기 전체가 남았다.

## 폐암 면역 모형에서 전역 안정 조건의 한계 · `mathematical-control-lung-cancer-il2-nalpone0299560`

[Mathematical modeling and control of lung cancer with IL2 cytokine and anti-PD-L1 inhibitor effects for low immune individuals](https://doi.org/10.1371/journal.pone.0299560) · [원문](https://pmc-oa-opendata.s3.amazonaws.com/PMC10939278.1/PMC10939278.1.xml) · [NIH iCite 인용 2회](https://icite.od.nih.gov/api/pubs?pmids=38483931)

Equations (2)–(3), D1, printed starred state, R0, Theorems 3.1–3.3 and 5.1.

Positive parameters and data. Test the stated R0>1 sufficient condition for globally stable endemic state in the five-component model, including fractional constant solutions, positivity, uniqueness, and the distinct roles of λ.

폐암 면역 모형에서 해의 양성·유계성·유일성과 R₀에 따른 전역 안정성이 성립하는가?

R₀가 1보다 커도 양의 평형이 없는 경우를 찾았다. 양의 평형이 있는 고전식과 분수식을 구분했다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/LungEndemicBranch.lean) 범위는 평형 부재 및 존재 구간, 초기 적합성, 누락된 항과 엔트로피 항등식이다.
- [수치·기호 검증 (SymPy)](../certificates/mathematical-control-lung-cancer-il2-nalpone0299560/verify.py) 범위는 다섯 잔차, 합계식과 양의 평형 예이다.

### 평형 존재와 안정의 구분

α=2, β=1/2, γ=ϕ=ρ=κ=a=d=1, λ=ω=1/2를 택한다. λ는 수송 계수이며 분수 연산자의 두 번째 지수로도 같은 값을 택할 수 있다. 식 (2)와 식 (3)에서 상수의 미분이 0인 경우 양의 평형은 T=1−C, D=C, I=Z=C/2, μ=C(1+C)를 만족한다. 따라서 존재의 필요충분조건은 0<μ<2이고 단조성으로 유일하다. μ=2이면 T=0이다. μ=4이면 R₀=4이지만 양의 평형이 없다. 따라서 R₀>1만으로 양의 전역 안정 평형을 보장할 수 없다. 이미 존재를 조건으로 거는 해석에는 이 예만으로 반박이 되지 않는다.

μ=21/16에서는 실제 양의 평형이 (1/4,3/4,3/4,3/8,3/8)이다. Z만 3/4로 바꾸면 Z 방정식 잔차는 −3/8이고 고전적 엔트로피 미분 중 해당 항은 −3/16이다. 정리 5.1 증명의 전개에서 이 항이 누락됐다. 식 (3)을 정의 1.1의 적분으로 읽고 0<ξ<1이며 적분 안 미분이 원점 근방에서 절대적분 가능하다면, 유계 커널의 짧은 구간 적분은 0으로 간다. 연속 초기값의 우변이 0이 아닌 위 예는 이 해 개념에서 양립하지 않는다. 분수 연산자에 고전 미분의 연쇄법칙을 가정하지 않았다.

### 고전 방정식에서의 보정

양의 평형 (u,v,w)이 있는 첫 세 성분에 x−x*−x*log(x/x*)를 더한 함수를 쓴다. 미분은 −αβ(T−u)²−(ω+λ+ρv)(D−w)²/D이다. 양의 초기값은 좌표면에서의 부호와 선형 적분인자로 양성을 보존한다. 부분준위 집합이 양의 영역 안에서 콤팩트하므로 해가 연장되고 다항식 우변의 국소 리프시츠 성질로 유일하다. 미분이 0인 최대 불변집합은 T=u, D=w, D′=0을 대입해 C=v가 되는 한 점이다. 불변성 원리로 수렴하고 뒤 두 선형식은 변분상수 공식으로 수렴한다. 이 논증은 식 (2)에 한정된다.

이미 존재하는 양의 평형에 관한 분수식의 안정성 및 해 개념별 양성·유계성·유일성 판정이 남았다.

## 관측되지 않은 전구세포의 분화 경로 추론 · `inferring-differentiation-dynamics-uno-20251209693214`

[Inferring Cell Differentiation Dynamics with Unobserved Progenitors](https://doi.org/10.64898/2025.12.09.693214) · [원문](https://pmc-oa-opendata.s3.amazonaws.com/PMC12712906.1/PMC12712906.1.xml) · [NIH iCite 인용 3회](https://icite.od.nih.gov/api/pubs?pmids=41427353)

Equations (1)–(7), Propositions 2.1–2.2, Corollary 2.1, TROUPE.

All allowed potency sets, rates, tree observations and positive regularization, vanishing of unobserved types, identifiability and recovery of differentiation map from finite data.

관측되지 않은 전구세포의 소멸과 유한 계통수에서 분화 지도의 추론을 어떻게 보장하는가?

기대값의 부등호와 정규화 부호를 바로잡고 유한 표본의 복원 한계를 보였다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/ProgenitorLikelihood.lean) 범위는 양의 벌점에서 최대점 부재, 기대값 감쇠와 두 단계 가중식이다.
- [수치·기호 검증 (SymPy)](../certificates/inferring-differentiation-dynamics-uno-20251209693214/verify.py) 범위는 행렬지수와 두 잎 관측의 우도, 두 노름의 증가이다.

### 전구세포 소멸

최상위 상태로 돌아오는 경로가 없으므로 그 기대 개체 수 m은 m′=(λ−α)m, m(0)=r을 만족한다. 명제 2.1의 엄격한 부등호는 등호로 바뀐다. 예를 들어 r=λ=t=1, α=2에서 양변은 e⁻¹이다. α=λ에서는 일정하고 α<λ에서는 증가한다. 일반 유한 분화 그래프는 능력 집합의 크기에 따라 아래로만 이동한다. 각 전구 상태 i에 대해 hᵢ=αᵢ−λᵢ>0이면 말단 가중치를 0으로 놓고 작은 집합부터 wᵢ=(1+Σⱼ≠ᵢ Qᵢⱼwⱼ)/hᵢ로 정한다. 전구 개체 수의 가중 기댓값 W는 W′=−Σmᵢ≤−W/max wᵢ를 만족한다. 따라서 명제 2.2가 성립한다. 전구 상태가 없으면 합은 0이다. Lean은 단일 상태와 두 단계 가중식, 일반 귀납은 이 문단의 논증이다.

### 관측과 최적화

두 말단 A,B 및 최상위 AB에서 각 말단으로 전이율 a>0, 공통 분열률 b>0을 둔다. 양 끝이 A,B인 두 잎 분화 나무에서 길이 t인 두 가지의 식 (1) 우도는 b exp(−2bt)(1−exp(−2at))²/4이다. 식 (7)은 최대화하면서 양의 γ에 노름을 더한다. 열합 노름은 2a, 원소별 합은 4a이므로 어느 관례에서도 상계가 없다. 실제로 임의의 허용 나무에 대해서도 우도가 음이 아니므로 이 행렬 방향만으로 충분하다. 부호를 빼면 고정된 분열률에서 우도가 유계인 경우 큰 전이율이 배제된다. 닫힌 유계 모수 상자와 유한 능력 집합에서는 연속성과 유한 열거로 최대값이 존재한다. 실제 소프트웨어의 부호는 조사 대상에 포함하지 않았다.

유한 자료에서 경로를 항상 정확히 복원할 수도 없다. 최상위 ABC에서 세 말단으로 직접 가는 모형과 추가로 AB를 거쳐 A,B로 가는 모형을 비교한다. 모든 존재하는 변에 양의 전이율을 준다. 두 모형에서 모든 내부 조상은 ABC로 남고 각 잎 가지에서 한 번 직접 분화하는 사건의 밀도가 양수이다. 같은 양의 가지 길이 구간에서 관측분포가 겹치므로 유한 표본에 오류가 전혀 없는 선택 규칙은 없다. 이것은 모든 관측분포가 같다는 주장과 구분된다.

일반 관측분포에서 분화 지도와 전이율의 식별 가능성 분류가 남았다.
