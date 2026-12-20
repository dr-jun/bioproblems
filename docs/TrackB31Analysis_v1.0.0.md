# Track B · 31 · 원논문 수식과 해결 범위

원래 공개 질문과 명제는 JSON에 보존했다. 각 항목에서 형식증명과 계산이 다루는 범위를 구분했다. 아래 본문은 별도의 수학 논증이다. 판정은 두 기계 검증과 본문을 함께 사용한다. 논문의 생물학적 해석과 임상 효과를 새로 검증한 것은 아니다. 인용 수는 2026년 12월 20일 NIH iCite 및 OpenAlex 조회값이다.

<a id="StromalComplexBalance"></a>

## 유방암과 주변 조직의 신호 결합 · `hybrid-model-tumor-stromal-s1153801297870`

[문제 분해 (로드맵)](../problems/hybrid-model-tumor-stromal-s1153801297870.json) · [A hybrid model of tumor-stromal interactions in breast cancer](https://doi.org/10.1007/s11538-012-9787-0) · [원문](https://pmc-oa-opendata.s3.amazonaws.com/PMC6421845.1/PMC6421845.1.xml) · [NIH iCite 인용 45회](https://icite.od.nih.gov/api/pubs?pmids=23292359)

Reactions (1)–(4), kinetic equations (5)–(14), conservation laws, steady reduction and tissue equations (15)–(24).

Original free and bound pools, ligand and receptor totals including zero input, transcription, mechanical cell motility, tissue fields and invasion.

주변 조직이 보내는 두 신호는 유방암 세포 내부의 결합과 침윤에 어떻게 영향을 주는가?

중복 미분식을 보정하고 입력이 0인 경우를 포함해 세포 내부 평형이 유일함을 보였다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/StromalComplexBalance.lean) 범위는 서로 충돌하는 도함수, 보정 후 총량 보존, 결합량 유일성이다.
- [수치·기호 검증 (SymPy)](../certificates/hybrid-model-tumor-stromal-s1153801297870/verify.py) 범위는 두 단백질 총량과 포화식, 결합 야코비안 및 민감도이다.

반응 (3)에 따른 두 결합량을 B₀, B₁, 자유 단백질을 S, 인산화형을 P라 하자. (13)은 (14)와 같은 B₁을 미분하면서 해리에는 B₀을 쓴다. B₀=0, B₁=1, P=0, 해리율 1에서 도함수 0과 −1이 동시에 요구된다. 질량 작용식과 맞게 (13)을 B₀′=k₊A* S−k₋B₀로 고치고 (14)는 B₁′=k₊A* P−k₋B₁로 둔다. 그러면 두 단백질 총량은 정확히 보존된다. 중간 평형식에서 빠진 등호도 이 반응으로 정해진다.

**보정한 세포 내부 평형의 존재와 유일성.** 양의 반응 상수, 비음수 유한 입력과 총량을 둔다. 수용체 복합체는 각각 U=Ω₁TR₁⁰S/(1+K₁T+Ω₁TS), V=Ω₂ER₂⁰A/(1+K₂E+Ω₂EA)이다. P=Ω₄U, A*=Ω₃V이다. 총 결합량 z를 고정하면 S+(1+Ω₄)U=S₀−z와 A+(1+Ω₃)V=A₀−z는 각각 0에서 출발하는 연속인 엄격 증가 함수의 역으로 유일하게 풀린다. z가 0부터 min(S₀,A₀)까지 증가하면 두 해는 감소한다. 따라서 K_B Ω₃ V(S+Ω₄U)−z는 엄격히 감소하며 왼쪽에서 비음수, 오른쪽에서 비양수다. 양 끝이 일치하는 경우도 해는 z=0이다. 나머지 성분은 대입으로 유일하다. T=0 또는 E=0일 때 해당 복합체가 0이므로 입력으로 나누지 않는다.

E가 증가하면 V의 계수 Ω₂ER₂⁰/(1+K₂E)가 증가한다. 같은 z에서는 A+(1+Ω₃)V가 고정이므로 A가 줄고 V는 증가한다. 따라서 평형 z는 감소하지 않고 자유 S와 P는 증가하지 않는다. 모든 총량과 T가 양수이고 E를 엄격히 올리면 두 자유 성분은 엄격히 줄어든다. 이 결론을 조직 침윤 속도에 그대로 옮길 수는 없다.

비정상 입력과 조직역학을 결합한 침윤 예측 검증이 남는다.

<a id="TumorTraceCompatibility"></a>

## 종양 경계의 영양 조건과 성장률 · `fully-coupled-space-time-6jcma201703021`

[문제 분해 (로드맵)](../problems/fully-coupled-space-time-6jcma201703021.json) · [A fully coupled space-time multiscale modeling framework for predicting tumor growth](https://doi.org/10.1016/j.cma.2017.03.021) · [원문](https://pmc-oa-opendata.s3.amazonaws.com/PMC5693401.1/PMC5693401.1.xml) · [NIH iCite 인용 23회](https://icite.od.nih.gov/api/pubs?pmids=29158608)

Equations (1)–(6), (18)–(29), (34)–(40).

Whole multiscale system, initial data, internal and external traces, quasi-static and transient regimes, growth and validation.

다중 척도 모형에서 영양 경계와 성장률을 함께 만족시킬 수 있는가?

인쇄된 영양 조건은 통상적인 유계 계수 에너지 해에서 양립하지 않는다. 활성 관측 시점과 성장 계수 식별의 관계를 구했다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/TumorTraceCompatibility.lean) 범위는 경계 모서리의 모순과 영에너지 귀결, 관측 시점별 식별이다.
- [수치·기호 검증 (SymPy)](../certificates/fully-coupled-space-time-6jcma201703021/verify.py) 범위는 경계 예, 질량 수지, 성장항과 두 시점의 계수 분리이다.

**경계 자료의 양립성.** (39)는 영양 농도 N의 초기값을 0으로, (40)은 같은 외부 경계에 N=1과 법선미분 0을 함께 쓴다. 폐시공간에서 연속이면 t가 0으로 갈 때 모서리 값이 0과 1이어야 한다. 초기 경계 불연속을 허용해도 두 조건을 함께 둘 수 없는 이유가 있다.

(4)의 소비항은 −c_c ρ̂_T이고, (18)에 의해 ρ̂_T=|∇n_T|² γ_prolif N f(t)다. 임의의 후보 해를 따라 나머지 인자를 계수 a로 고정한다. d_a>0, 확산계수 c≥c₀>0, 속도와 a가 유계인 에너지 해에서 N을 곱해 적분하면 무유속 조건으로
d_a (‖N‖₂²)′/2 + c₀‖∇N‖₂²/2 ≤ (‖v_F‖∞²/(2c₀)+‖a‖∞)‖N‖₂²
이다. 초기 L² 자료가 0이어서 적분 인자를 곱하면 N=0이다. 이는 t>0에서의 단위 경계값과도 모순이다. 준정상 근사에서는 시간미분을 버리므로 별도 문제다. 소비가 비음수인 선형 흡수이고 양의 상수이며 이류가 없는 경우에도 무유속 정적 해는 0이다. 이 판정은 인쇄한 자료에 관한 것이다. 실제 계산 코드가 두 조건을 동시에 강제했다는 주장은 하지 않는다.

**경계 보정의 한 예.** 공간 구간 (0,1)에서 d_a=c=1, 무이류, 무흡수일 때 공급 조건만 유지하면 N=1−Σ_{j 홀수≥1}4 sin(jπx) exp(−j²π²t)/(jπ)이다. 양의 시간에는 미분 가능하고 초기 L² 극한은 0이다. 같은 경계와 초기값을 갖는 두 해의 차는 위 부등식에서 경계항이 사라지므로 0이다. 표면 공급을 버리는 무유속 보정은 영해로 귀결된다. 생물학적으로 어느 보정이 맞는지는 이 식으로 확정되지 않는다.

**성장 계수.** (18)–(20)에서 t를 τ_d로 나눈 시간을 사용하고 곱 인자 w를 관측할 수 있으면, w≠0인 서로 다른 두 시점이 두 계수의 유일 결정에 필요충분하다. 한 시점 s만 있으면 (γ₀−s q,γ₁+q)가 같은 값을 주고, w가 항상 0이면 둘 다 식별 불가능하다. 이 결론은 자유 계수 또는 허용집합의 내부에 관한 것이다. 두 관측의 행렬식은 w₁w₂(t₂−t₁)이다.

실제 구현의 경계 선택과 전체 연성 모형의 예측 검증이 남는다.

<a id="DelayedGrowthOrbits"></a>

## 종양 성장곡선의 시간 지연과 식별 가능성 · `is-cancer-pure-growth-s128850173159y`

[문제 분해 (로드맵)](../problems/is-cancer-pure-growth-s128850173159y.json) · [Is cancer a pure growth curve or does it follow a kinetics of dynamical structural transformation?](https://doi.org/10.1186/s12885-017-3159-y) · [원문](https://pmc-oa-opendata.s3.amazonaws.com/PMC5339962.1/PMC5339962.1.xml) · [NIH iCite 인용 18회](https://icite.od.nih.gov/api/pubs?pmids=28270135)

Eqs. (1)–(6), Criteria for model assessment (8)–(15) and discussion.

Logistic, Gompertz and modified KJMA. Measured versus free initial data, time shift, parameter range, shape and predictive evidence for mechanisms.

종양 부피의 곡선만으로 시간 지연과 성장 기전을 구별할 수 있는가?

두 성장식의 원점 변환을 증명하고 기준 측정이 독립적일 때의 차이를 밝혔다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/DelayedGrowthOrbits.lean) 범위는 로지스틱과 곰페르츠의 연속한 두 원점 이동, 포화 경계이다.
- [수치·기호 검증 (SymPy)](../certificates/is-cancer-pure-growth-s128850173159y/verify.py) 범위는 두 불변량과 민감도, 수정 KJMA의 λ=1 극한이다.

원문의 지연식은 이력에 의존하는 미분방정식이 아니라 시간 원점을 바꾼 곡선이다. t를 달력 시간으로 놓고 양의 속도와 충분한 연속 관측 구간을 가정한다.

* 로지스틱 식은 K/(1+A exp(−rt)), A=(K/Vτ−1)exp(rτ)이다. 임의의 새 원점 u에서 Vᵤ를 같은 궤도의 값으로 택하면 모든 관측이 일치한다. 비상수이면 V′/V=r−rV/K의 절편과 기울기로 r와 K가 유일하고, 한 점으로 A도 정해진다. Vτ=K면 상수여서 r을 잃고, Vτ=0이면 전부 0이다. Vτ>K이면 분모가 양인 동일 연결 구간에 국한한다.
* 곰페르츠 식은 log V=L−D exp(−βt), L=log Vτ+α/β, D=(α/β)exp(βτ)이다. β와 두 불변량만 고정하면 u에서 αᵤ=α exp(β(τ−u))로 바꿀 수 있다. 비상수 궤도에서는 β=−(log V)″/(log V)′로 정해진다. α=0이면 일정하고 β=0은 원식의 정의역 밖이나 극한은 지수 성장이다.
* 원문처럼 지연 또는 해당 부피를 **별도 자료로 고정**하면 위 자유도는 줄어든다. 부피를 고정하면 엄격 단조 궤도에서 그 값을 지나는 시간이 유일하다. 지연을 고정하면 그때의 부피도 곧바로 정해진다. 시간 원점 변경 때 곰페르츠의 초기 비성장률까지 보존할 수는 없다.
* 식 (6)은 z=(Kt)ⁿ, a=λ−1일 때 1−(1+az)^(−1/a)이다. 1+az>0에서 log(1+az)/a→z이므로 λ=1은 식 (5)로 연속 연장한다. a<0이면 양의 밑 조건이 유한 시간에서 끝난다. 작은 시간에서 p=z−λz²/2+O(z³)이므로 K,n>0에서는 로그 기울기와 선도 계수로 n,K가 정해지고 그 다음 계수로 λ가 정해진다. 초기 곡선을 정확히 안다는 조건이다.

수식 (3)–(6)에서 부호 보정은 필요하지 않았다. 원점 이동만으로 생물학적 지연이나 상전이를 확정할 수 없으며, 형상 자료까지 포함한 논문의 경험적 비교는 별개의 미해결 부분이다.

형상과 측정 오차를 고려한 기전 구별 및 예측 검증이 남는다.

<a id="SparseGrowthCone"></a>

## 종양 제어가 0이 되는 조건과 최소 비용 · `second-order-sufficient-conditions-sparse-230606389`

[문제 분해 (로드맵)](../problems/second-order-sufficient-conditions-sparse-230606389.json) · [Second-order sufficient conditions in the sparse optimal control of a phase field tumor growth model with logarithmic potential](https://arxiv.org/abs/2306.06389) · [원문](https://arxiv.org/src/2306.06389) · [OpenAlex 인용 9회](https://openalex.org/W4388719758)

(CP), assumptions A1–A6 and C1–C3, full sparsity, pro1–pro2, coerc, growth, appendix.

Both controls, strict box around zero, logarithmic potential, full cost with L1, first order, critical cone, second order sufficiency and L2 growth.

종양 위상장 모형에서 두 제어가 사라지는 조건과 국소 최적성의 이차 충분조건은 무엇인가?

원문의 희소 최적제어 정리를 재검증했다. 부록 한 전개에서 빠진 수반 인자를 복원했다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/SparseGrowthCone.lean) 범위는 영점의 부분기울기 반례와 보정, 점별 비용차와 양쪽 임계값, 빠진 수반 인자 보정, 테일러 하한과 부분열 조건에서의 국소 이차 성장이다.
- [수치·기호 검증 (SymPy)](../certificates/second-order-sufficient-conditions-sparse-230606389/verify.py) 범위는 아홉 부호 조합, 상하한, 임계값, 탈락 인자와 이차항이다.

**대상과 사용하는 결과.** arXiv 원문의 (CP)와 (ss1)–(ss5), 그 영역과 시간을 그대로 둔다. 저자들이 제시한 정리의 재검증이다. (A1)–(A6)에서 α,β,χ>0, 특이 볼록부와 매끄러운 섭동, 유계 비음수 P와 투입 계수, 분리된 초기값, 유한 상수 상하한과 이를 포함하는 열린 제어 공을 가정한다. (C1)–(C3)에서 b₁,b₂≥0, b₃,κ>0과 명시된 목표 공간을 사용한다. 원문의 일반 볼록 비용에는 존재성과 일차 조건을, ∫(|u₁|+|u₂|)와 각 하한<0<상한에는 원문의 희소성과 이차 충분조건을 적용한다.

다음 기초 결과는 원문 §2의 강해 정리와 (ssbound1), (ssbound3), (lsbound1), (Lip1), §3의 수반계 추정 (boundad)를 인용한다. 이들은 유일한 강해와 균일 분리, 제어 공에서의 이계 미분, L² 방향에 대한 선형화 추정, 수반해의 유일성과 균일 유계를 준다. 이 기초 정리들을 새로 증명했다는 주장은 하지 않는다. 아래에서는 결론인 희소성이나 이차 성장 정리를 전제로 쓰지 않는다.

**존재성과 일차 조건.** 허용 상자 안 최소화 열에서 약한 별 수렴 부분열을 택한다. 상자는 약한 별 닫힘이다. 상태 추정과 공간 콤팩트성으로 μ,σ는 L²(Q)에서, φ는 C([0,T],L²) 및 C(Q의 폐포)에서 강수렴하는 부분열을 갖는다. 후자는 균일 H² 공간 경계와 시간 L² 연속성, 보간에서 따른다. 분리된 구간 위의 비선형 함수가 강수렴하므로 약한 식의 극한은 같은 제어의 상태다. 마지막 시점도 포함한 비용의 약한 하반연속성으로 최소가 달성된다. b₁ 또는 b₂가 0이어도 같다.

제어 선분에서 우미분하면 매끄러운 부분의 도함수와 κ g′의 합이 음이 아니다. 선형화 방정식을 수반해 (p,q,r)와 짝지어 적분하면 초기변분은 0이고 말기 항은 b₂ 추적항과 상쇄된다. 동차 법선 조건으로 공간 경계항도 사라진다. 입력이 (−ℎu₁,0,u₂)이므로 기울기는 w+b₃u, w=(−ℎp,r)다. 연속 볼록 g와 닫힌 볼록 상자 지시함수의 합 규칙으로 λ∈∂g가 존재해 ⟨w+b₃u+κλ,v−u⟩≥0이다. 이는 유계 허용 방향만으로도 성립하며 L²에서 열린 상자를 가정하지 않는다.

**점별 해와 경계.** 절댓값 합에서는 국소화로 λᵢ가 부호 그래프에 속한다. 독립 좌표별로 w x + b₃x²/2+κ|x|의 유일한 구간 최소점은 −sign(w) max(|w|−κ,0)/b₃를 상자에 자른 값이다. 0의 양쪽이 허용되므로 |w|≤κ와 x=0은 동치다. 등호도 포함된다. 부등식에서 다른 허용 y를 넣으면 비용 차가 b₃(y−x)²/2 이상이다. 하한과 상한에서 일방향 조건이 적용된다. 이는 원래 비선형 비용의 전역 유일성 주장이 아니다.

**이차항의 검산과 원문 교정.** a=σ+χ(1−φ)−μ, (η,ξ,θ)=S′(u)v라 둔다. 반응 P(φ)a를 두 번 미분하면 비선형 부분은
D=P″(φ)aξ²+2P′(φ)ξ(θ−χξ−η)이다. 첫째 식과 셋째 식의 반응은 반대 부호이므로 수반 가중값은 (p−r)D다. 둘째 식의 기여는 −qF‴(φ)ξ²다. 따라서 매끄러운 이차형은 b₃‖v‖² + K(u,v)이며 K는 두 추적항 b₁‖ξ‖²+b₂‖ξ(T)‖²와 이들 두 수반 기여의 적분이다. 부록의 LaTeX 표지 kuckuck 왼쪽 P″ 항에 (pₖ−rₖ)가 누락되었다. 계수와 ξ가 1, pₖ=rₖ이면 누락식은 1이나 맞는 값은 0이다. 이는 국소 대수식의 반례다. 본문의 umba-umba와 이어지는 Hugo5에는 인자가 있다. 또한 (dg)의 ∂g는 함수값이 아닌 부호 그래프의 집합으로 읽는다.

**이차 충분조건.** uⱼ→u가 L² 강수렴이고 vⱼ가 L² 유계이며 v로 약수렴할 때 K(uⱼ,vⱼ)→K(u,v)임을 먼저 확인한다. 상태의 분리와 위 추정으로 계수는 연속 수렴하고 μ,σ는 L² 수렴한다. 수반해는 균일 추정과 유일성으로 p,r가 C([0,T],L⁴) 강수렴하고 q는 L² 약수렴한다. (Lip1)으로 선형화 상태에서 제어 교체의 오차가 사라지며 고정 제어에서의 약수렴은 원문의 Z 공간의 콤팩트 매장으로 C([0,T],L⁴) 강수렴을 준다. 따라서 ξ²와 ξ(θ−χξ−η)는 L² 강수렴한다. a와 p−r는 균일 유계이고 L² 강수렴하므로 곱에 극한을 취할 수 있다. F‴ξ²도 L² 강수렴하여 마지막 q와 짝지을 수 있다. 이 논증은 제어의 b₃ 항을 분리하므로 부록의 b₃=0 보조 결론을 전체 이차형에 오용하지 않는다.

임계원뿔 C는 상자의 접원뿔에서 ℓ(v)=⟨w+b₃u,v⟩+κg′(u;v)=0인 방향이다. 하한에서 v≥0, 상한에서 v≤0이고 g′는 영점에서 절댓값, 이외에서 부호와의 곱을 적분한다. 따라서 ℓ은 약한 하반연속이고 접원뿔에서 비음수다. 성장 결론이 거짓이면 uⱼ=u+tⱼvⱼ, ‖vⱼ‖₂=1, tⱼ↓0인 허용점의 비용 증가량을 tⱼ²/j보다 작게 잡을 수 있다. 부분열에서 vⱼ⇀v다. 각 선분은 유계 제어에 속해 일변수 Taylor 전개가 정당하다. 볼록항은 방향미분으로 아래에서 잡고 중간점을 zⱼ라 하면

0 ≤ ℓ(vⱼ) < tⱼ(1/j−(b₃+K(zⱼ,vⱼ))/2).

K의 수렴으로 v∈C이며 b₃+K(u,v)≤0이다. v=0이면 좌변은 b₃>0이다. v≠0이면 원문 (coerc)와 ‖v‖≤1에 의해 이 값은 J₁″(u)[v,v]+b₃(1−‖v‖²)>0이다. 두 경우 모두 모순이다. 형식증명의 solution_local_growth에 이 논증을 연결할 때 D는 기준점을 제외한 허용점 집합, radius는 기준점까지의 L² 거리, gap은 비용 증가량, rem은 각 선분에서 택한 중간점의 K다. 위의 일차 조건과 볼록성으로 Taylor 하한이 성립한다. 1/(j+1)을 쓰는 거의 평탄한 열에 대해 앞서 보인 약수렴 부분열과 임계원뿔 소속, z=‖v‖², q=K(u,v)가 추출 가정을 준다. 따라서 기준점 이외의 모든 근방 점에 대한 이차 성장이 따르고 기준점에서는 등호다. 이 추출 가정과 상태방정식 추정은 별도 해석 논증에 속한다. (dg)에서 u=0이면 함수값은 0이지만 1도 유효한 점별 부분기울기다. 부록 (kuckuck) 다음 줄의 선형화 차는 둘째 성분을 ξₖ−ξ*로 읽어야 한다. 선형화 연산자를 L로 쓰면 Lₖvₖ−L*v=(Lₖ−L*)vₖ+L*(vₖ−v)라는 항등식이다.

같은 논리로 C의 단위 방향에서 이차형의 하한은 양수이고 단위 방향이 없으면 조건은 공허하게 성립한다. 따라서 어떤 ε,τ>0에서 모든 허용 L² 거리 ε 미만 점의 비용은 기준점 값에 τ배 거리 제곱을 더한 값 이상이다. 이 결론에는 제어가 양쪽 경계에 붙는 경우와 영점에서 |w|=κ인 경우도 들어간다.

<a id="ClonalStagnationLimit"></a>

## 암세포 신호의 무질서와 증식 정지 추측 · `adaptive-fitness-cancer-evolutionary-69351231154679`

[문제 분해 (로드맵)](../problems/adaptive-fitness-cancer-evolutionary-69351231154679.json) · [Cell Adaptive Fitness and Cancer Evolutionary Dynamics](https://doi.org/10.1177/11769351231154679) · [원문](https://pmc-oa-opendata.s3.amazonaws.com/PMC9969436.1/PMC9969436.1.xml) · [NIH iCite 인용 5회](https://icite.od.nih.gov/api/pubs?pmids=36860424)

Path entropy (1)–(2), Galton–Watson extension, selection (3)–(7), Figs. 3–4.

Restriction, successful division, stagnation and persistence in the original clonal process including mutation, competition and finite path counts. Distinguish exact thresholds from asymptotic statements and biological conjecture.

신호 엔트로피가 높으면 개별 암세포의 분열과 계통 증식이 정지하는가?

분열 확률은 1/2 아래로 내려가지 않는다. 같은 유형의 기대 자손 수는 돌연변이에 따라 1보다 작아질 수 있다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/ClonalStagnationLimit.lean) 범위는 분열 확률 하한과 돌연변이 경계, 음의 점수 예와 절댓값 보정이다.
- [수치·기호 검증 (SymPy)](../certificates/adaptive-fitness-cancer-evolutionary-69351231154679/verify.py) 범위는 엔트로피 극점, 선택계수 도함수와 극한, 분열 확률이다.

**서로 다른 정지의 뜻.** 원문에서 개별 세포의 정지 확률은 (1−sₖ)ᵏ/2이다. k≥1, 0≤sₖ≤1이면 분열 확률 bₖ는 반드시 1/2 이상이다. sₖ가 0으로 가도 고정된 k에서 bₖ는 1/2로 간다. 따라서 높은 엔트로피가 개별 세포의 분열 능력을 없앤다는 강한 독해는 이 모형 자체와 양립하지 않는다.

**엔트로피와 선택.** m=64, 1≤k≤10에서 Q′(k)=(log(m/k)−1)/(1+log m)>0이다. k=m/e를 넘기면 방향이 뒤집히므로 무한히 단조 증가한다고 외삽할 수 없다. z=exp(−Q), a=exp(Q₂), b=exp(Q₁₀)이면 s=2s₀E₀(b−a)z²/((1+az)(1+bz))이다. E₀가 고정되고 양수일 때 이는 z의 엄격 증가 함수다. Q→∞는 고정된 유한 m의 궤적 밖에서 따로 본 형식적 극한이다. E₀=0이면 s=0이다. 식 (2)에서 기준 발현이 모두 2, 관측이 모두 1이면 가중치는 −1/3으로 확률이 아니다. 양의 두 합을 A,B라 하면 |A−B|/(A+B)로 바꾸는 방법은 [0,1) 범위를 보장하지만 방향 정보를 잃는 별도 제안이다. 분모도 0이면 정의할 수 없다. 원문 시뮬레이션이 사용한 식 (7)은 이 보정에 의존하지 않는다.

**같은 계통의 성장.** 한 번의 분열에서 확률 u로 딸 하나만 다른 계통으로 이동하면 같은 유형의 기대 자손 수는 (2−u)bₖ다. 정확히 (2−u)(1−sₖ)ᵏ < 2(1−u)일 때 1을 초과한다. u=0, s=0에서는 임계이고 u>0, s=0에서는 1 미만이다. 일정한 환경에서는 생성함수 1−b+b u x+b(1−u)x²의 최소 고정점이 소멸 확률이다. b(1−u)>0이면 min(1,(1−b)/(b(1−u)))이고 u=1일 때 b<1이면 소멸, b=1이면 항상 한 자식이다. 따라서 분열 가능성과 장기 소멸은 동시에 성립할 수 있다. 유입과 경쟁으로 선택계수가 변하는 원래 과정에 고정 환경 결론을 적용하지 않는다. 전체 추측을 반증으로 분류하지 않았다.

유입과 수용량이 함께 바뀌는 전체 계통 과정의 장기 정체와 생물학적 추측이 남는다.

<a id="ImmuneFeasibilityOrbit"></a>

## 종양 크기만으로 면역 모형을 구분하는 조건 · `can-kuznetsov-replicate-predict-cancer-11538022010757`

[문제 분해 (로드맵)](../problems/can-kuznetsov-replicate-predict-cancer-11538022010757.json) · [Can the Kuznetsov Model Replicate and Predict Cancer Growth in Humans?](https://doi.org/10.1007/s11538-022-01075-7) · [원문](https://pmc-oa-opendata.s3.amazonaws.com/PMC9522842.1/PMC9522842.1.xml) · [NIH iCite 인용 4회](https://icite.od.nih.gov/api/pubs?pmids=36175705)

Kuznetsov equations (1a)–(3b), practical identifiability (4), fitted quantities and prediction error.

Model reduction, patient-specific coordinate bounds and fixed parameters, finite data with tolerance, initial values, practical and structural identifiability and prediction.

종양 크기 관측으로 면역 반응 계수를 유일하게 추정하고 예측할 수 있는가?

고정된 초기 면역량에서 비식별 평형과 연속 출력의 식별 충분조건을 구했다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/ImmuneFeasibilityOrbit.lean) 범위는 같은 출력을 내는 계수족, 두 번 지나는 수준에서의 식별과 극점이다.
- [수치·기호 검증 (SymPy)](../certificates/can-kuznetsov-replicate-predict-cancer-11538022010757/verify.py) 범위는 출력 복원, 3차 이하 다항식의 계수와 동일 평형이다.

**정확한 출력.** c=E₀/T₀>0, D(y)=δ+μy−ρy/(η+y)라 쓰면 x′=σ−D(y)x, y′/y=α−cx다. 고정 x₁과 양의 y₁에서 α는 첫 로그 기울기로 결정되고 x 전부가 복원된다. 같은 y 수준을 서로 다른 x로 두 번 지나면 x′ 두 값에서 σ와 D(y)가 동시에 정해진다. 이제 x>0인 비상수 궤도에서는 모든 관측 수준에서 D를 알 수 있다. 서로 다른 네 수준에서 두 D가 같으면 분모를 없앤 3차 이하 다항식이 네 근을 가지므로 항등적이다. 최고차항과 상수항에서 μ,δ가 일치한다. y=−η를 대입하면 ρη(η′−η)=0이므로 ρ,η>0에서 η도 같고 마지막으로 ρ도 같다. 이는 충분조건이다. ρ=0이면 η가 식에서 사라지고 y₁=0이면 종양 출력만으로는 정보를 얻지 못한다.

**정확한 비식별 사례.** 상수 양의 궤도에서 α=cx, σ=D(y)x인 한 (σ,δ)를 (σ+t x,δ+t)로 바꿔도 초기값과 모든 출력이 보존된다. 원래 허용 상자 안에서 움직이는 t에만 해당한다. 한 점으로 추정된 모수라고 해서 이 현상을 배제할 수 없다.

**식 (4)의 실제 허용오차.** 고정 초기값, 양의 η, 양의 초기 종양 크기에 대해 유한 구간에서 y≤y₁exp(αΔτ), x′≤σ+ρx이고 x≥0이 보존된다. 따라서 각 출력은 모수의 연속 함수이며 yᵢ가 모두 양수다. 최적점에서는 유한 개의 20% 부등식 전부에 엄격한 여유가 있다. 그 교집합은 최적점의 상대 근방을 포함한다. 임의의 폭이 양수인 각 모수축으로 최소 한 방향의 작은 이동이 가능하므로 오차 허용 집합을 정확한 한 점으로 식별할 수 없다. 영폭 축은 제외한다. 콤팩트한 양의 허용 상자에서는 각 좌표 극값은 달성되지만, 그 극값들을 모은 상자의 모든 꼭짓점이 동시에 가능하지는 않다. 식 (1)–(3)의 축약은 결합체 준평형을 가정한 계산이며 원 동역학과의 동일성 주장이 아니다. 검토한 반응식에는 별도 부호 정정이 없다.

개별 환자 자료에서 전역 극값 및 외삽 범위의 재현이 남는다.

<a id="HairFollicleStemCellStability"></a>

## 모낭 성장기의 안정 경계와 퇴행 전환 · `ionizing-radiation-induced-hair-follicle-jtbi2022111283`

[문제 분해 (로드맵)](../problems/ionizing-radiation-induced-hair-follicle-jtbi2022111283.json) · [Modeling of ionizing radiation induced hair follicle regenerative dynamics](https://doi.org/10.1016/j.jtbi.2022.111283) · [원문](https://pmc-oa-opendata.s3.amazonaws.com/PMC10151310.1/PMC10151310.1.xml) · [NIH iCite 인용 3회](https://icite.od.nih.gov/api/pubs?pmids=36181867)

Duran et al., (1)–(6), (9), (11)–(13), Lemma 2 and Appendix D, Figs. 7–8.

Retain H1–H3, entire positive feasible parameter domain, zero and positive spontaneous rates, linear and nonlinear stability, IR initial conditions and global basins.

모낭 성장기의 정확한 안정 경계와 비가역적 퇴행 전환은 어디인가?

기존 결과를 확장해 동원 속도의 필요충분 경계와 양의 평형 전체의 단일 변수 방정식을 구했다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/HairFollicleStemCellStability.lean) 범위는 기존 특성식, 임계근의 존재·유일성과 부호, 휴지 세포 수지 부호의 반례와 보정, 기질 세포량 양수의 필요조건과 사멸 수지이다.
- [수치·기호 검증 (SymPy)](../certificates/ionizing-radiation-induced-hair-follicle-jtbi2022111283/verify.py) 범위는 기존 야코비안, 임계근 대입과 양의 평형 소거이다.

**기존 문제를 확장한 부분이다.** 기존 모듈의 야코비안은 사멸 반응의 원점 미분이 0인 경우를 다룬다. 인증서의 지수는 2이며 같은 계산은 n₂,n₃>1에서 성립한다. h=h_ORS, v=ν_ORS, e=v C_ORS/E_q, m=v C_ORS/E_Mx, B=n₁m/(1+α₁E_Mxⁿ¹)로 쓴다. 모두 양수이고 식 (11)의 실행 가능 조건을 유지한다. 삼차 인자의 계수는 c₂=h+m+B, c₁=h(e+m+B)−Bv, c₀=hem이다. 그러므로 c₂와 c₀는 양수이고 Δ=c₂c₁−c₀>0이면 c₁도 양수다.

A=e+m+B, L=A(m+B)−em−Bv, C=(m+B)Bv라 두면 Δ=Ah²+Lh−C다. 유일한 양의 근 t=(√(L²+4AC)−L)/(2A)는 0과 v 사이에 있다. 실제 Δ(0)<0, Δ(v)>0이고 tΔ(h)=(h−t)(Aht+C)다. 따라서 **h>t가 선형 점근 안정의 필요충분조건**이다. h<t에서는 루스 표의 첫 열 부호가 +,+,−,+로 우반평면 근이 두 개다. h=t에서는 (λ+c₂)(λ²+c₀/c₂)로 분해된다. Δ′(t)>0이므로 복소근의 실수부 변화율은 −Δ′(t)/(2(c₂²+c₀/c₂))<0이다. 임계점의 비선형 안정성과 주기해 방향은 이 계산만으로 결정되지 않는다. 기존 느린 동원 반례와 빠른 동원 충분조건을 모두 포함한다.

식 (1a)의 부호는 휴지 세포와 활성 세포 사이의 교환량이 상쇄되는 부호다. 활성 세포량을 C_ORS+1로 두면 휴지 세포의 올바른 변화율은 h이고 반대 부호는 −h다. 평형에서 양쪽 값이 0인 사실만으로는 두 부호를 구분할 수 없다.

지수가 정확히 1인 반응은 별도로 취급한다. 사멸량 방정식의 마지막 대각 원소에 v C_ORS p₂ α₂ 또는 ν_Mx E_Mx p₃ α₃가 해당 지수마다 추가된다. 나머지 세 상태에 대한 그 행의 미분은 0이다. 따라서 이 합이 d보다 작아야 하며 같으면 영근이다. 0<nᵢ<1이면 원점의 유한 야코비안이 존재하지 않아 같은 선형화 판정을 쓸 수 없다. 원문 (1a)의 부호로 계산했고 단순 평형식을 쓰는 대목의 반대 부호는 영점은 같아도 선형화에 사용할 수 없다.

**자발적 사멸이 있을 때 양의 평형 전부.** 사멸량 z에서 식 (4)의 확률을 u(z),w(z), N=v C_ORS, D=1−2r+2r w로 쓰면 식 (11)–(12)에서 D>0이다. 평형은 활성 세포량 C_ORS, 자가재생 확률 1/2, 기질 세포량 M=N(1−2u)/(ν_Mx D)를 요구한다. M>0은 u<1/2와 동치다. 휴지 세포량은 2(1−u)E_q p₁α₁Mⁿ¹/(1+α₁Mⁿ¹)이다. 마지막으로

F(z)=(uN−dz)D+wN(1−2u)=0.

역으로 허용 확률 범위의 양의 근과 u<1/2이면 네 식 모두가 0이다. s₂,s₃>0과 유효한 사멸 확률에서는 z=0이 해가 아니다. u(0)≥1/2이고 u가 비감소하면 양의 평형이 없다. 반대로 u가 1/2 미만으로 균일하게 제한되면 F(0)>0이고 큰 z에서 F<0이라 양의 평형이 있다. 내부에서 단순근은 계속되며 접힘 후보는 F=F′=0이다. 경계 u=1/2는 따로 확인해야 한다. 접힘과 주기해, 방사선 직후 초기값에서의 전역 회복은 서로 다른 문제다. 원래의 전역 분기는 열어 두었다.

양의 자발적 사멸률에서 주기 분기와 전역 회복·퇴행의 흡인영역 경계가 남는다.
