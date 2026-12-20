# Track B · 30 · 원논문 수식과 해결 범위

원래 공개 질문과 명제는 JSON에 보존했다. 각 항목에서 형식증명과 계산이 다루는 범위를 구분했다. 아래 본문은 별도의 수학 논증이다. 판정은 두 기계 검증과 본문을 함께 사용한다. 논문의 생물학적 해석과 임상 효과를 새로 검증한 것은 아니다. 인용 수는 2026년 12월 20일 NIH iCite 및 OpenAlex 조회값이다.

<a id="NicheReceptorBalance"></a>

## 암 줄기세포의 신호 수용체와 분화 · `mechanism-based-computational-model-ncotarget25692`

[문제 분해 (로드맵)](../problems/mechanism-based-computational-model-ncotarget25692.json) · [A mechanism-based computational model to capture the interconnections among epithelial-mesenchymal transition, cancer stem cells and Notch-Jagged signaling](https://doi.org/10.18632/oncotarget.25692) · [원문](https://pmc-oa-opendata.s3.amazonaws.com/PMC6057462.1/PMC6057462.1.xml) · [NIH iCite 인용 53회](https://icite.od.nih.gov/api/pubs?pmids=30042822)

Methods (1a)–(1d), (2a)–(2d), (3a)–(3b), (4a)–(4b).

Notch, EMT and stemness modules including microRNA feedback, neighbouring cells, all thresholds and treatments.

주변 세포와의 신호 교환이 암 줄기세포 분화 회로와 어떻게 이어지는가?

생산항을 고정하면 신호 수용체 양은 유일하며 외부 자극에 따른 수용체 감소와 내부 신호 증가가 동시에 성립한다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/NicheReceptorBalance.lean) 범위는 비음수 영역에서 근의 유일성 및 두 신호의 역방향 순서이다.
- [수치·기호 검증 (SymPy)](../certificates/mechanism-based-computational-model-ncotarget25692/verify.py) 범위는 정상 잔차 미분, 경계와 생산량의 합이다.

**정상 상태에서의 정확한 소거.** (1a)의 수용체 손실을 괄호의 의미에 맞추어 N[kc(D+J)+kt(Dext+Jext)]와 γN의 합으로 쓴다. 세 생산항을 p,pD,pJ, E=kt(Dext+Jext), h=γ+kt Next, c=kc, T=pD+pJ로 쓴다. p>0, γ,γI>0이며 나머지는 비음수다. 주어진 내부 조절값과 외부 조건에서 D=pD/(h+cN), J=pJ/(h+cN), I=EN/γI이다. 따라서 남은 식은 γN+cNT/(h+cN)+EN=p이다. 좌변은 0에서 시작해 무한히 증가하고 두 입력에서의 차를 인수분해하면 양의 할선 기울기를 얻는다. 따라서 양의 근이 정확히 하나다. c=0이나 T=0일 때도 같다. p=0이면 N=I=0이다.

다른 양들을 고정하고 E가 커지면 N은 감소하지만 EN은 엄밀하게 증가한다. EN=p−γN−cNT/(h+cN)이므로 0≤EN<p이며 N≤p/(γ+E)에서 EN→p를 얻는다. D와 J의 개별 생산량이 달라도 합이 같으면 N과 I로 둘을 구분할 수 없다. 이는 수용체 모듈을 정확히 소거해 (2)–(3)에 대입하는 방법이다. 실제로는 생산항이 I와 microRNA에 의존하므로 전체 회로의 유일성이나 치료 효과의 단조성을 뜻하지 않는다.

전체 분화·자가재생 피드백과 신호 조절에 따른 세포 표현형 전환은 남는다.

<a id="HepaticSwitchSource"></a>

## 간세포 분화 회로의 조절인자와 잡음 · `dynamics-hepatocyte-cholangiocyte-cell-fate-isci2022104955`

[문제 분해 (로드맵)](../problems/dynamics-hepatocyte-cholangiocyte-cell-fate-isci2022104955.json) · [Dynamics of hepatocyte-cholangiocyte cell-fate decisions during liver development and regeneration](https://doi.org/10.1016/j.isci.2022.104955) · [원문](https://pmc-oa-opendata.s3.amazonaws.com/PMC9437857.1/PMC9437857.1.xml) · [NIH iCite 인용 19회](https://icite.od.nih.gov/api/pubs?pmids=36060070)

STAR Methods, bifurcation diagrams, three coupled equations, hysteresis and Wiener process.

All three coupled states, external signal, shifted Hill factors, initial values, hysteresis, noise, lineage predictions and experimental comparison.

간세포와 담관세포의 분화 신호를 결정하는 피드백은 무엇인가?

TGFBR2 식의 조절자 첨자와 실제 인자 사이에 불일치가 있다. 두 입력이 같은 효과를 내는 조건을 구했다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/HepaticSwitchSource.lean) 범위는 Hill 인자 차이와 일치 조건, 분류 중복 예와 확률 증분이다.
- [수치·기호 검증 (SymPy)](../certificates/dynamics-hepatocyte-cholangiocyte-cell-fate-isci2022104955/verify.py) 범위는 조절 방향, 인자 교체, 닫힌 두 변수 블록과 분산이다.

**동일하지 않은 두 회로.** 두 번째 방정식의 마지막 인자는 첨자상 CEBPA에서 TGFBR2로 들어가는 연결인데 입력으로 SOX9를 한 번 더 사용한다. 본문의 연결 설명에 맞춘 보정은 그 인자의 입력만 CEBPA로 바꾸는 것이다. 양의 임계값의 n제곱을 K, 농도의 n제곱을 x와 z로 쓰면 H(z)−H(x)=(λ−1)K(z−x)/((K+z)(K+x))이다. 따라서 다른 인자와 생성률이 양수일 때 λ=1이거나 두 입력이 같은 경우에만 일치한다. K=1, λ=1/2, z=2, x=1이면 2/3과 3/4로 다르다. 이것은 출판된 수식의 차이이며 실제 시뮬레이션 코드의 오식까지 추정하지 않는다.

인쇄식에서는 (TGFBR2, SOX9)가 닫힌 부분계라서 야코비안의 고유값은 이 블록의 두 근과 나머지 대각성분이다. 보정식에서는 일반적으로 성립하지 않는다. 또한 확률식은 좌변 du, 우변 f dt+g dW로 일관되게 읽어야 한다. 고정 입력에서 시간 간격 Δ의 동결 계수 증분 평균은 fΔ, 공분산은 ggᵀΔ이다. 독립 대각 잡음에 대해 인증서는 한 성분의 제곱 크기를 검사한다. 농도 6201과 11000의 예는 문장 그대로의 두 분류 규칙이 중복될 수 있음을 보인다. 이 점이 실제로 도달된다고 가정하지 않는다.

실제 코드의 조절자 선택 및 두 초기 상태의 잡음·이력 의존 분화 확률은 독립적으로 확인하지 못했다.

<a id="MyelomaLineageSignal"></a>

## 골수종 시작 세포의 분화와 분비 신호 · `modeling-interactions-regulating-multi-bhi20132281774`

[문제 분해 (로드맵)](../problems/modeling-interactions-regulating-multi-bhi20132281774.json) · [Modeling cell-cell interactions in regulating multiple myeloma initiating cell fate](https://doi.org/10.1109/JBHI.2013.2281774) · [원문](https://pmc-oa-opendata.s3.amazonaws.com/PMC4104531.1/PMC4104531.1.xml) · [NIH iCite 인용 7회](https://icite.od.nih.gov/api/pubs?pmids=24058033)

Sections III–IV, Eqs. (1)–(12).

18 stages, all four secreted factors, both growth rules, dilution or medium changes, experimental fitting and fate.

골수종 시작 세포의 수가 어떤 분비 신호에서 증가하는가?

열여덟 단계의 최종 유출을 포함한 총량식과 시작 세포의 성장 경계를 구했다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/MyelomaLineageSignal.lean) 범위는 임의 단계 수의 총량 합산, 분비 불변량과 성장 전환이다.
- [수치·기호 검증 (SymPy)](../certificates/modeling-interactions-regulating-multi-bhi20132281774/verify.py) 범위는 18개 단계의 비음수 경계, 유출과 피드백 식이다.

**18단계의 총량.** aᵢ=μᵢXᵢ, Fᵢ=2(1−fᵢ)aᵢ라 하자. 항별 합을 취하면 총량 도함수는 Σaᵢ−F₁₈−d_MC Σ_{13≤i≤18}Xᵢ이다. 18단계 밖으로 나가는 분화량은 마지막에 남는다. fᵢ∈[0,1]일 때 영인 성분의 도함수는 이전 단계 유입으로 비음수다. 따라서 국소 유일성이 있는 비음수 영역에서 각 단계는 적분인자로 비음수이고, (9)와 (10)의 성장률 상한으로 총량은 유한 시간에 발산하지 않는다.

(4)–(6)은 분비율을 제외하면 같은 입력이다. 초기치에서의 증가량 벡터는 (sr₁,sr₂,sr₃)에 한 개의 비음수 누적 적분을 곱한 값이다. 따라서 분비율이 0이어도 나눗셈 없는 두 독립 관계를 사용할 수 있다. 모두 0이면 세 값이 모두 일정하다. 배지 교환 시 새 초기값에서 다시 시작한다. X₁은 X₁(0) exp(∫(2f₁−1)μ₁)이고 양의 세포 수와 성장률에서 증가할 필요충분조건은 (ISF2)^k₄ < (2f_max−1)(1+(SSF1)^k₁)이다. 등호에서는 정지하고 f_max≤1/2이면 양의 순증가가 불가능하다. 성장률과 초기량이 0인 경계는 지수식으로 따로 처리된다.

배지 조건별 피드백 궤적과 매개변수 적합에서 분화 기전의 구분이 남는다.

<a id="DarcyControlGeometry"></a>

## 점도가 변하는 종양 모형의 최적 제어 · `optimal-distributed-control-cahn-hilliard-230801569`

[문제 분해 (로드맵)](../problems/optimal-distributed-control-cahn-hilliard-230801569.json) · [Optimal Distributed Control for a Cahn-Hilliard-Darcy System with Mass Sources, Unmatched Viscosities and Singular Potential](https://arxiv.org/abs/2308.01569) · [원문](https://arxiv.org/src/2308.01569) · [OpenAlex 인용 11회](https://openalex.org/W4396592998)

CHHS, global weak solutions and subsequent uniqueness question, admissible controls, NCLO2 and second-order sufficient condition.

Unmatched viscosity and singular potential. Source and data assumptions of the weak problem and S1–S5 for the strong problem. Uniqueness, global minimum, first and second order conditions with both norm constraints.

질량 및 노름 제약이 있는 종양 모형에서 최적 제어를 어떻게 구하는가?

점별 절단이 실제 최적 제어와 다른 사례를 구성하고 허용집합 전체에 대한 사영으로 보정했다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/DarcyControlGeometry.lean) 범위는 점도 가정 해석과 평균값 정리, 전역 비용 차이, 절단과 사영의 불일치이다.
- [수치·기호 검증 (SymPy)](../certificates/optimal-distributed-control-cahn-hilliard-230801569/verify.py) 범위는 균일 해와 수반 종단값, 승수와 제곱거리 항등식이다.

**점도 가정의 해석.** (A2)의 쉼표로 나열한 모든 함수에 같은 양의 하한을 적용하면 ν≥m>0, ν′≥m가 실수 전체에서 동시에 성립해야 한다. a=−ν(0)/m에서 0까지 평균값 정리를 적용하면 ν(0)−ν(a)≥−ma=ν(0)이라 모순이다. 따라서 아래는 ν 자체에는 양의 하한과 유한 상한, 세 도함수에는 절댓값 상한을 적용한 비공허한 해석이다. ν=2+sin s가 한 예다. 모순되는 강한 해석에 대한 적법한 반례라고 부르지 않는다.

**실제 상태 방정식에서의 반례.** 공간은 면적 1인 원판, T=1, φ₀=0, S=0. F=((1+s)log(1+s)+(1−s)log(1−s))/2와 Θ₀=2를 쓴다. 끝점에는 연속 연장하며 F″=1/(1−s²)=cosh²(F′)이고 끝 근방의 도함수 부호도 (A1)과 (A1)′를 만족한다. δ₀=1/4, r₀=1/2, r₁=1, 상자 [−2,2]로 둔다. 종단 표적은 1, 전 구간 표적은 0, 가중치는 α₁=1, α₂=0, β=1/2이다. R*=1/2는 두 노름이 각각 1/2인 허용 제어다. φ=t/2, μ=Ψ′(t/2), 속도와 압력 0은 CHHS와 모든 경계·초기조건을 만족한다.

모든 허용 제어에 대해 질량 보존식으로 m=∫Ωφ(T)=∫Q R≤1/2. Sₑ=‖φ(T)−1‖²≥(m−1)², Qᵣ=‖R‖²라 두면
J(R)−J(R*) ≥ (Qᵣ−m+1/4)/4 = ‖R−1/2‖²/4
이다. 오른쪽을 뺀 잔차의 하한은 (1/2−m)(1−m)/2이다. 따라서 유일한 전역 최적해다. 수반은 ρ=−1/2, 나머지 0으로 (asu)–(asini)를 만족한다. 변분부등식 좌변은 −(m−1/2)/4≥0이다. 그런데 (vug2) 뒤 따름정리의 점별 절단은 1이어서 L¹ 상한을 위반한다.

**보정.** β>0에서는 닫힌 볼록 허용집합 전체 위로 −ρ/β를 L² 사영해야 한다. 실제로 L² 수렴열에서 U 유계성으로 약수렴 부분열을 얻고 같은 극한에 대해 두 노름의 하반연속성과 상자 조건이 유지된다. 거리 제곱을 전개하면 사영의 필요충분조건이 (vug2)다. 상자 사영 자체가 전체 제약을 만족할 때에만 원래 절단식이 통한다. 예에서 ‖R−1‖²−1/4=‖R−1/2‖²+1/2−m이므로 실제 사영은 1/2이다. β=0이면 선형 변분부등식을 그대로 쓴다. 이 예의 이차 성장 자체는 성립하며, 추가 제약이 활성일 때 원문의 점별 임계방향 집합만으로 일반 이차 정리의 증명을 복원하지는 않았다.

변점도 약한 해의 일반 유일성과 노름 제약이 활성인 일반 이차조건의 독립 증명이 남는다.

<a id="FiveFieldTracking"></a>

## 혈관과 영양을 포함한 종양 모형의 추적 비용 · `solvability-optimal-control-multi-species-240718162`

[문제 분해 (로드맵)](../problems/solvability-optimal-control-multi-species-240718162.json) · [Solvability and optimal control of a multi-species Cahn-Hilliard-Keller-Segel tumor growth model](https://arxiv.org/abs/2407.18162) · [원문](https://arxiv.org/src/2407.18162) · [OpenAlex 인용 7회](https://openalex.org/W4413667371)

Iprima–Icauchy, HPconst–HPsigz, Wellposedness, Optimum and nc.

Full two-dimensional five-field system with regular and singular F, separation, dependence, existence, all nonnegative weights and box faces, adjoint.

다섯 변수의 종양 방정식에서 강한 해와 추적 비용 최소해를 어떻게 보장하는가?

도입부와 변분식에서 서로 다른 영양 항을 확인했다. 본문 변분식에 맞춰 제어의 수반 조건을 재구성했다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/FiveFieldTracking.lean) 범위는 두 영양식의 충돌과 보정, 전치 소거와 상자 사영 동치이다.
- [수치·기호 검증 (SymPy)](../certificates/solvability-optimal-control-multi-species-240718162/verify.py) 범위는 공간 상수 반례와 고유모드별 수반 전치이다.

**표기 불일치.** 도입부의 (Iquarta)는 영양식 왼쪽에 −χφ n을 쓴다. 본문의 (quarta), (quartal), (deff1j)는 −χφ φ를 쓴다. 여기서 χφ는 한 개의 계수다. m=1, χφ=χa=1/2, h=1/2, Sₙ=0, 영 제어를 택한다. F=r log r+(1−r)log(1−r)+r(1−r)이면 r₀=1/2이고 평균 제한 R은 0이다. φ=1/2, μ=0, a=1, σ=3/4, n=t/4를 공간 상수로 택하면 모든 초기값과 경계 조건을 만족하고 변분식의 강한 해다. 그러나 도입부의 잔차는 1/4−t/8이다. 도입부에는 같은 자료로 n=0이 해이고 변분식에는 맞지 않는다. 두 문제를 동시에 만족하는 해도 없다. 두 식을 빼면 φ=n이고 초기 흔적이 다르기 때문이다. 제어 정리의 기준은 명시적으로 지정된 변분식으로 유지한다.

**제어 문제.** 다음 논증은 원문 Wellposedness의 상태 추정, 연속 의존성, 분리 추정과 선형계 추정에 의존한다. 양쪽 퍼텐셜에서 분리된 공통 범위에 F의 도함수들이 유계다. 최소화열에는 상자 안의 약별 극한이 있고, 균일 추정과 콤팩트 매장에 의해 φ는 C([0,T];L²)에서, a는 L²(Q)에서, σ는 L²(0,T;H¹)에서 강수렴하는 부분열을 얻는다. 따라서 a², aσ, a∇σ는 L¹에서 수렴하고, 매끄러운 시험함수로 먼저 극한을 취한 뒤 균일 약한 추정으로 원래 시험공간까지 연장할 수 있다. 균일 분리로 F′도 L²에서 수렴한다. 상태 유일성과 제어 비용의 약한 하반연속성에 의해 최솟값이 존재한다.

선형화 변수를 (ψ,η,α,ν,ω), 방향을 h₀라 하자. 각 방정식을 p₁,−p₂,p₃,p₄,p₅로 시험한다. μ에 대한 식은 ∫∇p₁∇v=∫p₂v로 소거된다. 혈관 이동항의 두 변분은 −χa α∇σ·∇p₃와 −χa a∇ω·∇p₃이다. 영양 항의 전치는 −(χφ+cφ)p₄이며 나머지 두 교차항은 (σ−χa)p₅와 −cσp₄이다. 시간 부분적분에서 초기 변분은 0이고 종단은 b₂(φ(T)−φΩ)ψ(T)만 남는다. 수반식으로 추적항 미분은 ∫p₃h₀이다. 선분 방향의 비음수 미분에서 ∫(p₃+b₃u*)(v−u*)≥0을 얻는다. 국소적으로 v를 바꿀 수 있는 상자이므로 b₃>0일 때 점별로 u*=max(0,min(u_max,−p₃/b₃))이다. u_max=0도 포함한다. b₃=0은 HPcost 밖의 확장이며 양·음의 부호에 따라 하단·상단, 0에서는 자유다. 인증서의 공간 고유모드 계산은 균질 배경에만 적용된다. 전치 항의 서술과 유한 모드 검사를 비선형 정칙성의 독립 증명으로 간주하지 않는다.

특이 퍼텐셜에서의 일양 분리와 비선형계 전체 적정성 추정은 원논문에 의존한다.

<a id="CycleStabilityReversal"></a>

## 적응 치료 주기의 안정성과 시간평균 추측 · `design-stability-cancer-adaptive-240906867`

[문제 분해 (로드맵)](../problems/design-stability-cancer-adaptive-240906867.json) · [On the design and stability of cancer adaptive therapy cycles: deterministic and stochastic models](https://arxiv.org/abs/2409.06867) · [원문](https://arxiv.org/src/2409.06867) · [OpenAlex 인용 2회](https://openalex.org/W4412458998)

Deterministic Models, eqs:systemLV, ctr:lvPhase2, ctr:lvPhase3, eq:inclinacaoLvBio, eq:systemRep, Cycle stability conjecture and Moran process discussion.

Both deterministic constructions, existence, uniqueness, stability and instability under averaging. Distinguish the average vector field from averaging raw parameters. Stochastic correspondence and fixation times including the exponential conjecture.

종양 모형에서 닫힌 주기를 언제 구성할 수 있으며 시간평균으로 안정성을 판정할 수 있는가?

경쟁 모형에서 평균계는 안정하나 실제 주기는 불안정한 반례족과 주기가 세 개 이상인 예를 얻었다. 안정한 내부 복제자 주기의 Moran 고정 시간은 지수 차수다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/CycleStabilityReversal.lean) 범위는 평균 공존점, 귀환 미분 전개의 부호에서 불안정 승수의 존재, 기울기와 세 교점, 생존확률 하한의 마지막 산술이다.
- [수치·기호 검증 (SymPy)](../certificates/design-stability-cancer-adaptive-240906867/verify.py) 범위는 구간별 절편, 폐쇄 보정, 귀환 미분의 이차항과 행렬식 삼차항이다.

### 1. 시간평균 안정성 추측의 반례

[저널 초록](https://pubmed.ncbi.nlm.nih.gov/40675323/)에도 나오는 추측을 arXiv의 경쟁식에 대해 검토했다. 시간평균은 **각 상태에서 벡터장을 주기 평균**하는 뜻으로 고정한다. 즉 xᵢ, xᵢ², xᵢxⱼ 앞의 계수를 시간평균한다. 수용량과 성장률을 각각 평균한 다음 나누는 방식은 다른 연산이다. 다음은 직접 유도한 반례이며 우선권 주장은 하지 않는다.

두 성분이 1인 벡터를 e라 쓰자. 세 구간의 길이를 모두 h>0으로 하고, 원래 방정식을 x′=diag(x)(rᵢ−Mᵢx)로 표시한다. 따라서 kⱼ=rⱼ/Mⱼⱼ, aⱼₗ=Mⱼₗ/Mⱼⱼ이다. 다음 자료는 **기간에 따라 모형을 정하는 반례족**이다. 한 h를 고른 뒤에는 세 구간의 계수 및 길이를 고정하고 초기 상태만 교란한다.

| 구간 | Mᵢ의 두 행 | h=0에서 rᵢ | e에서의 극한 속도 vᵢ |
|---|---|---|---|
| 1 | (1,1), (7/3,1) | (3,13/3) | (1,1) |
| 2 | (2,2), (7/3,1) | (7/2,13/3) | (−1/2,1) |
| 3 | (6+h,4), (13/3,5) | (19/2,22/3) | (−1/2,−2) |

첫 두 r은 고정한다. 두 번째 구간의 첫 영성장선 절편은 둘 다 7/4로 두 번째 선의 13/7,13/3보다 작다. 저항성 성분의 수용량과 a₁₂를 유지하고 a₂₁을 낮췄다. 세 번째 구간의 두 영성장선 x절편 19/12,22/13은 13/7 미만이고 y절편 19/8,22/15는 3 미만이다. e는 R 내부이며 원문의 기울기 조건은 1<4이다. 이 엄격한 조건들은 작은 양의 h에서 보존된다.

**정확한 폐쇄.** 로그 좌표 z=log x의 시작값은 0이다. 한 주기 후의 값을 h로 나눈 함수를 G(h,r₃)라 하자. 국소 해의 해석적 매개변수 의존성과 길이 0에서의 항등성으로 0까지 해석적으로 확장된다. h=0에서 G=Σ(rᵢ−Mᵢe), 표의 점에서 0이고 r₃ 미분은 항등행렬이다. 음함수 정리로 정확히 닫히는 해석적 r₃(h)가 존재한다. 단순히 궤적이 가까워진다는 주장보다 강하다. h로 나눈 시간 척도에서 각 구간의 일차 변위 평균 sᵢ=Σⱼ<ᵢ vⱼ+vᵢ/2는 (1/2,1/2), (3/4,3/2), (1/4,1)이다. ΣMᵢ(0)sᵢ=11e이므로 폐쇄식의 다음 항으로 r₃′(0)=(12,11)을 얻는다. 둘째와 셋째 구간 길이에 대한 귀환 미분의 극한 행렬식도 3/2라서 이 해는 국소적으로 고립된다.

**평균계.** M=ΣMᵢ(0)은 두 행 모두 (9,7)이며 E=diag(1,0)이다. 상수 배 1/3을 생략하면 평균계의 행렬은 M+hE, 행렬식은 7h이다. 성장률 합은 (16+12h+h²a,16+11h+h²b)이고 a,b는 0 근방에서 유계이다. 공존점은 x=1+h(a−b), y=1+(11h+h²b−9h(a−b))/7이므로 내부에 있다. 야코비안은 음의 대각 배로 자취가 음수이고 행렬식이 양수다. 실제로 양의 대각행렬 W를 두 비대각 항이 같아지도록 고르면 W(M+hE)가 대칭 양의 정부호다. 각 성분의 x−x*−x*log(x/x*)를 W로 가중해 더한 함수의 도함수는 음의 정부호 이차식이므로 양의 사분면에서 전역 점근 안정이다.

**귀환계.** 로그 좌표의 변분식은 Z′=−Mᵢ(h)diag(exp z)Z이다. 구간별 적분을 두 번 전개하면 귀환 미분 P는 I−hM+h²B(h)이고
B(0)=Σᵢ Mᵢ(0)[Σⱼ<ᵢ Mⱼ(0)+Mᵢ(0)/2−diag(sᵢ)]−E
이다. 마지막 항은 셋째 행렬 자체의 변화다. 두 행은 (143/2,97/2), (200/3,45)이다. 이에 따라 det(I−P)/h³ → −7/3. 충분히 작은 양의 h마다 특성다항식은 1에서 음수이고 큰 양수에서 양수이므로 1보다 큰 실수 승수가 존재한다. 고정점의 선형화 불안정 판정으로 실제 주기는 불안정하다. 평균계의 안정성만으로 주기의 안정성을 보장한다는 방향을 반증한다. 증명에 수치적 주기 오차나 추정 고유값은 쓰지 않았다.

### 2. 원문 주기 구성 정리에서 유일성이 깨지는 별도 예

모든 경쟁계수는 1, 시작점은 (1,1), S=x+y이다. 다음 순서로 (성장률 쌍, 수용량 쌍)을 놓는다.

1. (5,1), (12,10)
2. (1,1), (6,10)
3. (2δ/(2−δ),1), (1,2−δ), 0<δ<1

두 번째 구간은 6<10이고 a₂₁의 등호가 허용된다. 셋째 두 절편은 10 미만이다. 시작점에서 첫 구간과 역방향 셋째 구간의 dx/dy는 각각 125/24와 2이므로 논문의 기울기 조건을 만족한다. 둘째 구간은 시작점에서 dx/dy=5/6이다.

역방향 셋째 궤적 X₃(y)는 y≥1에서 증가하며 S≥1+y이다. 따라서 0<d log X₃/dy≤2δ(1+1/(y−1+δ)). 이 상계로 유한 y까지 연장 가능하며 1≤y≤11/10에서 log X₃≤2δ(1/10+log(1+1/(10δ)))가 0으로 간다. 한편 휴지기 길이 0에서 출발한 둘째 궤적 X₂는 y=11/10까지 x가 증가한다. 실제로 S<6일 때 d log X₂/d log y≤1이므로 그때까지 S≤2y<6이다. 그러므로 작은 δ를 고정하면 X₂(11/10)>X₃(11/10)이다. y=1에서의 기울기 차에 의해 1<b<11/10에서 X₂(b)<X₃(b)인 b가 있다. 장시간에는 x→0, y→10이다. S=10에서 S′<0이고 d log(x/y)/dt=−S/15≤−1/15이므로 x→0이며 증가하는 y의 극한은 10이어야 한다. 따라서 11/10<d<10에서 X₂(d)<X₃(d)다.

휴지기를 충분히 짧은 양의 길이로 바꾸면 연속 의존성으로 세 부호는 보존되고 새 출발 높이 a는 1<a<b이다. 휴지기 dx/dy가 2보다 크므로 X₂(a)>X₃(a)다. 두 그래프의 차는 a,b,11/10,d에서 +,−,+,−이고 중간값 정리로 서로 다른 세 교점이 있다. 각 교점은 양의 두 시간을 유일하게 정한다. 이는 임의로 짧은 첫 구간에서도 원문의 전역 유일성이 성립하지 않는다는 반례다. 역방향 궤적이 무한 시간 존재한다는 가정도 필요 없다.

**보정.** R 내부에서 출발하고 첫 구간을 충분히 짧게 하면 출발 높이에서 위 차는 양수다. 둘째 구간에서 y의 영성장선에 이르면 x′<0이라 y 증가 영역은 유지된다. 두 영성장선의 엄격한 순서에 의해 x의 장기 소멸도 따른다. 구체적으로 S₂=a₂₁x+y≤k₂에서 1−(x+a₁₂y)/k₁<1−S₂/k₂이고 차는 y의 양의 하한 때문에 0에서 떨어져 있다. 성장률로 각각 나눈 로그의 차가 감소하므로 x→0이다. 역방향 셋째는 두 좌표가 증가하고 유한 y구간에서 d log x/dy가 유계이므로 필요한 높이까지 연장된다. 따라서 적어도 한 번 교차한다. 여기에 둘째 구간 첫 속도가 출발부터 음수라는 조건을 더하면 그 영성장선에서도 y 증가로 감소 영역에 머문다. 이제 한 그래프는 감소, 다른 하나는 증가하므로 양의 해가 유일하다.

조정 복제자 모형의 내부에서는 log(x₂/x₁), log(x₃/x₁)를 쓰면 휴지기 동안 둘 다 감소한다. 둘째 구간에서는 전자만, 셋째에서는 후자만 엄격히 증가한다. 각 속도는 양의 행렬 원소와 유한한 평균 적합도 상계 덕분에 0에서 떨어져 있다. 이 순서로 원래 값을 복원하는 두 시간이 존재하고 유일하다. 경계에 없는 유형을 새로 만들어 내는 주장은 하지 않는다.

### 3. 안정한 내부 주기에서의 Moran 고정 시간 추측

유한한 양의 행렬과 고정 주기, 논문처럼 독립적인 번식·사망 추첨을 가정한다. 결정계 내부 주기가 점근 안정이고 초기 빈도가 주기의 시작점으로 수렴하면, 한 유형만 남는 시간 τ_N에 대해 충분히 큰 N에서 **exp(cN)≤Eτ_N≤exp(CN)** 인 상수 0<c<C가 있다. 정확한 지수의 극한이나 앞 계수까지 주장하지 않는다.

귀환점 주위에서 닫힌 작은 공 K를 끌림 영역 내부에 택한다. 안정성과 각 점의 수렴, 유한 부분덮개를 쓰면 고정된 m주기 후 K 전체가 반지름 절반의 공 안으로 간다. 실제로 작은 공에 들어간 뒤 반지름 절반 이내에 계속 머물도록 먼저 안정성으로 작은 공을 택한다. 그 공에 진입하는 시간의 국소 상계들을 유한 개로 줄이면 된다. m주기 동안의 결정계 흐름은 콤팩트성으로 경계에서 양의 거리를 유지한다.

각 빈도 증분의 조건부 평균은 조정 복제자 벡터장/N+O(N⁻²)이다. 자기 제외에 의한 적합도 오차가 O(1/N)이고 분모는 양의 하한이 있기 때문이다. 중심화된 좌표 증분은 절댓값 2/N 이하이다. 블록 끝을 절대 시각의 Nm주기 배수에 가장 가까운 정수 단계로 잡으면 반올림과 유한 개의 전환 단계에서 생기는 총 오차는 블록당 O(1/N)이다. 블록 길이가 LN 이하일 때 최대 마팅게일 부등식으로 세 좌표 중 누적 오차가 η 이상일 확률은 6 exp(−Nη²/(8L)) 이하이다. 나머지 단계는 공통 Lipschitz 상수와 이산 Grönwall 추정으로 궤적 오차가 (η+O(1/N)) exp(L·Lip) 이하이다. η를 고정해 충분히 작게 잡으면 경계에 닿지 않고 다시 K에 든다. 이 실패확률은 매 블록 조건부로 균일하다. 지수적으로 많은 블록에 합집합 상계를 써도 지수를 절반으로 낮추면 생존확률이 1/2 이상이어서 하한을 얻는다.

상한은 안정성 없이 성립한다. 매 블록에서 빈도가 1/3 이상인 유형 하나를 골라 그 유형의 번식과 다른 유형의 사망만 연속으로 요구한다. 적합도 상계가 F≥1이고 다른 개체가 j명 남았으면 한 번 성공할 조건부 확률은 j/(3FN) 이상이다. 남은 개체 수가 N 이하이므로 N단계 내 고정확률은 N!/(3FN)ᴺ 이상이고 이는 (3eF)⁻ᴺ 이상이다. 조건부 기하꼬리로 Eτ_N≤N(3eF)ᴺ이다.

**검증 구분.** 위의 음함수 정리 적용, 변분 전개 정당화, 궤적 연장과 확률 추정은 별도 논증이다. Lean에서는 위 계수와 부호로부터의 불안정 승수 판정, 기울기와 미분 상계, 세 교점의 중간값 단계, 생존확률 산술을 검사했다. SymPy는 정확한 유리수로 폐쇄의 첫 보정과 변분 전개를 서로 다른 두 계산으로 대조했다.

시간평균 추측 전체를 쌍조건으로 쓰면 한 방향이 깨졌다. 조정 복제자 자체의 평균 판정과 역방향, 확률적 경쟁계의 장기 분포는 미해결이다.

<a id="ReprogrammingClocks"></a>

## 세포 재프로그래밍 시간과 잡음의 역할 · `theoretical-modelling-discriminates-st-14092205`

[문제 분해 (로드맵)](../problems/theoretical-modelling-discriminates-st-14092205.json) · [Theoretical modelling discriminates the stochastic and deterministic hypothesis of cell reprogramming](https://arxiv.org/abs/1409.2205) · [원문](https://arxiv.org/src/1409.2205) · [OpenAlex 인용 2회](https://openalex.org/W2252556249)

Methods and Model eq:one, Deterministic Hypothesis and Stochastic Hypothesis.

Both Hill equations, temporal parameter shift, two bifurcations and switching-time distributions, finite thresholds and noise scaling.

세포가 재프로그래밍되는 시간으로 결정적 전환과 확률적 전환을 구별할 수 있는가?

시간 척도를 바꿔도 분기 구조가 같을 수 있다. 장벽과 앞 계수의 모호성을 증명했다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/ReprogrammingClocks.lean) 범위는 지수 구동의 시간변환, 유한 시간 비도달, 대칭 모드와 앞 계수 변환이다.
- [수치·기호 검증 (SymPy)](../certificates/theoretical-modelling-discriminates-st-14092205/verify.py) 범위는 대칭 야코비안과 비보존장 예, 잡음의 시간 배율이다.

**무엇을 시간으로 재는가.** 최종 매개변수와 초기 매개변수가 다르면 (eq:theta)는 유한 시점에 최종 매개변수에 정확히 도달하지 않는다. 상대 차이가 ε∈(0,1)이 되는 시간은 log(1/ε)/r이다. 상태가 특정 경계를 처음 지나는 시간과 구별된다. 자율계의 고정된 평형에 비평형 궤적이 유한 시간에 도달하는 것 역시 국소 유일성에 모순된다. 시간 가변 문제에서는 이 자율계 논리를 적용하지 않았다.

대칭 매개변수와 양의 대칭 상태에서 야코비안은 대각 a, 비대각 −d<0이다. 두 고유값 a−d,a+d 중 반대 방향 변화가 먼저 불안정해진다. a+d=0의 경우 선형 판정만으로 갈림의 방향이 정해지지 않는다. 대칭 초기조건이면 대각선은 해의 유일성으로 불변이다. 비대칭 상태에서 교차 편미분은 일반적으로 다르므로 단순한 1차원 퍼텐셜 적분으로 장벽을 대체할 수 없다.

두 Hill 식의 모든 생성·분해 계수와 변경 속도 r을 같은 양수 c배 하면 원래 해를 ct에 평가한 것이 새 해다. 바뀌는 매개변수 자신이 속도이면 초기값과 최종값도 함께 바꾼다. 두 종류의 분기 구조는 보존되나 고정된 상태 영역의 최초 진입 시간은 1/c배 된다. 확률계에서는 잡음 진폭을 √c배 하면 Brownian 시간변환으로 같은 분포 관계를 얻는다. 따라서 시간 단위와 물리적 속도 보정 없이 단일 평균 시간으로 두 기전을 구별하는 것은 불가능하다. 또한 (eq:MST)에서 계의 크기 K 하나만 알면 장벽에 b를 더하고 앞 계수에 exp(−Kb)를 곱해도 예측값은 같다. 이 논증은 논문에 사용된 고정 계수에서 두 예측이 같음을 뜻하지 않는다.

고정 매개변수에서 두 분기의 첫 도달 시간 분포와 구별 가능 범위가 남는다.
