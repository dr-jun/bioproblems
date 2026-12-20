# Track B · 27 · 원논문 수식과 해결 범위

공개 질문과 수학 명제의 원문은 각 JSON에 그대로 두었다. 아래의 해석적 논증은 별도로 작성했으며 Lean과 SymPy의 검증 범위는 항목별로 명시했다. 원논문의 수학적 주장을 독립적으로 재검토한 결과다. 임상 처방이나 저자가 남긴 미해결 추측의 최초 해결을 주장하지 않는다.

## 줄기세포 분화 장벽과 전환 속도 · `quantifying-cell-fate-decisions-differentiat-nalpcbi1003165`

[Quantifying cell fate decisions for differentiation and reprogramming of a human stem cell network: landscape and biological paths](https://doi.org/10.1371/journal.pcbi.1003165) · [원문](https://pmc-oa-opendata.s3.amazonaws.com/PMC3731225.1/PMC3731225.1.xml) · [NIH iCite 인용 140회](https://icite.od.nih.gov/api/pubs?pmids=23935477)

Methods, equations (1)–(5), figures 2 and 6, barrier and MFPT sections.

Full 52-gene Hill drift, reported two basins, covariance closure, population mixture, barrier and transition rates versus stability and paths. Separate time scaling from fixed numerical calibration.

52개 유전자 모형의 두 안정 영역과 그 사이의 장벽, 전환율과 전환 경로가 안정성과 분화 시간을 어떻게 정하는가?

장벽을 보존하면서 전환 시간이 바뀌는 조건을 보였다. 반포화점과 변곡점도 구분했다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/StemLandscapeClock.lean) 범위는 벡터장과 경로의 시간변환, 공분산, 혼합 분산과 4차 변곡식이다.
- [수치·기호 검증 (SymPy)](../certificates/quantifying-cell-fate-decisions-differentiat-nalpcbi1003165/verify.py) 범위는 Hill 식과 야코비 행렬의 배율, 정상 가우스 분포이다.

### 시간 단위와 장벽의 구분

PMC XML의 그림 e231, e255, e262, e263, e273을 별도로 대조했다. i번째 식의 두 합을 각각 Aᵢ,Bᵢ라 하면 Fᵢ=−kXᵢ+Aᵢ+Bᵢ이다. 임의의 양수 c에 대해 분해율과 각 생성항의 크기를 c배 하면 F와 그 야코비 행렬은 c배가 된다. 좌표축이나 연결은 그대로다. 해 X(ct)는 이 변환된 벡터장의 해이므로 같은 두 흡인 영역을 갖고 시간만 달라진다. 확산 공분산 D도 c배 하면 식 (4) 우변 전체가 c배다. 원 확산 과정의 시간변환에서는 브라운 운동의 스케일 성질에 의해 생성자도 c배다. 정상분포와 −log P로 정의한 장벽은 그대로이고 같은 도달 사건의 평균 시간은 유한하다면 1/c배다. 따라서 장벽만으로 절대 시간을 식별할 수 없다. 원문이 전이율을 추가로 쓰는 경우에는 이 전이율 역시 c배 되어 두 관측값을 구분한다.

### 반포화와 변곡점

S는 Hill 활성함수의 반포화점이다. 양의 x에서 이차미분의 부호는 (n−1)Sⁿ−(n+1)xⁿ에 달려 있어 n>1일 때 변곡점은 S((n−1)/(n+1))^(1/n)이다. n=1이면 내부 변곡점이 없다. n=4에서 x=S를 넣으면 부호가 음수다. 이 경우의 다항식은 Lean에서 확인했다. 억제항 Sⁿ/(Sⁿ+xⁿ)에서는 부호만 반대다.

식 (5)의 국소 정규분포를 혼합하면 각 성분의 분산 평균에 서로 다른 평균 사이의 양의 분산이 더해진다. 따라서 한 국소 공분산을 전체 분산으로 쓰면 안 된다. 원 모수에서 정확히 두 안정점이 존재하는지와 실제 경로의 전역 최소 작용은 이 시간변환으로 증명되지 않는다.

해당 52개 유전자와 고정된 모수에서 두 흡인 영역과 최소 작용 경로의 완전한 분류가 남았다.

## 종양 유체 모형의 최적 제어와 종료 시점 · `optimal-control-theory-advanced-optimality-190300333`

[Optimal control theory and advanced optimality conditions for a diffuse interface model of tumor growth](https://arxiv.org/abs/1903.00333) · [원문](https://arxiv.org/src/1903.00333) · [OpenAlex 인용 43회](https://openalex.org/W2920457940)

CHB1–8, A1–A4, OCP and §5, adjoint terminal condition, ASS:UNIQ, UNIQ1–2.

Strong states, L² boxes, nonnegative weights, existence, necessary and second-order conditions, globality and short-time uniqueness under the paper's bounds including nonzero terminal weight.

유체 흐름을 포함하는 종양 모형에서 전역 최적 제어는 언제 존재하며 언제 유일한가?

종말 비용이 남을 때 유일성 증명의 끝점 항과 사영 계수를 보정했다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/BrinkmanFinalTrace.lean) 범위는 종말 잔차, 사영 곱 상계와 보정 수축 조건, 균일 모드의 비용 차이이다.
- [수치·기호 검증 (SymPy)](../certificates/optimal-control-theory-advanced-optimality-190300333/verify.py) 범위는 역방향 적분과 상수해의 상태·추적 비용이다.

### 끝점 항의 반례

가정 A1–A4에서 매끄러운 단위 공, φ₀=0, σ_B=0, h=1, P=A=χ=λ=0, 나머지 양의 계수 1을 취한다. 상자 [0,1]에서 상수 제어 u에 대해 φ=−ut, μ=φ³−φ, σ=0, 속도와 압력 0이면 CHB의 각 식, 초기값, 응력과 법선 조건을 만족한다. α₀=1, 두 목표 0으로 둔다. 서로 다른 두 제어의 수반변수 차이 w는 w(T)=−(u−v)T라서 0이 아니다.

UNIQ2 직전의 등식은 t=T에서 양의 왼쪽과 0인 오른쪽을 준다. 보정식은 ‖w(t)‖²=‖w(T)‖²−2∫ₜᵀ⟨w′,w⟩이다. 반례는 그 등식에 대한 것이며 두 제어가 국소 최적이라는 가정은 하지 않았다. 또한 점별 사영 비교의 두 번째 항에도 1/κ가 필요하다. 계수 1/4, 수반값 1, h의 값 0과 1/2, 사영 구간 [0,2]에서 점별 곱의 차이는 2다.

### 보정된 충분조건

기존 L₁,L₃ 추정과 UNIQ1을 전제로 하면 적분 후 수반 차의 L² 시공간 노름은 √T‖w(T)‖+(2/√3)L₃T^(3/4)‖u−v‖ 이하이다. ‖w(T)‖≤α₀ L₁‖u−v‖이므로 원문 마지막 부등식의 괄호를 포함한 분자에 √T α₀ L₁을 더한다. 이 새 분자가 κ보다 작으면 양변에서 차의 노름을 비교해 유일성을 얻는다. α₀=0이면 끝점 보정이 사라진다. 상수 모드에서는 추적 비용이 이차식이므로 제어비용이 양수이면 엄격 볼록이다.

원문의 상태 콤팩트성 결과 하에서는 L² 상자의 약콤팩트성으로 최소화 수열의 극한을 얻고 상태 및 종말 추적항의 강수렴과 제어 노름의 약하반연속성으로 존재를 얻는다. 전역성과 이계 충분조건을 이 상수 모드 하나에서 추론하지 않았다.

원문의 보정 전 짧은 시간 조건만으로 유일한지와 전체 이계 및 전역 충분조건이 남았다.

## 간 세포 덩어리의 약물 분포와 대사 · `multiscale-modelling-drug-transport-98rsfs20190041`

[Multiscale modelling of drug transport and metabolism in liver spheroids](https://doi.org/10.1098/rsfs.2019.0041) · [원문](https://pmc-oa-opendata.s3.amazonaws.com/PMC7061947.1/PMC7061947.1.xml) · [NIH iCite 인용 31회](https://icite.od.nih.gov/api/pubs?pmids=32194929)

Eqs. 2.1–2.14 and 3.1–3.6, passive and carrier transport, single cell vs effective tissue.

Spatial transport, uptake and metabolic sink in each geometry, concentration and flux interfaces, finite supply boundary and kinetics, dimension and effective approximation.

간 세포 덩어리에서 막 투과, 확산과 대사가 시간과 위치에 따른 약물 농도를 어떻게 결정하는가?

수동 수송 해의 유일성과 막의 농도 차, 운반체의 농도별 부호를 도출했다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/SpheroidFluxMap.lean) 범위는 대사 차분과 막 소산, 농도 차, 운반체의 순서 항등식이다.
- [수치·기호 검증 (SymPy)](../certificates/multiscale-modelling-drug-transport-98rsfs20190041/verify.py) 범위는 양방향 편미분과 2차원·3차원 방사형 수지이다.

### 수송과 대사의 분리

두 비음수 농도 해의 차를 w라 하고 세포 안팎을 I,E로 쓴다. 같은 초기·외부 자료, 양의 확산계수, K>0, V,Q≥0에서 수동 경계조건 (2.14)를 사용한다. 양쪽 방정식을 각각 차로 곱하여 적분하면 총 제곱 노름의 절반의 시간 미분에는 다음 세 항의 음수가 남는다.

* 두 영역의 확산 가중 기울기 제곱 적분의 합
* 세포 안 VK w²/((K+x)(K+y))의 적분. x,y는 두 원래 해의 농도다.
* 막에서 Q(w_E−w_I)²의 적분. 두 영역의 외향 법선은 반대다.

모두 음이 아니므로 같은 자료에서 해는 유일하다. 이 계산은 유한한 여러 세포에도 각각의 막을 더해 적용된다. 외부 농도가 고정된 정상 문제에서 Q>0인 연결 성분은 외부에서 막을 거쳐 상수 차가 0이 된다. Q=0이면 막이 닫히며 대사도 0인 고립 세포의 정상 상수는 정해지지 않는다. Q가 양수일 때 막의 농도 차는 유량/Q다. 반지름 방향 n차원 정상 해에서 Rⁿ⁻¹ D C′(R)=∫₀ᴿrⁿ⁻¹ VC/(K+C)dr이므로 중심에서 밖으로 농도가 비감소하며 유량은 VR/n 이하이다. 식 (2.3)의 n=3과 식 (3.1)의 n=2를 구분했다.

### 운반체

식 (2.9)의 농도 x=내부, y=외부에 대해 J=A(y−Bx)/(c+dy+ex+fxy)로 둔다. 양의 계수에서 외부 농도를 올리면 증가하고 내부 농도를 올리면 감소한다. 분모를 제곱해 곱한 두 미분은 각각 A[c+ex+Bx(d+fx)], −A[B(c+dy)+y(e+fy)]이다. B가 1이 아니면 수동 경계의 제곱 소산을 그대로 옮길 수 없다. 이 명제만으로 일시적 투여 후 중간 투과도에서 나타나는 국소 최소를 일반화하지 않았다.

세포 사이의 빈 공간을 포함한 실제 기하에서 시간별 분포와 중간 투과도의 국소 최소 조건이 남았다.

## 줄기세포의 두 조절 상태가 함께 바뀌는 시간 · `multiscale-model-epigenetic-heterogene-nalpcbi1006592`

[A multiscale model of epigenetic heterogeneity-driven cell fate decision-making](https://doi.org/10.1371/journal.pcbi.1006592) · [원문](https://pmc-oa-opendata.s3.amazonaws.com/PMC6510448.1/PMC6510448.1.xml) · [NIH iCite 인용 22회](https://icite.od.nih.gov/api/pubs?pmids=31039148)

Eqs. (1)–(8), Fig. 4 definitions of τ, D−P+ to D+P−.

Independent exponential clocks with all positive mean times including ties, two direct paths and returns, complete waiting law and entry/exit mechanisms in the coupled network.

분화와 다능성의 두 조절계가 서로 반대 상태에 도달하는 시간과 진입·이탈 기전은 무엇인가?

출발 상태로 돌아갈 수 있으면 두 경로만 정규화한 대기시간 식이 실패한다. 복귀를 합한 최초 도달 법칙을 구했다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/EpigeneticPassage.lean) 범위는 상태 세 개의 연립식 소거, 확률 질량, 갱신 방정식과 같은 속도의 반례이다.
- [수치·기호 검증 (SymPy)](../certificates/multiscale-model-epigenetic-heterogene-nalpcbi1006592/verify.py) 범위는 생성행렬 역행렬, 일치하는 속도의 극한과 평균 도달 시간이다.

### 최초 도달과 두 번의 전환

그림 4의 평균 시간 정의를 따라 a=1/τ₁⁺, b=1/τ₂⁻를 각각 D가 열리고 P가 닫히는 속도, c=1/τ₁⁻, d=1/τ₂⁺를 복귀 속도로 쓴다. 독립 지수 시계라면 출발 상태에서 D만 바뀐 상태로 갈 속도는 a, P만 바뀐 상태로 갈 속도는 b다. 각 중간 상태에서 다음 전환은 목표 또는 출발점으로 간다. 도달시간의 라플라스 변환을 출발, D만 전환, P만 전환 순으로 X,Y,Z라 하면 첫 전환에서 조건을 나눠 다음 식을 얻는다.

    (s+a+b)X = aY+bZ
    (s+b+c)Y = b+cX
    (s+a+d)Z = a+dX

따라서 D(s)=ab[(s+b+c)⁻¹+(s+a+d)⁻¹]/(s+a+b), R(s)=[ac/(s+b+c)+bd/(s+a+d)]/(s+a+b)라 하면 X=D/(1−R)이다. 양의 속도에서 D(0)>0, D(0)+R(0)=1이고 s≥0이면 R(s)≤R(0)<1이다. 복귀 횟수의 기하급수 합이므로 속도가 같아도 성립한다. 유한 시간 t에서 누적 확률은 1−e₁ᵀexp(Gt)1이다. G는 위 세 상태의 생성행렬에서 목표 행과 열을 뺀 행렬이다. 반대 방향은 (a,b)와 (c,d)를 교체하면 된다.

### 반례와 범위

네 속도가 모두 1이면 식 (7)의 분모가 0인 차분은 극한 t exp(−t)로 연장된다. 인쇄된 밀도는 4t exp(−2t)로 정규화되어 평균 1이다. 복귀까지 포함하면 X=2/((s+2)²−2)로 평균 2다. s=1에서 각각 4/9와 2/7이다. 동일 속도 극한에서 차이가 엄격하므로 연속성에 의해 서로 다른 인접 양의 속도에서도 다르다. 두 번 만에 성공하는 경로로 제한하는 것과 처음 도달할 때까지 기다리는 것은 구분해야 한다. 이 반례는 식 (7)을 전체 최초 도달 법칙으로 쓰는 데 적용된다. 두 조절계의 실제 이질성에 따른 지배 기전은 별도 분기로 남는다.

전체 유전자 조절망의 이질성이 진입과 이탈을 결정하는 기전은 미해결이다.

## 방사선 면역 모형의 종양 성장 분기 · `radio-immune-response-spatially-fractionated-13616560ace819`

[Radio-immune response modelling for spatially fractionated radiotherapy](https://doi.org/10.1088/1361-6560/ace819) · [원문](https://pmc-oa-opendata.s3.amazonaws.com/PMC10409909.1/PMC10409909.1.xml) · [NIH iCite 인용 16회](https://icite.od.nih.gov/api/pubs?pmids=37459862)

Eq. (1), Cases 1–3 and primary response, Eqs. (2)–(10).

Original four compartments, small positive growth, suppression and no suppression, fixed points and their stability, equilibrium versus escape and treatment transients.

면역 억제 정도에 따라 종양이 제한되거나 계속 성장하는 분기 조건은 무엇인가?

무조사 평형이 합쳐지는 정확한 문턱을 구하고 그 위에서 탈출함을 보였다. 문턱 아래에서는 초기값도 중요하다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/RadioImmuneFold.lean) 범위는 다항식 최대점, 선형 안정 조건, 반응식 보정과 탈출 상계이다.
- [수치·기호 검증 (SymPy)](../certificates/radio-immune-response-spatially-fractionated-13616560ace819/verify.py) 범위는 평형 야코비 행렬, 행렬식과 분기 미분이다.

### 정확한 무치료 평형 분기

원문 사례 1과 2처럼 방사선, 이차 면역과 약물 효과를 끄고 0<λ=λ_L≤1, w,ρ,μ>0, κ≥0이라 한다. T와 L이 다른 두 성분과 분리된다. T₀=λμ/(wρ)를 억제가 없을 때의 양의 평형 크기라 쓰자. 양의 평형에서 L=ρT/λ, Z=μ가 반드시 성립한다. λ_D>0이면 사멸 구획은 T(exp μ−1)/λ_D이다. x=T/T₀, k=κμT₀^(2/3)/w로 쓰면

    k = (x−1)/x^(5/3),     x≥1.

미분 부호는 5−2x의 부호다. k=0에서 한 점, 0<k<k*=3/(5·(5/2)^(2/3))에서 두 점, k=k*에서 중근 한 개, 그 위에서는 평형이 없다. x=(5/2)y³로 두면 최대점 부등식은 (y−1)²(3y³+6y²+4y+2)≥0으로 확인된다. 원문의 초기 성장 근사는 이 정확한 평형식과 구분된다.

q=1−1/x에서 야코비 행렬의 대각합은 2−λ+2μq/3, 행렬식은 (1+2μq/3)(1−λ)+λμ(1−q)다. 이산 안정성 판정에서 1−대각합+행렬식은 λμ(1−5q/3)이다. 다른 합은 양수다. 따라서 작은 가지는 행렬식이 1보다 작으면 국소 점근 안정이고 1보다 크면 불안정하다. 큰 가지는 불안정하다. 등호에서 선형화만으로 비선형 안정성을 단정하지 않는다.

### 문턱 위 탈출의 별도 증명

T가 양의 초기값에서 유계라 가정하고 M=limsup T를 둔다. L의 선형 점화식에 의해 limsup L≤ρM/λ이다. M=0이면 L도 0으로 가므로 결국 T는 매번 exp(μ/2)배 이상 자라서 모순이다. M>0이면 T가 M에 접근하는 부분열에서 L의 수렴 부분열을 취한다. k>k*이면 Z(M,ρM/λ)<μ이고 Z는 L에 증가하므로 다음 T의 극한이 M보다 크다. 모순이다. 따라서 T는 무계다. 한 번 T>(w/(κμ))^(3/2)에 도달하면 Z≤w/(κT^(2/3))<μ이고 이후 증가율이 1보다 큰 고정 상수로 아래에서 제한되어 무한대로 간다. 반대로 문턱 이하라도 κ>0이면 같은 높은 초기값에서 탈출하므로 문턱 하나로 모든 초기 상태를 분류할 수 없다.

### 식의 구분

Z와 L(w−μκT^(2/3))는 μ와 비교할 때 같은 부호 판정을 주지만 값은 다르다. w=L=κ=T=1, μ=1/4에서 각각 1/2, 3/4다. 수치 대입에는 원래 유리식을 써야 한다. 외부 조사가 있을 때는 T의 배수에 생존분율까지 들어가며 이차 면역의 과거 합도 남는다.

퇴화점에서의 비선형 안정성과 이차 면역·조사가 함께 있을 때의 동역학이 남았다.

## 약효와 안전 제약을 함께 고려한 최적화 · `computing-optimal-drug-dosing-regarding-10928024099409`

[Computing optimal drug dosing regarding efficacy and safety: the enhanced OptiDose method in NONMEM](https://doi.org/10.1007/s10928-024-09940-9) · [원문](https://pmc-oa-opendata.s3.amazonaws.com/PMC11579100.1/PMC11579100.1.xml) · [NIH iCite 인용 5회](https://icite.od.nih.gov/api/pubs?pmids=39377900)

Eqs. (1)–(11) and Penalty methods, fixed finite coefficient versus limit.

General bounded dose box and unique ODE response, time interval or point and multiple constraints, finite and infinite penalty, feasible and infeasible cases, nonunique minimizers and numerical implementation.

효능과 안전성을 동시에 고려하는 상태제약 최적화에서 벌점법이 원래 최적해를 어떤 의미에서 복원하는가?

실현 가능한 연속 모형에서 전역 벌점 최소점과 원 최적해 집합 사이의 거리가 0으로 감을 재검증했다. 유한 벌점의 한계도 입증했다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/DosePenaltyLimit.lean) 범위는 모든 양의 유한 벌점에서의 엄격 최소점 반례, 상계와 극한점 정리, 닫힌 집합 배제에 의한 최적해 집합 수렴, 동률과 점 제약이다.
- [수치·기호 검증 (SymPy)](../certificates/computing-optimal-drug-dosing-regarding-10928024099409/verify.py) 범위는 누적 적분과 미분, 경계 전환과 비용 극한이다.

### 유한 벌점과 원래 제약

일반식 (5)–(9)의 무차원 사례로 0≤D≤1, y′=D, y(0)=0, 0≤t≤1에서 g(y)=y, J=1−D를 택한다. 매끄러운 유일해는 y=tD이며 원문제가 허용하는 점은 D=0뿐이다. 벌점 비용은 1−D+ρD²/6이므로 모든 유한 ρ>0에서 유일한 최적점은 min(1,3/ρ)>0이다. 따라서 고정 벌점만으로 정확한 실현 가능성이 보장되지는 않는다. 논문은 작은 위반을 실제로 보고한다. 이 예는 논문에 나온 환자 사례들의 수치 결과를 반박하지 않는다.

### 극한 정리

닫힌 유계 용량 상자에서 J와 시간별 제약 잔차가 연속이고 시각과 용량에 대해 결합연속이라 하자. 양의 길이인 닫힌 구간에서 양의 부분 제곱 적분을 2로 나눈 값 P는 연속이며 P=0은 끝점을 포함한 전 시간의 실현 가능성과 동치다. 단일 시각에서는 구간 적분이 항상 0이므로 식 (10)처럼 점 평가로 대체해야 한다. 여러 제약이면 각각 이렇게 Pᵢ를 둔다. 유한 개의 연속 제약에 공통 실현점이 있으면 콤팩트성에 의해 원 최적점과 각 벌점의 최소점이 있다.

m=min J, B를 원래 최솟값이라 하면 전역 벌점 최소점 x에서 0≤ΣρᵢPᵢ(x)≤B−m, J(x)≤B이다. 각 ρᵢ가 발산하면 모든 극한점은 실현 가능하고 J≤B이므로 최적이다. 최적해 집합과의 거리가 0으로 가지 않는 부분열이 있으면 다시 수렴 부분열을 택해 모순을 얻는다. 유일한 최적점이 있으면 전체가 그 점으로 수렴한다. 유일성이 없으면 J=D²(1−D)², g=y−1인 같은 예에서 0과 1을 교대로 고를 수 있다. 실현점이 없으면 동일한 벌점 계수를 키울 때 극한점은 위반량 합을 최소화한다. 이는 위반량 최소점과 비교하고 ρ로 나누어 얻는다. 계수의 비율까지 달라진다면 이 결론을 무조건 적용하지 않는다.

### 구현과의 경계

연속 우변 가정이 깨지는 고립 시각 위반이나 시간 격자만의 평가는 본 정리의 적분 조건과 동치가 아니다. 수치 최적화에서 전역 최소와의 차이가 0으로 가는 경우 위 부등식 우변에 그 오차를 더하면 된다. 비용의 작은 기울기만으로 이 오차를 보증할 수는 없다.

### 아무 모형에나 적용한다는 해석의 한계

식 (6)에 쓰인 함수 g에 연속성이나 동등한 조건을 전혀 두지 않으면 최적해 집합으로의 수렴조차 성립하지 않는다. 같은 y와 J를 쓰고 g(s)는 s=1에서만 1, 그 외 0으로 잡으면 D=1만 배제되고 모든 적분 벌점은 0이다. 더 강하게 J=(D(1−D))²로 바꾸면 원 최적점은 0, 벌점 문제의 최적점은 0과 1이므로 1만 택한 수열도 반례다. 핵심은 위반량의 영집합이 실현 집합과 정확히 일치하고 위반량과 비용이 하반연속이어야 한다는 점이다. 이 요건들은 위의 콤팩트성 증명에 충분하다. 제약함수에 불연속이 있는 이 반례를 원문의 매끄러운 적용 사례에 대입하지 않는다.

구현에서 사용한 비용 적분과 벌점 적분의 누적 상태는 초기값 0과 적분함수를 시간 미분으로 두면 절대연속 해의 기본정리로 종말값이 정확히 그 적분이 된다. 증강 라그랑주 항은 승수 0에서 원래 벌점으로 환원된다. 세 예시의 임상 효과나 특정 프로그램에서 반환한 국소해가 전역해인지는 이 수학 명제의 결론에 포함되지 않는다.

### 시간 제약과 경계에서의 정당화

식 (12)–(13)의 엄격 부등식이 들어가는 누적 시간은 일반적으로 용량에 대해 연속일 필요가 없다. Dₙ→D일 때 거의 모든 t에서 N(t,Dₙ)→N(t,D)이면 1{N(t,D)<1.5} ≤ liminf 1{N(t,Dₙ)<1.5}이다. 경계에서 왼쪽은 0이다. 파투 보조정리에 따라 누적 시간은 하반연속이며 5일 초과량의 양의 부분 제곱도 하반연속이다. 정확히 5일인 경우 허용된다. 따라서 위의 콤팩트성 증명을 적용할 수 있다. 식 (14)는 구간 제약, 식 (15)는 연속 적분값에 대한 점 제약이다. 고정된 투여 시각에 상태가 뛰는 경우 각 연속 구간의 한쪽 극한과 실제 점 값을 구분하고 필요한 점별 조건을 따로 검사해야 한다. 불연속 해에 대해 적분만으로 모든 점을 제어한다고 가정하지 않았다.

형식증명에서 solution_exclusion은 연속인 벌점에 대해 더 직접적인 결론을 준다. 원 최적점 y보다 좋은 실현점이 없는 임의의 닫힌 집합 K 중 y와 동률인 실현점도 없는 것을 택한다. K 안에서 J≤J(y)인 부분이 비어 있지 않으면 그 위에서 벌점 최솟값은 양수다. 이 값으로 비용 격차의 상계를 나누면 그 문턱보다 큰 계수에서 모든 전역 최소점은 K 밖이다. K를 해집합의 임의의 열린 근방의 여집합으로 택하면 해집합 수렴이 된다. 여럿인 경우 연속인 벌점의 합에 가장 작은 가중치를 적용해 동일한 상계를 얻는다. 하반연속인 지속시간 제약의 처리는 별도 수학 논증이다.

## 조직 두께와 세포 층에 미치는 잡음의 영향 · `stochastic-dynamics-lineage-tissue-34dcdsb2018339`

[STOCHASTIC DYNAMICS OF CELL LINEAGE IN TISSUE HOMEOSTASIS](https://doi.org/10.3934/dcdsb.2018339) · [원문](https://pmc-oa-opendata.s3.amazonaws.com/PMC7141575.1/PMC7141575.1.xml) · [NIH iCite 인용 3회](https://icite.od.nih.gov/api/pubs?pmids=32269502)

Eqs. (1)–(19), boundary map and numerical projection.

Full moving boundary, three noise mechanisms, nonnegative cell fractions, transport, thickness and stratification statistics, no noise limit and projected discretisation.

잡음이 세포 층의 두께와 층화 유지에 미치는 영향은 무엇인가?

이동 경계의 좌표 변환 오류와 가산 잡음 절단의 편향을 확인했다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/TissueMovingEdge.lean) 범위는 망 좌표 연쇄법칙, 질량 합, 음수 사건의 예와 사영 정규화이다.
- [수치·기호 검증 (SymPy)](../certificates/stochastic-dynamics-lineage-tissue-34dcdsb2018339/verify.py) 범위는 이동 경계와 곡률, 동시 사영, 정규분포 부호 확률과 층화 예이다.

### 이동 경계에서의 보존식

식 (1)을 더하면 새로 생기는 총량이 ν₀C₀+ν₁C₁−d₂C₂이다. 식 (2)와 일치하므로 초기 합이 1이면 결정론적 수송에서 유지된다. z=H(t)X, H′=V(H,t), U(X,t)=C(H(t)X,t)이면 고정 z에서 ∂ₜC=Uₜ−XH′Uₓ/H이다. 따라서 물질 미분은 Uₜ+(V−XH′)Uₓ/H이다. 식 (16)–(17)의 X 누락은 X=0, H=2, H′=1, V=0이면 틀린 계수 −1/2를 준다. 실제 계수는 0이다. X=1에서는 둘 다 0이다. 두 번째 공간미분 계수는 1/H²이다. 이것은 인쇄식에 대한 감사다.

### 잡음과 수치적 사영

유한 격자의 한 갱신에서 가산 잡음의 표준편차가 양수면 갱신 전 자료를 고정해도 음수가 될 확률이 양수다. 평균이 0일 때는 1/2이다. 밀도에 비례하는 잡음은 그 밀도가 0이면 사라진다. 음수를 먼저 0으로 자르고 두 성분 합이 1을 넘을 때 두 값 모두 같은 원래 합으로 나누면 세 번째 성분도 비음수가 된다. 두 번째 분모에 첫 번째 갱신값을 넣으면 (1,1)이 (1/2,2/3)이 되어 조건을 위반한다. 두 부호가 대칭인 잡음도 절단 뒤 평균이 달라진다.

두께 변화율은 식 (2)의 공간 적분이다. 따라서 밀도의 사영이 두께 통계에 영향을 줄 수 있다. 균일한 양의 밀도이면 θ=0.8H이고 층화도는 0이다. 한 유형의 총량이 0이면 θ가 유일하지 않아 별도의 정의가 필요하다. 이 결과는 장기 시뮬레이션의 잡음별 비교를 증명하는 데 충분하지 않다.

세 종류 잡음의 상호작용이 장기 두께와 층화 통계에 주는 영향이 남았다.
