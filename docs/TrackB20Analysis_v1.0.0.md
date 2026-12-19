# Track B 20 · 약물 농도와 세포 운명 결정

각 항목은 공개 질문과 원문 수식을 기준으로 검토했다. 수학 모형의 성질을 다루며, 치료 지침이나 환자별 효과에 대한 결론은 제시하지 않는다. 완전 반증은 명시한 보편 명제에만 적용한다.

## P53NetworkStationarity · 암 억제 단백질 p53의 상호작용 순위

[mathematical-model-dynamic-protein-11552013358980](https://doi.org/10.1155/2013/358980) · 암 억제 단백질 p53의 상호작용 순위 · Figures 1–2 and equations 1–5 · [NIH iCite](https://icite.od.nih.gov/api/pubs?pmids=24454532) 인용 2회

**verified** · 논문이 정의한 연결망에서 표적 후보를 고르는 수리 문제를 재검증했다.

단백질 연결망에서 임의 보행의 장기 영향도와 HDAC1의 순위는 얼마인가? HDAC1은 단백질 9개 중 점유율이 두 번째다. 같은 연결망은 억제와 활성의 부호를 구별하지 못하므로 실험적 표적 효과를 뜻하지 않는다.

**Scope fixed before proof**  Uniform walk on the stated directed networks with S,T augmentation, toy and 11-node cases, transition convention, convergence from every start, normalization, all nine percentages and interpretation of HDAC1. Distinguish stationary score from causal pharmacology.

**전이 방향과 정규화.** 그림의 간선을 따라 출발점의 이웃에 동일 확률을 준다. 식 (2)는 행벡터에 오른쪽에서 작용한다. 가중치는 (18,6,6,8,9)이고 합 47로 나누면 전체 분포, 내부 합 20으로 조건화하면 (0.3,0.3,0.4)다. 식 (3)은 출발점이 열이다. 예를 들어 첫 행의 합은 1이 아니고 첫 열은 반올림 수치로 9×0.1111=0.9999다. 출발점별 정확한 역차수로 복구한 열확률행렬을 P라 놓으면 Pv=v이다. 순서대로 v는

    (6120882, 1765120, 1189500, 1244560, 2457760, 2315178,
     1220000, 987318, 1978620, 2023380, 3060441).

식 (4)는 이 벡터를 유클리드 길이로 나눈 값과 소수 넷째 자리까지 일치한다. 합이 1인 확률벡터는 v를 전체 합으로 나눈 값이다. S,T를 제외한 조건부 분포는 내부 합 15181436으로 나눈다. HDAC1 점유율은 2315178/15181436으로 1/9보다 크고 2457760/15181436보다 작다. 나머지 일곱 값은 모두 이보다 작다.

**모든 초기 분포에서의 수렴.** S에서 단백질과 T를 거쳐 S로, 나머지에서는 S와 단백질을 거쳐 S로 정확히 세 번 만에 갈 수 있다. 모든 양의 전이확률이 1/9 이상이므로 P³의 S행은 모든 열에서 c=1/729 이상이다. 각 열에서 같은 c만큼 S행을 빼면 남은 비음수 행렬의 열합은 1−c다. 합이 0인 분포 차에 대해 공통 부분은 소거되므로 1-노름은 세 단계마다 1−c배 이하가 된다. 한두 단계의 나머지도 노름을 늘리지 않는다. 예제도 전치 후 같은 증명이 된다. 기약성은 일반적 필요조건이 아니다. 두 상태에서 항상 첫 상태로 가는 사슬도 한 번에 유일한 분포에 도달한다.

**표적의 의미.** 연결 여부만 입력한 전이행렬은 모든 간선의 효과 부호를 바꾸어도 불변이다. 예컨대 양의 작은 개입 u에 대한 읽음값을 1+u와 1−u로 둔 두 모형은 이 전이 규칙과 동일하게 양립하고 변화 방향은 반대다. 따라서 연결망이 정하는 표적은 점유율에 따른 후보까지이며, 효과 방향은 이 정보로 식별할 수 없다. 이 결론은 원문의 수리적 순위 선택에 국한한다. 후속 대규모 네트워크 구축은 별도 제안이다.

**[형식증명 (Lean 4)](../lean/BioProblems/Proofs/P53NetworkStationarity.lean)**  11개 노드의 정확한 유량 평형과 분모, 순위 경계, 반올림과 정규화의 반례, 수축의 유일성 조건을 확인했다.

**[수치·기호 검증 (SymPy)](../certificates/mathematical-model-dynamic-protein-11552013358980/verify.py)**  예제와 실제 그래프의 전이확률, 3단계 하한, 식 (4)와 (5)의 각 자리 반올림 및 전체 순위를 대조했다.

저자의 수치 결과 재검증이며 새로운 생물학적 인과 추측의 해결로 세지 않는다.

## EpigeneticRenewalLaw · 줄기세포의 후성유전과 분화 균형

[dynamics-type-transition-mediated-230907356](https://arxiv.org/abs/2309.07356) · 줄기세포의 후성유전과 분화 균형 · G0 cell cycle, epiphi, numerical scheme, kinetic and parameter tables · [OpenAlex](https://openalex.org/W4388718771) 인용 14회

**partial** · 고정된 세포 환경에서 분열과 제거가 균형을 이루는 경계를 구했다.

분열 시 전달되는 후성유전 상태와 세포 수의 되먹임이 자가재생과 분화에 어떤 균형을 만드는가? 휴지기 줄기세포 수가 증가할 때 자손 수가 1 아래로 떨어지는 조건과 후성유전 상태 전달의 유효 범위를 구했다.

**Scope fixed before proof**  Two daughter cells, unit-square marks, conditional beta laws, SC, TA and terminal phenotypes, resting pool and cycle survival. Keep the division cap, numerical step, phenotypic switching, noise and reprogramming experiments distinct.

상태 v∈[0,1]에서 평균 φ=a+b·4v²/(1+4v²), 정밀도 m=60인 베타분포가 모든 v에서 정의될 필요충분조건은 b≥0일 때 a>0, a+4b/5<1이다. 양 끝을 대입하면 필요성이, 증가성에서 충분성이 따른다. 표의 a=.08, b=1과 민감도 범위 [.8,.9]는 적합하다. 각 표시의 조건부 분산은 φ(1−φ)/61이다. 양수 계수만으로 충분하지 않다. b=2이면 v=1에서 평균이 1을 넘는다.

표현형과 휴지기 수 Q를 고정한다. 진입률 p, 제거율 q, 시간 간격 h에 대해 (p+q)h≤1이고 p+q>0이면 선진입 확률은 ph를 공비 1−(p+q)h로 더한 p/(p+q)다. 둘 다 0이면 영원히 진입하지 않는다. 분열기 생존율 s를 곱하면 기대 딸세포 수는 2sp/(p+q)다. p=8/(200+Q), q=.01에서 1을 넘는 조건은 Q<1600s−1000이다. 등호는 대체, 반대쪽은 감소다. 연속시간 s=exp(−.0002·4), 표의 1/4시간 간격에서는 s=(1−1/20000)^16이고 후자 경계는 598과 599 사이에 있다. 딸세포가 반드시 줄기세포인 것은 아니다.

TA의 분열기 길이는 절반이고 분열 수 15부터 제거율이 무한대인 규칙은 사건 확률을 곱하기 전에 즉시 제거로 구현해야 한다. 의사코드의 사후 검사 >15만 사용하면 15에서 참이 되지 않는다. 다른 제한이 없다면 16번째 분열까지 일어나 최대 이진 계통 수가 32768에서 65536으로 바뀐다. 표와 일치시키려면 도달 시 ≥15를 먼저 검사한다. 말단 세포는 새 분열에 들어가지 않는다.

**[형식증명 (Lean 4)](../lean/BioProblems/Proofs/EpigeneticRenewalLaw.lean)**  베타분포 평균의 유효 범위와 최댓값, 대체율 부등식, 세포 수 문턱과 15회 경계의 차이를 증명했다.

**[수치·기호 검증 (SymPy)](../certificates/dynamics-type-transition-mediated-230907356/verify.py)**  조건부 평균과 분산, 대기 재귀식, 표의 16단계 생존율 및 경계 값을 계산했다.

**남은 필수 분기**  표현형 전환, 세포 수 되먹임, 잡음과 재프로그래밍을 합친 계통의 장기 평형과 전이 확률은 남아 있다.

## TacrolimusBindingCurvature · 이식 초기 타크로리무스 농도의 비선형성

[prospective-population-pharmacokinetic-har20221031969](https://doi.org/10.3389/fphar.2022.1031969) · 이식 초기 타크로리무스 농도의 비선형성 · Equations e1–e13, equ1–equ12, model comparisons · [NIH iCite](https://icite.od.nih.gov/api/pubs?pmids=36438793) 인용 13회

**partial** · 혈중 농도의 비선형성과 대사 기전의 식별을 구분했다.

관측된 전혈 농도만으로 약물 대사 자체의 비선형성을 구별할 수 있는가? 전혈 농도와 투여량의 포화 곡선은 적혈구 결합만으로 설명되는 곡선과 굽는 방향이 다르다. 농도 자료만으로 제거 기전을 하나로 정할 수 없다.

**Scope fixed before proof**  Nonnegative concentrations, positive capacity and half-saturation constants, measured covariates. Analyze both plasma and whole blood, binding, regression versus clearance, identifiability and the clinical data comparison.

공변량을 고정하고 식 (1), (11), (12)의 양의 계수를 V,K라 둔다. y≥0에서 D=Vy/(K+y)는 증가하고 엄격히 오목하며 0≤D<V일 때만 역 y=KD/(V−D)가 있다. 서로 다른 양의 y 두 개에서 y/D=K/V+y/V의 기울기와 절편은 유일하다. 식 (12)는 수술 후 날짜, 적혈구 용적률, 빌리루빈, 유전형과 병용약에 따라 K를 바꾼다. 따라서 6.46은 모든 관측에 공통인 절단점이 아니다.

식 (6)에서 혈장 x, 전혈 y=x+Bx/(L+x), B=HCT·Bmax≥0, L=K_D>0이다. 이 함수는 증가하고 B>0일 때 엄격히 오목하다. 역함수는 x²+(L+B−y)x−Ly=0의 유일한 비음수해이고 볼록하다. 혈장에 정비례하는 투여량이라면 전혈 대비 투여량은 볼록하므로 위의 오목 함수와 구간에서 일치하지 않는다. B=0은 선형이다. 반대로 숨은 유효 노출을 y/(K+y)로 두고 제거를 선형으로 해도 같은 D가 관측되므로 포화식 적합만으로 기전은 정해지지 않는다.

논의의 ‘K 이하에서는 비선형성의 영향이 없다’는 문장을 정확한 등식으로 읽으면 y=K/2에서 D=V/3과 원점 접선 V/2가 다르다. 실제 접선 대비 결손률은 y/(K+y)로 0에서만 사라진다. 결합의 반포화 계수 L과 투여량 회귀계수 K도 다르다. 이는 수리적 해석 범위에 관한 감사다.

**[형식증명 (Lean 4)](../lean/BioProblems/Proofs/TacrolimusBindingCurvature.lean)**  포화식의 역함수·상한, 절반 농도 아래의 엄격 부등식, 결합식의 접선 오차를 증명했다.

**[수치·기호 검증 (SymPy)](../certificates/prospective-population-pharmacokinetic-har20221031969/verify.py)**  각 곡선의 미분, 결합식의 이차방정식, 전형적 계수와 모형 외삽 경계를 검사했다.

**남은 필수 분기**  이식 환자에서 흡수·대사·결합의 기여를 따로 식별하고 실제 환자별 자료로 모형을 재비교하는 문제는 남는다.

## GranulocyteToxicityKernel · 항암제에 따른 과립구 감소의 시간 지연

[modelling-chemotherapy-granulopoiesis-s1291801401387](https://doi.org/10.1186/s12918-014-0138-7) · 항암제에 따른 과립구 감소의 시간 지연 · Equa–Equk and scenarios for G-CSF timing · [NIH iCite](https://icite.od.nih.gov/api/pubs?pmids=25539928) 인용 10회

**partial** · 독성이 나타나는 시간과 첫 주기 보정의 정확한 적용 범위를 구했다.

항암제의 지연 독성과 성장인자 투여 시점은 과립구 감소에 어떤 영향을 주는가? 4단계 지연을 통과하는 단위 입력의 평균 지연은 4/k, 순간 입력의 정점은 3/k다. 유한한 주입 시간은 정점을 더 늦춘다.

**Scope fixed before proof**  Unit-area finite pulses, four equal transit rates, drug-specific toxicity, cycle and first-cycle modifiers, nonnegative blood compartments. Retain full schedule-dependent outcomes, measured-data loss and growth-factor optimization.

식 Equb의 좌변 drug과 손실항 tox가 독립이면 같은 상태 0에서 k=1, tox=1일 때 손실이 −1이 된다. 첫 단계의 out(0)도 명시가 필요하다. 동일한 단계 상태를 z_i로 통일하고 out(0)=CHEMO=u, out(i)=kz_i로 둔다. 그러면 총 저장량의 변화는 u−kz₄이다. Equd의 폭 h>0인 펄스는 높이 1/h이고 면적 1이다. 임의의 비음수 입력과 영 초기조건에서 각 상태는 비음수다.

k>0일 때 단위 충격으로 z₁(0+)=1이고 z_i(t)=exp(−kt)(kt)^(i−1)/(i−1)!이다. 마지막 유출 g=k⁴t³ exp(−kt)/6의 적분은 1, 평균은 4/k, 분산은 4/k²이다. 누적 F는 1에서 네 상태의 합을 뺀 값이고 음의 시간에는 0이다. 폭 h인 입력의 유출은 [F(t)−F(t−h)]/h다. 0<t≤h에서 증가하고 이후 g(t)/g(t−h)=(t/(t−h))³ exp(−kh)가 무한대에서 1 미만으로 감소한다. 따라서 유일한 최고점은 h/(1−exp(−kh/3))다. k=0이면 유출은 0이고 전달되지 않은 양이 저장된다.

시간을 옮긴 펄스는 겹치더라도 더한다. Equg는 둘째 투여 시점 전의 유출에만 첫 주기 계수 f를 곱한다. 전후 누적량이 x,y이면 기여는 K(fx+y)이고 첫 입력 전체를 배율 처리할 때와 −K(f−1)y만큼 다르다. Equi의 유입을 I, 손실 계수를 a=1/T+Ψ로 놓으면 C(t)=C(0)exp(−∫₀ᵗa)+∫₀ᵗ I(s)exp(−∫ₛᵗa)ds다. 비음수 유입·초기량과 같은 T에서 독성을 점별로 키우면 이 해는 증가하지 않는다. 유입 자체가 달라지는 전체 조절망에는 바로 적용되지 않는다.

**[형식증명 (Lean 4)](../lean/BioProblems/Proofs/GranulocyteToxicityKernel.lean)**  지연 밀도의 도함수와 부호, 4단계 수지식, 기호 불일치와 첫 주기 꼬리의 오차를 증명했다.

**[수치·기호 검증 (SymPy)](../certificates/modelling-chemotherapy-granulopoiesis-s1291801401387/verify.py)**  각 단계의 미분방정식·초기조건, 누적량, 0~2차 적률, 직사각형 입력의 정점 식을 검사했다.

**남은 필수 분기**  다른 세포 구획과 성장인자 피드백, 위험군별 자료 적합 및 투여 시점 최적화의 전체 비교는 남는다.

## EpidermalCloneConditioning · 피부 세포의 모양과 살아남은 계통의 크기

[mechanical-control-fate-decisions-41467025628829](https://doi.org/10.1038/s41467-025-62882-9) · 피부 세포의 모양과 살아남은 계통의 크기 · Equations 1–5, clonal and fate analyses, Figs. 2–5 · [NIH iCite](https://icite.od.nih.gov/api/pubs?pmids=41006218) 인용 9회

**partial** · 살아남은 계통의 크기 공식을 중립과 소멸 경계까지 확장했다.

표피의 기계적 힘과 세포 모양은 분화 선택 및 장기 계통 성장과 어떻게 연결되는가? 분열 뒤 기저층에 남는 딸세포 수의 편향이 주어지면, 무조건 평균과 생존 계통의 평균을 정확히 구분할 수 있다.

**Scope fixed before proof**  Full vertex energy, active noise, extrusion, tension-dependent fate probabilities and surviving clone size including neutral, biased and degenerate fates. Keep the inferred shape relation and mouse comparison.

식 (1)과 (2)는 부피와 표면적의 이차 벌점 및 바닥 접촉면의 장력을 더한다. 나머지 값을 고정한 두 형상에서 장력이 T에서 T′으로 바뀔 때 에너지 차의 변화는 (T′−T)(A₁−A₂)다. 이것만으로 재배열 뒤의 운명 확률이 정해지지는 않는다. 식 (4)의 단위 방향 n에 대해 P=I−nnᵀ은 접공간 투영이다. 스트라토노비치 해석에서는 길이가 보존된다. 이토 해석에서 보정 없이 쓰면 제곱 길이의 표류가 2Dᵣ tr(PPᵀ)=4Dᵣ이다. 따라서 3차원에서는 −2Dᵣn의 표류를 더해야 한다. 계산 규약을 명시해야 하는 차이다.

식 (5)의 독립적인 일정률 분지 근사에서 두 딸, 한 딸, 0명의 기저층 잔류 확률을 각각 r(1+x), 1−2r, r(1−x)라 두자. 0≤r≤1/2, |x|≤1이고 Δ=2rx다. λ≥0에서 b=λr(1+x), d=λr(1−x)로 둔다. 첫 사건에 따라 소멸 확률 q는 q′=d−(b+d)q+bq², q(0)=0이다. 따라서 생존 p=1−q는 p′=(b−d)p−bp²이고 전체 평균 E의 미분은 (b−d)E다. 유한 시간에는 무사건 확률이 양수라 p>0이다.

b≠d이면 E=exp((b−d)t), p=(b−d)E/(bE−d)로 초기조건과 방정식을 만족한다. E/p가 바로 식 (5)다. b=d이면 E=1, p=1/(1+bt)이므로 평균은 1+bt다. 중립점에 식 (5)를 그대로 대입하면 0/0이다. b=0이면 생존 계통 크기는 1, d=0이면 순수 지수 증가다. b<d이면 장기 조건부 평균은 d/(d−b)로 수렴하나 유한 시간에는 그 값에 닿지 않는다. b>0인 경우 도함수 bE가 양수라 도달 가능한 평균 N에서 시간은 유일하며 비중립에서는 log((d+(b−d)N)/b)/(b−d)다.

**[형식증명 (Lean 4)](../lean/BioProblems/Proofs/EpidermalCloneConditioning.lean)**  분열 결과의 확률합과 부호, 식 (5)로의 환원, 생존 가중치와 시간 역산 조건을 증명했다.

**[수치·기호 검증 (SymPy)](../certificates/mechanical-control-fate-decisions-41467025628829/verify.py)**  생존 방정식과 초기조건, 중립·순수 증가·순수 감소 극한 및 방향 잡음의 투영행렬을 검사했다.

**남은 필수 분기**  정점 모형의 기계적 힘과 이탈이 실제 운명 확률을 결정하는 과정, 형상 공통 곡선과 동물 자료의 일치는 남아 있다.

## CytotoxicScheduleCriterion · 항암제의 분할 투여와 종양 억제

[chemotherapeutic-dosing-implicated-pha-s1092801795402](https://doi.org/10.1007/s10928-017-9540-2) · 항암제의 분할 투여와 종양 억제 · Equations 1–8, Selection between MTD and LDHF, Figs. 4–6 · [NIH iCite](https://icite.od.nih.gov/api/pubs?pmids=28861682) 인용 4회

**partial** · 같은 평균 노출에서 힐 반응의 우열이 바뀌는 정확한 경계를 구했다.

총량이 같은 두 투여 방식의 우열을 정상 농도와 반응 문턱의 비로 가릴 수 있는가? 농도를 일정하게 둘 때와 짧게 집중시킬 때의 평균 사멸률 차이는 반응 곡선의 기울기에도 의존한다.

**Scope fixed before proof**  Two logistic populations, transit stages, plasma and tumour PK. Equal total dose and horizon, strict 1% tumour-free time. Include Hill exponents 0.1 to 10, fractions 0 to 1, ratio .065 to 65, and the actual empirical schedule comparisons.

식 (6)과 (7)에서 혈장 농도는 투입률/V와 exp(−CL·t/V)의 합성곱, 종양 농도는 그 결과와 kₑ₀ exp(−kₑ₀t)의 합성곱이다. 두 속도가 k로 같으면 합성 핵은 kt exp(−kt)다. 초기농도 0에서 관찰 시점 H까지의 혈장 면적은 [총량−V Cₚ(H)]/CL이다. kₑ₀>0이면 종양 면적은 이 값에서 Cₜ(H)/kₑ₀를 뺀다. 총량이 같아도 끝의 잔량은 다를 수 있다.

식 (1),(4),(5)에서 두 증식 구획의 초기값 y는 각각 fᵤ,1−fᵤ이고 사멸률 h는 선형, 힐 반응을 각각 쓴다. A(t)=∫₀ᵗ(k_g−h(s))ds이면 해는 y exp(A(t))/[1+y(k_g/Smax)∫₀ᵗexp(A(s))ds]다. 0인 초기값도 포함한다. 식 (2),(3)의 세 구획 합은 선형 사멸 유입과 exp(−kt)(1+kt+(kt)²/2)의 합성곱이다. 따라서 W는 위 두 해와 이 합의 합이고 DTF=∫₀ᴴ 1{W(t)<.01}dt이다. 문턱과 같을 때는 포함하지 않는다. 식 (8)의 순간 사멸 유입과 실제 W의 소실은 지연 때문에 다르다.

무차원 평균 농도 x≥0를 고정하고 시간 비율 0<d<1에만 x/d인 사각형 노출과 비교한다. z=x^γ, w=d^γ, γ>0일 때, 일정 노출에서 집중 노출을 뺀 평균 힐 사멸률을 최대율로 나누면 z[(1−d)z+w−d]/[(1+z)(w+z)]이다. x=0 혹은 d=1이면 동률이다. x>0에서는 z가 (d−w)/(1−d)보다 크면 일정 노출이 크고, 작으면 반대다. γ≤1이면 항상 일정 노출 쪽이 크다. d=1/2, x=1/4에서 γ=1과 2는 반대 부호를 준다. 이 결과는 세포량 가중 전의 노출 비교다. 비율만으로 전체 DTF를 판정하지 않는다.

**[형식증명 (Lean 4)](../lean/BioProblems/Proofs/CytotoxicScheduleCriterion.lean)**  경계 양쪽과 등호를 포함한 인수분해, 전체 종양량 수지, 혈장 노출과 1% 미만의 엄격 경계를 증명했다.

**[수치·기호 검증 (SymPy)](../certificates/chemotherapeutic-dosing-implicated-pha-s1092801795402/verify.py)**  힐 지수에 따른 부호 역전, 증식 방정식 해, 지연 소실 분포, 같은 약동학 속도의 극한을 검사했다.

**남은 필수 분기**  농도비 0.065~65, 지수 0.1~10, 초기 비율 0~1에서 실제 투입 시간표별 DTF 우열과 약물별 자료 비교는 남는다.

## CortisolPumpCalibration · 코르티솔 주입 펌프의 약동학 보정

[modelling-hydrocortisone-pharmacokinet-eutics13060769](https://doi.org/10.3390/pharmaceutics13060769) · 코르티솔 주입 펌프의 약동학 보정 · Equations 1–11 and time-dependent model in Methods · [NIH iCite](https://icite.od.nih.gov/api/pubs?pmids=34064165) 인용 3회

**partial** · 주입 후 속도가 바뀔 때 과거 농도를 정확히 이어 주는 식을 구했다.

혈액 농도에서 흡수·제거 속도를 추정하고 시간에 따라 바뀌는 주입 모형을 보정할 수 있는가? 현재 속도를 과거 전체에 적용하면 농도가 불연속으로 변할 수 있다. 일정한 속도에서는 네 관측값으로 두 속도를 가릴 수 있는 조건을 구했다.

**Scope fixed before proof**  Positive rates, repeated or single input and initial baseline. Constant and time-varying rates, equal-rate limit, clearance history and reset, depot depletion, timing and measured least-square fit.

식 (3)~(8)의 단위 변환 h를 투입 시 저장 농도에 포함한다. 구간 시작 저장량 D, 혈중 C, 흡수 a>0, 제거 k>0, 길이 u에서 A=exp(−au), B=exp(−ku)다. 끝 상태는 (AD, BC+aD(B−A)/(a−k))이다. a=k이면 두 번째 성분은 B(C+aDu)다. 같은 속도에서는 구간 합성이 전체 전이와 같고 변할 때에는 순서대로 적용한다. 새 펄스는 저장량에만 더한다. 식 (1)에서 현재 속도를 과거 전체에 소급한 식은 근사일 수 있으나 정확한 전이는 아니다. 초기 저장량 0, C=1에서 같은 길이의 두 구간 제거 인자가 1/2와 1/4이면 정확한 값은 1/8이고 소급값은 1/16이다.

단일 입력 직후 추가 투입 없는 등간격 네 표본 x,y,z,w에서 A,B를 한 간격의 인자라 둔다. z=Ly−Px, w=Lz−Py, L=A+B, P=AB이다. xz−y²≠0이면 L=(xw−yz)/(xz−y²), P=(yw−z²)/(xz−y²)로 유일하다. 이차식의 두 근이 (0,1)에 있고 원래 초기식과도 맞아야 한다. 알려진 C≥0,D>0에 대해 속도를 바꾼 두 예측의 차는 (B−A)(C+D)라서 서로 다른 근의 역할도 정해진다. 중근은 (p+qj)A^j로 행렬식 −q²A²이다. 단일 지수처럼 행렬식이 0이면 이 역산은 쓸 수 없다. 이는 네 표본 사이에 속도가 바뀌는 실험의 식별성까지 보장하지 않는다.

식 (9)~(11)의 반지름은 저장량이 양수인 동안 r′=−v다. 0에서 흡수 흐름 3vr²π/75를 0으로 연장하고 다음 입력 때 다시 계산한다. 본문의 최대값 구간 0<x≤t−1은 첫 분에 비어 있다. 분 단위 격자에서 k₀를 후보에 포함하고, 두 번의 지연을 그대로 둘 때는 이미 정의된 K(j)=k₀C(j−1)/C(0)만 j≤t−1까지 사용한다. C(0)>0이 필요하다. 1260분의 정오 및 이후 1440분마다 최대값 기록을 비운다. 재설정 전 표본을 다시 쓰지 않는다. 식 (2)의 0부터 n까지 항을 그대로 센 산술평균의 분모는 n+1이다. n>0에서 n으로 나눈 값은 상수배여서 최소점은 같다.

**[형식증명 (Lean 4)](../lean/BioProblems/Proofs/CortisolPumpCalibration.lean)**  구간 합성, 속도 교환, 4점 재귀 계수, 교체 시 반례, 반지름 관계와 평균 오차의 분모를 증명했다.

**[수치·기호 검증 (SymPy)](../certificates/modelling-hydrocortisone-pharmacokinet-eutics13060769/verify.py)**  흡수·제거 방정식, 동일 속도 극한, 표본 행렬식, 시간 경계와 계산 반례를 검사했다.

**남은 필수 분기**  변동 속도를 쓰는 24시간 펌프 모형의 자료 기반 식별성, 최소제곱 해의 유일성과 개별 시계열 재현은 남는다.

## PsoriasisCommonFeedback · 건선의 IL-36 신호와 표피세포 증가

[dynamics-network-mediated-il-etp20241363791](https://doi.org/10.3389/fnetp.2024.1363791) · 건선의 IL-36 신호와 표피세포 증가 · Equations 1–6, Table 2, Figs. 2–5 and sensitivity analysis · [NIH iCite](https://icite.od.nih.gov/api/pubs?pmids=38883205) 인용 1회

**partial** · 공통 되먹임을 한 변수로 줄이고 정상상태의 안정성과 전환을 판정했다.

IL-36 신호에 따라 표피세포가 서서히 늘거나 급변하는 조건은 무엇인가? 표의 계수에서 힐 지수 1과 2는 정상상태가 하나이고 4는 세 개다. T세포 식에 곱해지는 f는 처음 순간 이후 표피세포에도 영향을 준다.

**Scope fixed before proof**  Positive basal sources, removal, half-saturation constants, Hill powers and nonnegative external production. Keep original macrophage equation, fixed macrophage reduction, bistability boundaries, parameter dependence and global sensitivity rankings.

식 (4)의 독립적인 대식세포 해는 M*+(M(0)−M*)exp(−γ_M t), M*=α_M/γ_M이다. 식 (6)의 순서를 D,K,T로 고정한다. H(x)=xⁿ/(1+xⁿ), B=β′H(M̄), c=(1,e,f)에서 x_i′=α_i+c_i z−γ_i x_i, z=B∏H(x_i)이다. 농도와 계수는 원문의 무차원화 이후 값이다. 양의 기저 유입·소실률과 n>0에서 해는 양의 영역으로 들어가며 위로도 유계다. B=0은 독립적인 선형식이다. c_i=0인 성분도 선형이고 평형값을 대입하면 된다.

**평형과 전환 조건.** B>0일 때 R(z)=z−B∏H((α_i+c_i z)/γ_i)의 (0,B) 안의 근과 평형은 일대일이다. 양 끝의 부호는 −,+이고 해석함수이므로 근은 유한하다. u=∇z일 때 야코비 행렬은 −diag(γ)+cuᵀ이다. 양의 성분에서는 대각 유사변환으로 −diag(γ)+vvᵀ, v_i=√(c_i u_i)가 된다. γ의 제곱근으로 합동변환하면 −I+wwᵀ이고 ‖w‖²=Σ c_i u_i/γ_i=1−R′이다. 따라서 R′>0이면 안정, R′<0이면 양의 고유값 하나, R′=0이면 영 고유값 하나다. R″≠0이고 B를 변화시키면 ∂R/∂B<0이므로 단순 접힘이다. 독립적인 M의 복원은 음의 고유값 하나만 보탠다.

**수렴.** 고정 대식세포와 양의 c에 대해 y_i=(γ_i x_i−α_i)/c_i라 놓으면 y_i′=γ_i(z−y_i)이다. 기저 유입 때문에 z는 결국 양의 하한을 가지므로 y 역시 양의 콤팩트 구간에 들어간다. h_i(y)=log H((α_i+c_i y)/γ_i), U=log B+Σh_i라 두고
V=Σ∫₁^{y_i} h_i′(s) log s ds−U²/2
를 택한다. 미분은 Σγ_i h_i′(y_i)(log y_i−log z)(z−y_i)≤0이고 평형에서만 0이다. 극한집합은 불변이고 그 위에서 V는 일정하므로 유한 평형 집합에 포함된다. 연속 궤적의 극한집합은 연결되어 단일점이다. 양의 M*로 수렴하는 원래 모형은 고정 M*의 V 미분에 적분 가능한 지수 감쇠 오차만 보탠다. 따라서 V는 극한을 가지며 시간 이동한 부분궤적의 극한은 고정 방정식을 따라 같은 논증이 적용된다.

**표의 값과 민감도.** 표 2에서 B=2, x=(5+5z,.2+4z,1+z)다. n=1이면 (.960,.970), n=2이면 (1.710,1.720)에 유일한 근이 있다. n=4 예에서는 (.001,.002),(.080,.082),(1.970,1.980)에 안정·불안정·안정 순으로 근이 있다. 이때 낮은 평형의 K는 4보다 작고 높은 평형은 4보다 크다. 각 구간은 분모가 양수인 다항식의 정확한 근 개수로 확인했다.

식 (6)에서 e는 K 식, f는 T 식의 계수다. 첫 순간 K′는 β′와 e를 교환해도 같다. 표 3처럼 독립이고 두 변수가 동일한 균일분포이면 이때 두 1차 분산 기여는 같다. f는 이 순간 K′에 없으나 P=H(M̄)∏H(x_i)라 놓으면 ∂K″/∂f=β′² e P ∂P/∂T>0이다. 양의 공통 초기 상태에서 f를 높이면 T가 먼저 증가하고, 양의 교차 미분에 의해 K도 엄격히 증가한다. 이는 두 해의 차를 구간 평균 야코비 행렬로 선형화하면 비음수 비대각항과 양의 T 강제항을 갖는 데서 따른다. 따라서 ‘영향 없음’을 정확한 항등식으로 일반화할 수 없다. 특정 시점의 민감도 추정치가 작다는 관찰 자체를 반증하지는 않는다.

**[형식증명 (Lean 4)](../lean/BioProblems/Proofs/PsoriasisCommonFeedback.lean)**  정상상태 환원, 안정성 행렬식의 부호, 에너지 감소, 초기 대칭과 다음 미분의 양의 차이를 증명했다.

**[수치·기호 검증 (SymPy)](../certificates/dynamics-network-mediated-il-etp20241363791/verify.py)**  유리수 구간별 슈투름 근 개수와 교차 방향, 야코비 행렬식, f가 두 번째 미분에 주는 양의 효과를 확인했다.

**남은 필수 분기**  전 시간의 분산 기여 순위, 논문의 매개변수 단면별 전환 영역 폭과 과도 반응의 정량 대조가 남아 있다.
