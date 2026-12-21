# BioProblems Track B 65 · 2026-12-21 · v1.0.0

등록된 질문과 가정을 유지했다. 기계 검증한 범위와 별도 논증을 구별한다. 인용은 달리 표시한 경우 외에는 NIH iCite 조회값이며 RCR은 분야 보정 상대 인용 비율이다. 임상 처방이나 인과 효과를 추정하는 자료가 아니다.

## 두 적혈구 집단의 수명 차이로 조혈줄기세포와 혈액의 혼합비를 환산하는 법 · [mathematical-modeling-erythrocyte-chim-101002ajh24449](https://bioproblems.org/api/problems/mathematical-modeling-erythrocyte-chim-101002ajh24449)

**완전 증명** · [원문](https://doi.org/10.1002/ajh.24449) · PMC5093908, Eqs. 1–4, Differential survival in S and non-S RBCs and Figs. S1–S2 · 인용 26 · RCR 0.74

**등록 수리 명제**  To address this issue, we developed a mathematical model describing aging and survival of sickle-susceptible and normal RBCs; the former can have a selective survival advantage leading to their overrepresentation.

**등록 질문**  To reverse the sickling phenotype, a certain proportion of corrected RBCs is necessary; the degree of HSC alteration required to achieve a desired fraction of corrected RBCs remains unknown.

**고정한 식**  rz₀=aX, zᵢ₊₁=(1−δᵢ)zᵢ | y=x/[x+ρ(1−x)] | x*=ρy/(1−y+ρy)

기존 식 3을 양 끝점까지 역으로 풀었다. 두 집단의 정상상태 생존합 비율을 알면 목표 적혈구 비율에 필요한 조혈줄기세포 비율이 유일하게 결정된다.

**형식증명 (Lean 4)**  임의 연령의 생존곱, 양의 ρ와 닫힌 구간 전체에서 등식 및 부등식의 양방향 역변환, 끝점, 속도 인자 누락과 지수 부호에 대한 반례 및 수정식. [명제](../lean/BioProblems/Statements/ErythroidAgeInverse.lean) · [증명](../lean/BioProblems/Proofs/ErythroidAgeInverse.lean)

**수치·기호 검증 (SymPy)**  목표 0, 30, 50, 70, 100%와 지수형·로그로지스틱형 합산 규약별 예측을 검사했다. [검증 코드](../certificates/mathematical-modeling-erythrocyte-chim-101002ajh24449/verify.py) · [인증서](../certificates/mathematical-modeling-erythrocyte-chim-101002ajh24449/certificate.json)

**별도 수학 논증**

식 1–2에서 같은 양의 유입 계수 a와 이동률 r을 쓰고, 집단 j의 첫 생존율 Sⱼ₀=1, 다음 생존율 Sⱼᵢ₊₁=Sⱼᵢ(1−δⱼᵢ)로 둔다. 귀납하면 zⱼᵢ=aXⱼSⱼᵢ/r이다. 공통 관측 연령에서 Lⱼ=ΣSⱼᵢ가 양의 유한값이면 ρ=L_S/L_non-S이다. 유한 합에서 그대로 계산하고 무한 합은 양의 분모가 있는 극한으로 옮긴다. 전체 줄기세포 수가 양수일 때 non-S 비율 x가 만드는 y는 식 3이다. x=0에는 원식의 연속 확장값 0을 쓴다. y의 도함수는 ρ/[x+ρ(1−x)]²>0이다. 역식 분모와 분자의 차는 1−y이므로 x*는 [0,1]에 속하고 y 이상을 얻는 필요충분조건은 x≥x*이다. ρ가 알려지지 않으면 내부 목표마다 ρ에 따라 다른 x*가 나온다. 생존합이 한쪽에서 0이면 관측되는 집단만 남고 둘 다 관측되지 않으면 비율이 정의되지 않는다. 발산하는 합은 유한 정상상태라는 전제에서 제외된다.

지수 생존 Sᵢ=exp(−αi)는 δ=1−exp(−α)와 대응한다. A=exp(α_non-S), B=exp(α_S)일 때 0세부터 합하면 기하급수로 ρ=(1−1/A)/(1−1/B)이다. 평균 14.94와 4.76을 대입하면 수정값 약 0.3417은 원문의 0.342와 일치하고 인쇄된 식은 약 0.2566이다. 형상 2의 로그로지스틱 분포에서는 Sᵢ=T²/(T²+i²)다. sinh(πT)/(πT)=∏ₙ≥₁(1+T²/n²)의 로그미분으로 0세 포함 합은 (1+πT coth(πT))/2이다. 중앙값 10.33과 2.25에서 0세 포함 비율은 약 0.2412이고 양쪽에서 0세를 빼면 약 0.1929로 보고값 0.193과 일치한다. 동일한 연령 기준인지 계산 코드만큼은 확정할 수 없다. 특정 치료의 성공률은 이 역문제의 변수가 아니다.

**오식 감사**  첫 연령의 정상상태에 r로 나누기가 필요하다. r=2, aX=1에서 1 대신 1/2이다. 식 4의 A/B는 B/A로 고쳐야 한다. A=2, B=4에서 인쇄식 1/6과 직접 합 2/3이 갈린다.

**문제 분해 (로드맵)**  등록 질문에 필요한 분기를 모두 다루었다.

원문 파일 SHA-256  `0c6d115d0e307051abf0110e13278e364dbfabfc2b496906dfedc31b07d20e26`

## 미세전이 모형의 압력과 면역세포 유입 신호를 구별하는 조건 · [multiscale-model-immune-surveillance-4154002400472z](https://bioproblems.org/api/problems/multiscale-model-immune-surveillance-4154002400472z)

**부분 해결** · [원문](https://doi.org/10.1038/s41540-024-00472-z) · PMC11614875, multiscale model, pressure-dependent S transition, velocity and recruitment equations · 인용 22 · RCR 2.53

**등록 수리 명제**  We investigated this process by creating a multiscale mathematical model to study the interactions between the immune system and the progression of micrometastases in general epithelial tissue.

**등록 질문**  While CPDTs could enable clinicians to systematically dissect the complexity of cancer in each individual patient and inform treatment choices, our work shows that key challenges remain before we can reach this vision.

**고정한 식**  P=rΔt max(0,1−p/pmax) | q=clip((ρ−ρmin)/(ρsat−ρmin)) | v=s((1−b)ξ+bB)/‖(1−b)ξ+bB‖

압력에 따른 세포주기 진입 확률의 허용 시간 간격과 이동 방향이 사라지는 조건을 구했다. 면역세포 유입 총량만으로 국소 신호장을 구별할 수 없다.

**형식증명 (Lean 4)**  포화 함수의 범위와 다른 두 입력장의 같은 합, 혼합 벡터 노름의 하한과 진입 확률에 대한 시간 부등식. [명제](../lean/BioProblems/Statements/PressureRecruitment.lean) · [증명](../lean/BioProblems/Proofs/PressureRecruitment.lean)

**수치·기호 검증 (SymPy)**  반대 방향의 상쇄, 시간 원점에서 연속 위험률과 이산 확률의 기울기, 두 구획의 적분 일치를 계산했다. [검증 코드](../certificates/multiscale-model-immune-surveillance-4154002400472z/verify.py) · [인증서](../certificates/multiscale-model-immune-surveillance-4154002400472z/certificate.json)

**별도 수학 논증**

p≥0, pmax>0, r,Δt≥0에서 최대 확률은 p=0의 rΔt이므로 모든 압력에 유효할 필요충분조건은 rΔt≤1이다. r=0이면 제한이 없다. rΔt>0일 때 0<P≤rΔt이면 p=pmax(1−P/(rΔt)), P=0이면 p≥pmax 전체다. 일정한 위험률 λ를 적분한 확률 1−exp(−λΔt)는 선형식과 1차까지만 같다. 단위 방향 ξ,B에 대해 혼합 노름 제곱은 (1−2b)²+2b(1−b)(1+ξ·B)이다. 0≤b≤1에서 b=1/2이고 두 방향이 정반대일 때만 0이다. B 자체를 만드는 가중 기울기 합도 0이면 정규화가 불가능하다. ρsat>ρmin일 때 유입량은 유입률×Δt×∫q이고 0과 유입률×Δt×부피 사이이다. 같은 부피의 두 구역에 q=(0,1) 또는 (1/2,1/2)를 배치하면 양쪽에서 총량은 같다.

**오식 감사**  정규화 분모가 0인 경우와 시간 간격의 제약을 분리했다. 구현에서의 처리 여부는 미확정이다.

**문제 분해 (로드맵)**  공간별 종양·면역 상호작용과 시간 자료를 결합했을 때의 개별 모수 식별 및 예측 성능이 남는다.

원문 파일 SHA-256  `ef8e70f839af8c119db33dd8cf7394871451dd5d73061f96c358e313e84b9a8d`

## 전립선암 골전이 모형에서 세포 반응 확률이 유효한 범위 · [size-matters-metastatic-cluster-s1153801804164](https://bioproblems.org/api/problems/size-matters-metastatic-cluster-s1153801804164)

**부분 해결** · [원문](https://doi.org/10.1007/s11538-018-0416-4) · PMC6482048, HCA methods, three probability functions after the TGFβ, RANKL and BDF equations · 인용 11 · RCR 0.38

**등록 수리 명제**  Prostate cancer to bone metastasis is an important, yet poorly understood, process that is difficult to explore with experimental techniques alone.

**등록 질문**  Prostate cancer to bone metastasis is an important, yet poorly understood, process that is difficult to explore with experimental techniques alone.

**고정한 식**  w=−Log x | pdiv=D(1−10/w) | psurv=S·10/w

두 분열식과 생존식의 확률 허용 범위를 구했다. 입력이 0과 1 사이라는 가정만으로는 확률이 성립하지 않는다.

**형식증명 (Lean 4)**  분열과 생존 계수의 경계, w=1 반례, 포화 보정이 여사건 관계를 보존한다는 정리. [명제](../lean/BioProblems/Statements/BoneLogProbabilities.lean) · [증명](../lean/BioProblems/Proofs/BoneLogProbabilities.lean)

**수치·기호 검증 (SymPy)**  합이 1인 계수와 w=1,10,20에서의 보정값, 생존 기준의 정확한 차이. [검증 코드](../certificates/size-matters-metastatic-cluster-s1153801804164/verify.py) · [인증서](../certificates/size-matters-metastatic-cluster-s1153801804164/certificate.json)

**별도 수학 논증**

로그 밑을 1보다 크게 두고 각각의 정규화 입력 x∈(0,1)을 사용한다. 두 계수는 같은 x에서는 합이 1이고 동시 유효 조건이 w≥10이다. 0≤D,S≤1에서 D>0이면 분열 확률에 w≥10이 필요충분하고 D=0이면 항상 0이다. 생존 확률에는 w≥10S가 필요충분하다. x=1은 특이점이고 x→0에서는 계수가 1과 0으로 간다. 서로 다른 입력과 기본 확률이 적용된 최종 반응들이 여사건이라는 뜻은 아니다. 공통 계수 z=10/w를 [0,1]로 잘라 그 값과 1에서 뺀 값을 쓰면 허용 범위에서는 원식과 일치한다.

**오식 감사**  인쇄된 계수는 w=1에서 −9와 10이다. 유효 영역을 제한하거나 포화시키면 이 문제가 해소된다. 실제 모의실험에서 이 입력에 도달했다는 증거는 없다.

**문제 분해 (로드맵)**  골전이 미세환경의 상호작용으로부터 공간 패턴이 생기는 기전과 허용 영역의 동역학적 불변성이 남는다.

원문 파일 SHA-256  `580ec3cbf98ae4986b6dd187194e0c1f0e5a14ca84f24bf76fab87a680404970`

## 암세포 표현형의 다양성을 변화시키는 이동과 선택의 기여도 · [integrative-phenotype-structured-parti-41540025005024](https://bioproblems.org/api/problems/integrative-phenotype-structured-parti-41540025005024)

**부분 해결** · [원문](https://doi.org/10.1038/s41540-025-00502-4) · PMC11885588, population balance derivation and E, H, M subpopulation integrals · 인용 7 · RCR 2.43

**등록 수리 명제**  Here, using Cell Population Balance model, we capture the dynamics of cell density along E-M phenotypic axis resulting from interplay between-(a) intracellular regulatory interaction among biomolecules, (b) cell division and death and (c) stochastic cell-state transition.

**등록 질문**  However, it remains unclear how different intra- and inter-cellular processes shape the dynamics of E-M heterogeneity.

**고정한 식**  ∂t u+div(fu)=gu+∫[M(y,z)u(z)−M(z,y)u(y)]dz | g=r−dρ | p′=p(1−p)(r−s)−ap+b(1−p)

표현형 분산의 변화를 이동·선택·상태 전환으로 분리했다. 한 시점의 구성비와 변화율로는 선택과 전환을 구별할 수 없다.

**형식증명 (Lean 4)**  정규화 항등식, 점프에 의한 제곱편차 변화량, 두 상태의 분산과 동일한 구성비 변화를 주는 연속 모수족. [명제](../lean/BioProblems/Statements/PhenotypeVarianceBalance.lean) · [증명](../lean/BioProblems/Proofs/PhenotypeVarianceBalance.lean)

**수치·기호 검증 (SymPy)**  재분배 질량 보존, 분산의 시간 미분과 두 기전의 상쇄를 대조했다. [검증 코드](../certificates/integrative-phenotype-structured-parti-41540025005024/verify.py) · [인증서](../certificates/integrative-phenotype-structured-parti-41540025005024/certificate.json)

**별도 수학 논증**

총량 ρ=∫u>0, 평균 m=E[y], E는 u/ρ에 대한 기댓값이다. 무유출 경계와 적분 가능성 아래 전환항의 두 변수를 바꾸면 ρ′=ρE[g]이다. 임의의 매끄러운 시험함수 φ에 대해 부분적분과 몫 미분으로 E[φ]′=E[fφ′]+Cov(φ,g)+E_z∫(φ(x)−φ(z))M(x,z)dx를 얻는다. 평균에는 φ=y를 쓰고 분산에는 φ=(y−m)²을 쓴다. m의 미분항은 E[y−m]=0으로 사라진다. 따라서 분산 변화율은 2Cov(y,f)+Cov((y−m)²,g)+E_z∫[(x−z)²+2(z−m)(x−z)]M(x,z)dx이다. 두 상태에서 첫 비율 p와 전환율 a,b를 쓰면 분산은 p(1−p)(x−y)²이다. 고정 p에서 r에 h, a에 (1−p)h를 더하면 p′가 보존된다. h≥0이면 음이 아닌 전환율을 유지한다. 이 모호성은 순간 관측에 국한된다.

**오식 감사**  점프 길이의 제곱 외에 현재 평균에 대한 교차항이 필요하다. 원문의 기호 오식은 확인되지 않았다.

**문제 분해 (로드맵)**  연속 표현형 분포 전체와 세 아집단의 시간 경로를 설명하는 모수 분해 및 실제 기전의 구별이 남는다.

원문 파일 SHA-256  `5963f30d02084f5722d61830e6221b46edbd3242dd18ef0a9d2cfe6f1a1b4dd7`

## 저산소 종양 모형에서 일시적 반응과 장기 소멸을 가르는 조건 · [predicting-response-combination-evofos-3934mbe2023783](https://bioproblems.org/api/problems/predicting-response-combination-evofos-3934mbe2023783)

**부분 해결** · [원문](https://doi.org/10.3934/mbe.2023783) · PMC10703000, Eqs. 2.1–2.2, hypoxia and combination treatment model · 인용 3 · RCR 0.34

**등록 수리 명제**  The goal of this study is to develop a mathematical model that captures the interaction between evofosfamide, immunotherapy, and the hypoxic landscape of the tumor in the treatment of tumors.

**등록 질문**  However, the mechanisms behind the interaction between the tumor microenvironment in the context of oxygenation (hypoxic, normoxic), immunotherapy, and tumor cells are not fully understood.

**고정한 식**  T′=T(k−B(t)V) | V′=A(t)(1−V)−mTV | (T*,V*)=(a(b−k)/(mk),k/b)

유한 횟수의 지수 감쇠 자극에서 장기 거동을 분류했다. k<b이면 초기 산소 상태마다 소멸과 무한 성장을 가르는 초기 종양량이 유일하다.

**형식증명 (Lean 4)**  극한 양의 평형과 음의 행렬식, 감쇠항을 포함한 정지점 곡률식과 두 종양량 비의 로그 미분 부호. [명제](../lean/BioProblems/Statements/OxygenTumourThreshold.lean) · [증명](../lean/BioProblems/Proofs/OxygenTumourThreshold.lean)

**수치·기호 검증 (SymPy)**  야코비 행렬식, 경계 방향, 정지점과 순서 비교식을 독립적으로 계산했다. [검증 코드](../certificates/predicting-response-combination-evofos-3934mbe2023783/verify.py) · [인증서](../certificates/predicting-response-combination-evofos-3934mbe2023783/certificate.json)

**별도 수학 논증**

원식에서 A=a+산소 회복 자극, B=b+면역 자극이며 a,b,k,m은 양수다. 자극은 유한 시점에서 더해지는 음이 아닌 지수 감쇠항이다. V=0,1에서 흐름은 안쪽을 향한다. T=0은 불변이고 T₀>0이면 T는 양수이고 유한 시간에 폭주하지 않는다. T가 L∈[0,∞]로 수렴하면 V 방정식을 상하의 상수 계수 방정식과 비교하여 V→a/(a+mL)을 얻는다. L=∞에서는 이 값을 0으로 읽는다. k≥b이면 T≥T₀ exp(−∫₀^∞(B−b))>0이다. 그러면 V의 상극한은 1보다 작으므로 결국 T의 로그 미분이 양의 상수보다 커져 T→∞이다.

k<b라 하자. 마지막 자극 이후 정지점에서 (log T)″=kmT−A(B−k)−B′k/B이다. 이 부호를 가르는 T값은 T*로 수렴한다. 임의로 늦게 극대·극소가 교대로 나타나면 극대는 T*+o(1) 이하이고 극소는 T*−o(1) 이상이므로 T→T*이다. 그렇지 않으면 결국 단조여서 확장 실수 극한이 있다. 유한 양의 극한은 로그 미분의 극한이 0이어야 하므로 T*뿐이다. 평형의 행렬식은 −a(b−k)이다.

초기 V를 고정한다. k/b<v<1 및 작은 ℓ>0에서 a(1−v)>mℓv이면 T≤ℓ,V≥v가 소멸을 보장한다. T₀=0 궤적이 이 조건의 엄격한 영역에 들어가므로 작은 양의 초기값도 들어간다. 반대로 0<w<k/sup B이고 H가 충분히 커 sup A(1−w)<mHw이면 T≥H,V≤w는 성장을 보장한다. T≥T₀ exp(−t sup B)이므로 첫 단위 시간 내내 T를 임의로 크게 유지할 수 있고 V′≤sup A−mTV로 V를 w 아래로 내릴 수 있다. 두 집합은 엄격한 영역 진입과 유한 시간 연속의존성으로 열린다. 두 해에서 큰 T가 작은 V를 유지한다. 실제로 같은 V에서 큰 T 쪽의 V′가 작고, 이 순서에서 큰 T 대 작은 T의 비가 감소하지 않는다. 서로 다른 두 초기값이 같은 양의 T*로 갈 수 없다. 양의 반직선의 연결성과 순서에 의해 두 열린 영역 사이에 정확히 하나의 임계값이 남는다. 이 장기 분류는 별도 해석 논증이다.

**오식 감사**  자극이 남은 동안에는 B′항이 포함된다. 장기 경계를 유한 시점 반응으로 곧바로 해석할 수 없다. 원식 오식은 확인되지 않았다.

**문제 분해 (로드맵)**  관측되는 유한 시간의 산소화·면역 상호작용을 유일하게 설명할 수 있는지와 기전의 실증 문제가 남는다.

원문 파일 SHA-256  `2ebff3531e8d48cb5262eac8492cb421ee1beb43b68ebc4ba2250a10841e6f21`

## 약물 용출 농도가 한 번 정점을 찍고 감소하는 정확한 조건 · [kinetic-model-describing-spring-eutics18101334](https://bioproblems.org/api/problems/kinetic-model-describing-spring-eutics18101334)

**부분 해결** · [원문](https://doi.org/10.3390/pharmaceutics18101334) · PMC13708321, Eqs. 1–9, intact formulation and model validity §4.1 · 인용 0 · 최근 원고, RCR 미제공

**등록 수리 명제**  Background/Objectives: Enhancing the bioavailability of active pharmaceutical ingredients (APIs) with low solubility -classified under the Biopharmaceutics Classification System (BCS) as class II and class IV -is a major challenge in pharmaceuticals development.

**등록 질문**  Background/Objectives: Enhancing the bioavailability of active pharmaceutical ingredients (APIs) with low solubility -classified under the Biopharmaceutics Classification System (BCS) as class II and class IV -is a major challenge in pharmaceuticals development.

**고정한 식**  T′=−aT, I′=aT−bI | X′=bI−cX+dC, C′=cX−dC | h′+(c+d)h=J′+dJ, h=X′, J=bI

초기에 모두 온전한 제형에 있을 때 방출률 a,b>0에서 용출량이 유한 시점에 유일한 정점을 갖는 필요충분조건은 c>0과 d<min(a,b)이다.

**형식증명 (Lean 4)**  총량 보존, 도함수 방정식으로의 소거, 완만한 결정화만으로는 부족한 반례의 부호와 같은 속도 사례의 양의 정지점 유일성. [명제](../lean/BioProblems/Statements/DissolutionSinglePeak.lean) · [증명](../lean/BioProblems/Proofs/DissolutionSinglePeak.lean)

**수치·기호 검증 (SymPy)**  행렬 역변환으로 전달함수와 a,b 교환 대칭, 같은 속도의 도함수와 단조 반례의 강제항을 확인했다. [검증 코드](../certificates/kinetic-model-describing-spring-eutics18101334/verify.py) · [인증서](../certificates/kinetic-model-describing-spring-eutics18101334/certificate.json)

**별도 수학 논증**

초기 T=1, 나머지는 0이고 모든 속도가 음이 아니라고 하자. a 또는 b가 0이면 용출이 없고 c=0이면 X는 감소하지 않는다. a,b,c>0에서 m=min(a,b), M=max(a,b)로 두자. J=ab(exp(−mt)−exp(−Mt))/(M−m)이고 같은 속도이면 a²t exp(−at)이다. 따라서 J′/J는 −m+(M−m)/(exp((M−m)t)−1) 또는 −m+1/t로 양의 무한대에서 −m까지 엄격히 감소한다. h(0)=0이고 exp((c+d)t)h의 미분은 exp((c+d)t)(J′+dJ)이다. d≥m이면 계속 양수다. d<m이면 미분이 한 번 양에서 음으로 바뀐다. c+d≥m이면 뒤쪽 음의 적분이 음의 무한대로 발산한다. c+d<m이면 부분적분 결과 전체 적분은 −c∫₀^∞exp((c+d)t)J dt<0이다. 따라서 h는 양의 시각에서 정확히 한 번 0을 지나 감소 방향으로 바뀐다. T,I→0이고 X′=J+d(1−T−I)−(c+d)X이므로 X→d/(c+d)이다. 전달함수 ab(z+d)/[z(z+a)(z+b)(z+c+d)]는 두 방출 단계를 구별하지 못한다.

**오식 감사**  느린 결정화라는 서술을 충분조건으로 읽으면 a=b=1,c=1/2,d=2에서 강제항이 (1+t)exp(−t)>0이라 반례다. 보정 조건은 위와 같다. a=b=1,c=d=1/2라면 h=exp(−t)(t−t²/4)로 정점은 t=4이다.

**문제 분해 (로드맵)**  초기 성분이 섞인 일반 제형과 용출에서 실제 생체이용률로 이어지는 문제는 남는다.

원문 파일 SHA-256  `d48cb385d21f2972a3a81b737e9ffa9e2035a9b763020dcd379eb70746c83af9`

