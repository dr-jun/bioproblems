# BioProblems Track B 57 · 2026-12-21 · v1.0.0

등록된 질문과 가정을 유지했다. 기계 검증한 범위와 별도 논증을 구별한다. 인용은 달리 표시한 경우 외에는 NIH iCite 조회값이며 RCR은 분야 보정 상대 인용 비율이다. 임상 처방이나 인과 효과를 추정하는 자료가 아니다.

## 줄기세포 운명 스위치의 안정 평형 개수 · [monostability-bistability-biological-s-210404227](https://bioproblems.org/api/problems/monostability-bistability-biological-s-210404227)

**완전 증명** · [원문](https://arxiv.org/abs/2104.04227) · arXiv:2104.04227v1, Intro main theorem, Preliminary results system, At_most_bistability.tex theorem and curvature criterion · 인용 Crossref 5 (10.1007/s00285-021-01687-y)

**등록 수리 명제**  In this paper, we focus on simple ODE systems modeling two molecules which each negatively (or positively) regulate the other.

**등록 질문**  However, extensive numerical simulations have led systems biologists to conjecture that in the vast majority of cases, there cannot be more than two stable points.

**고정한 식**  x′=αf(y)−x, y′=βg(x)−y | F(x)=αf(βg(x)) | B(f)=3(f″)²−2f′f‴

원고가 정식화한 같은 방향의 두 조절 함수와 곡률 가정에서 안정 평형은 최대 두 개다. 원 논문 정리의 독립 재증명이다. 임의의 조절 함수에 대한 빈도 주장은 아니다.

**형식증명 (Lean 4)**  합성의 곡률 항등식과 엄격 볼록성에서 기울기 조건을 얻는 과정, 평균값 정리로 네 고정점을 배제하는 과정, 세 점 중 가운데 기울기가 1을 초과함을 증명했다. 감소·증가 함수 모두에 적용된다. 증인 F(x)=2−1/(2(1+x)²)는 g(x)=x, α=β=1인 경우다. [명제](../lean/BioProblems/Statements/LineageSwitchCurvature.lean) · [증명](../lean/BioProblems/Proofs/LineageSwitchCurvature.lean)

**수치·기호 검증 (SymPy)**  두 도함수 부호에서 곡률식을 미분했고, 분수함수 반례와 기울기 1인 임계 사례를 계산했다. [검증 코드](../certificates/monostability-bistability-biological-s-210404227/verify.py) · [인증서](../certificates/monostability-bistability-biological-s-210404227/certificate.json)

**별도 수학 논증**

양의 α, β, 비음수 입력과 출력, 같은 부호의 영이 아닌 도함수, C³ 함수, 적어도 한 함수의 유계성을 유지한다. 원고의 주정리대로 두 역제곱근이 볼록하고 적어도 하나가 엄격 볼록하다고 한다. 평형은 F(x)=x 와 y=βg(x)에 일대일 대응한다. H(f)=|f′|^(−1/2)라 쓰면 H″=H B(f)/(4 f′²)이다. 엄격 볼록은 B가 모든 점에서 양수여야 한다는 뜻이 아니다. B≥0이고 어떤 열린 구간에서도 항등적으로 0이 아니면 충분하고 필요하다. 양의 배율은 이 조건을 보존한다. U=αf, V=βg로 놓으면 B(U∘V)=(B(U)∘V)(V′)^4+(U′∘V)²B(V). V는 열린 구간을 열린 구간으로 보내므로 합의 양쪽이 어떤 구간에서 동시에 항등적으로 소실될 수 없다. 따라서 H(F)는 엄격 볼록하다.

연속한 두 고정점 사이에는 F′=1인 점이 있다. 네 고정점이 있으면 H(F)가 세 곳에서 1이 되어 엄격 볼록성과 모순이다. 세 고정점이 있으면 가운데 점 양쪽에서 H(F)=1인 두 점을 얻는다. 따라서 가운데에서 F′>1이다. 야코비 행렬의 특성식은 (λ+1)²−F′이고 양의 고유값이 있으므로 가운데 점은 불안정하다. x=0도 왼쪽 끝점으로 허용된다. 가운데는 x>0이며, y=0은 엄격 단조 비음수 함수의 내부에서 불가능하다. 외곽의 중근이 안정한지 판정하지 않아도 상계는 그대로다. 별도 오목 가정에서도 같은 합성식으로 H(F)가 엄격 오목하다. 양의 오목 함수는 반직선에서 감소할 수 없어 F′는 엄격 감소한다. F(0)≥0, F 유계이므로 양의 근은 최대 하나이며 0과 양의 근이 공존하면 F′(0)>1이고 0은 양의 사분면에서 불안정하다. 감소 함수 쌍은 F(0)>0이다. 증가 함수 쌍의 0 평형에서는 야코비 행렬의 불안정 고유벡터가 양의 방향이고 국소 불안정 다양체의 한쪽이 사분면 안에 있다.

**오식 감사**  공개 원고 At_most_bistability.tex 첫 요약식의 계수 1은 본문 유도식의 3/2와 다르다. f=1+1/(1+x)는 역제곱근이 선형인데 x=0에서 6>4다. 2f′f‴≤3(f″)²로 고치면 등호다. 출판본에 같은 오식이 있다고 단정하지 않는다.

**문제 분해 (로드맵)**  등록 질문에 필요한 분기를 모두 다루었다.

원문 파일 SHA-256  `dbe189ca6c63374b17702a668b3d544a7be5e6c9ee153f1bf26687cb965265a7`

## 원형탈모 청구 통계로 실제 발생 추세를 알 수 있는 범위 · [trends-prevalence-incidence-alopecia-rmatol20230002](https://bioproblems.org/api/problems/trends-prevalence-incidence-alopecia-rmatol20230002)

**부분 해결** · [원문](https://doi.org/10.1001/jamadermatol.2023.0002) · PMC9979012, Methods Prevalence and Incidence, incidence cohort Table, Results by subgroup, Limitations · 인용 84 · RCR 12.92

**등록 수리 명제**  For the nationwide US AA and AT/AU cohort epidemiology framework (Mostaghimi et al. 2023, Methods 'Measures and Outcomes: Prevalence and Incidence', Results, and Incidence Cohort Table): (1) prove the steady-state prevalence–incidence–duration identity P = I·D / (1 + I·D), its rare-disease upper bound P ≤ I·D, exact prevalence-odds identity P/(1-P) = I·D, exact relative approximation error (I·D - P)/(I·D) = P, exact duration inversion D = P/(I·(1-P)) ≥ P/I, exact HasDerivAt sensitivities ∂P/∂I = D/(1+I·D)² and ∂P/∂D = I/(1+I·D)², strict monotonicity, and implied duration/error bounds (<0.25% error for AA, <0.02% for AT/AU) on published 2016–2019 rates; (2) prove strict AA vs AT/AU ordering, faster relative AT/AU prevalence growth (7/12 > 23/199), uniform demographic/regional prevalence-ratio and incidence-rate-ratio dominance across all published 2016–2019 ranges (female > male, adults > children, Northeast > other regions, ages 12–17 > 0–5, ages 18–44 > ≥65), monotonic female-share decline, and a formal counterexample + unique correction for a published arithmetic erratum in the 2018 Table column (printed Female 8,998 + Male 5,374 = 14,372 ≠ 14,231 total, +141 surplus and 37.76% ≠ 36.8%, whereas the unique consistent Male count 5,233 = 14,231 - 8,998 yields 36.77% matching the printed 36.8%); (3) prove exact subtype rate additivity (AA = AT/AU ⊔ Non-AT/AU), exact ACS-weighted and crude person-year pooling convex-hull bounds with strict interiority under heterogeneous strata, and the exact non-case survival factorization 1 - PR = (1 - C_prior/N)·(1 - IR) and washout denominator-shrinkage bound C_inc/N ≤ IR of the paper's 2-year lookback / 1-year washout cohort definitions.

**등록 질문**  Quantifying true community-wide AA and AT/AU prevalence beyond claims-seeking employer-insured populations, resolving unmeasured racial/ethnic disparities and scalp hair-loss severity gradations outside AT/AU, and separating true biological incidence trends from post-JAK-inhibitor (e.g., baricitinib) health care–seeking shifts remain open epidemiological problems.

**고정한 식**  q=sp+f(1−p) | wx≤p≤wx+1−w | 0≤P(AT/AU)≤P(AA)≤1

기존 미포착 부담 분기에 대해 관측으로 구별할 수 있는 범위를 구했다. 동일한 청구 추세로 실제 발생률 증가와 감소가 모두 가능하다.

**형식증명 (Lean 4)**  임의 오분류와 위양성 없는 경우의 정확한 가능 범위, 집단 가중치가 0 또는 1인 경계, 양방향 추세 예와 단위 환산을 증명했다. 이전 세 정리는 그대로 유지했다. [명제](../lean/BioProblems/Statements/AlopeciaHiddenPopulation.lean) · [증명](../lean/BioProblems/Proofs/AlopeciaHiddenPopulation.lean)

**수치·기호 검증 (SymPy)**  기존 청구 코호트 검사에 2016·2019년 반대 방향 추세, 하위 집단 보완 확률 및 증가율 비교를 추가했다. [검증 코드](../certificates/trends-prevalence-incidence-alopecia-rmatol20230002/verify.py) · [인증서](../certificates/trends-prevalence-incidence-alopecia-rmatol20230002/certificate.json)

**별도 수학 논증**

관측률 q, 잠재율 p, 포착 확률 s, 위양성 확률 f를 둔다. 추가 제약이 없으면 s=f=q로 모든 p∈[0,1]이 가능하다. 분모가 일치하고 위양성이 없다는 추가 가정에서만 p∈[q,1]이 되며 p=0도 포함한다. 청구 공백 뒤 진단은 생물학적 초발과 다를 수 있다. 과거 진단 전체와 성별·지역별 관측을 고정하고 각 관측 이력에 잠재 이력을 독립적으로 붙이면 관측의 모든 결합분포와 가중치가 보존된다. 잠재 유병 상태를 비환자, 비전두·전신형 환자, 전두·전신형 환자로 나누어 질량 1−a, a−b, b를 배분하면 모든 0≤b≤a≤1을 얻는다. 중증도도 나머지 질량을 임의로 분할할 수 있다. 발생은 실제 무질환자에 대한 연간 조건부 전이로 구성할 수 있다. 생물학적 전이가 가능한 이력만 붙이면 되며 실제 위험집단이 비었을 때의 조건부율은 정의하지 않는다.

집단의 비율 w, 집단 내 잠재율 x, 나머지 잠재율 y이면 p=wx+(1−w)y이다. 그러므로 미보험자·인종별 비율과 총률이 주어지면 위 부등식이 정확하고, 주어지지 않으면 집단별 격차는 −1부터 1까지 모두 가능하다. 관측기간 이후의 의료 이용 변화에는 관측 제약이 없다. 같은 2016·2019년 청구율에 대해 실제 연간 비율이 0.5%에서 1%로 오르거나 그 반대인 예는 식별 불가능성의 증인이다. 실제 발생률 추정치는 아니다. 기존 하위 유형의 덧셈은 공통 분모와 서로 겹치지 않는 분할일 때의 결론이다.

**오식 감사**  기존 2018년 표의 남성 수는 합계·여성 수 고정 시 5,233명으로 일치한다. 그림 3의 1,000인년 표기와 본문의 100,000인년 표기는 같은 수에 쓸 수 없다. 본문 단위를 따르면 1,000인년당 수치는 100으로 나눠야 한다.

**문제 분해 (로드맵)**  그림 3B 범례는 65세 초과, 등록 명제는 65세 이상이다. 보충표의 민감도 분석을 주 분석으로 대체할 수 없어 65세 포함 연간 발생률 순서의 원자료 대조를 남겼다. 미포착 부담에 대한 식별 범위 증명으로 이 분기까지 완료 처리하지 않았다.

원문 파일 SHA-256  `f151cd8a5e3585fd6c6022df64b7b0c7773b20d7eca12c8552a24cf206b0ab72`

## 암 환자에서 체중과 신장 기능에 따른 모르핀 대사체 청소율 · [prospective-population-pharmacokinetic-s4026201604717](https://bioproblems.org/api/problems/prospective-population-pharmacokinetic-s4026201604717)

**부분 해결** · [원문](https://doi.org/10.1007/s40262-016-0471-7) · PMC5488155, Tables 2 and 3 notes b–e, Fig 3, treatment failure comparison · 인용 15 · RCR 0.90

**등록 수리 명제**  Furthermore, it is largely unknown which factors contribute to the variability in clearances of morphine and its metabolites and whether morphine clearance is related to treatment outcome.

**등록 질문**  Furthermore, it is largely unknown which factors contribute to the variability in clearances of morphine and its metabolites and whether morphine clearance is related to treatment outcome.

**고정한 식**  w=(weight/70)^0.75 | CLmet=4.71w(1+0.0128(min(g,90)−81)) | Z=1+θ₁+θ₂+θ₃

체중을 고정하면 대사체 청소율로 신장 기능을 역산할 수 있는 범위와 역산할 수 없는 상한을 구했다.

**형식증명 (Lean 4)**  양의 청소율 조건, 역함수, 상한 이후 일정성, 서로 다른 체중·신장 기능이 같은 값을 만드는 조건, 초회 통과 분율 합을 증명했다. [명제](../lean/BioProblems/Statements/MorphineRenalPlateau.lean) · [증명](../lean/BioProblems/Proofs/MorphineRenalPlateau.lean)

**수치·기호 검증 (SymPy)**  체중 탄력성 3/4, 70 kg에서 신장 기능 지표 10당 기울기 0.60288, 두 대사체의 상관행렬과 표 3의 분율을 확인했다. [검증 코드](../certificates/prospective-population-pharmacokinetic-s4026201604717/verify.py) · [인증서](../certificates/prospective-population-pharmacokinetic-s4026201604717/certificate.json)

**별도 수학 논증**

g는 추정 사구체여과율(eGFR)이다. 관측 최저값은 33이다. w>0을 고정하면 기울기가 4.71·0.0128w인 선형 구간의 역상은 한 점이다. 상한값의 역상은 [90,∞) 전체이고 모형 범위를 벗어난 값의 역상은 공집합이다. w 미상일 때 A(g)=CLmet(1,g)라 쓰면 두 쌍 (A(b),a), (A(a),b)는 같은 청소율을 준다. 양의 w마다 체중 70w^(4/3)이 존재한다. 동일한 고정효과를 써도 두 대사체 잔여 변동의 상관이 0.912이면 표준화 차의 분산이 2(1−0.912)>0이다. Z의 네 분율은 원약물, 두 대사체, 나머지를 합친 것이다. 치료 실패 12명과 비실패 31명 비교의 비유의 결과만으로 동일한 분포를 도출할 수 없다.

**오식 감사**  표 3의 선형식은 그림 3과 본문의 90 상한을 함께 적용한다. 표시 계수로 재계산한 기울기와 본문의 소수점 차이는 반올림 전 값이 없어 오식으로 확정하지 않았다.

**문제 분해 (로드맵)**  원약물 및 두 대사체의 개인별 잔여 변동과 유전 요인, 치료 결과의 연관성은 개인별 관측과 결측 구조가 필요하다.

원문 파일 SHA-256  `5a24a6b5accf467311dbcdb81faf9baa9be2d0da3c305ed23a637f900eab78bf`

## 간암 방사선 분할 방식과 생존율 비교의 한계 · [optimal-stereotactic-body-radiotherapy-13014021017786](https://bioproblems.org/api/problems/optimal-stereotactic-body-radiotherapy-13014021017786)

**부분 해결** · [원문](https://doi.org/10.1186/s13014-021-01778-6) · PMC8058965, Calculated values, Table 1, Fig 1a, recommendations for 3–5 fractions · 인용 31 · RCR 2.31

**등록 수리 명제**  The optimal dose and fractionation scheme of stereotactic body radiation therapy (SBRT) for hepatocellular carcinoma (HCC) remains unclear due to different tolerated liver volumes and degrees of cirrhosis.

**등록 질문**  The optimal dose and fractionation scheme of stereotactic body radiation therapy (SBRT) for hepatocellular carcinoma (HCC) remains unclear due to different tolerated liver volumes and degrees of cirrhosis.

**고정한 식**  B=nd(1+d/10) | E=nd(10+d)/12 | Sⱼ=wⱼpⱼ+(1−wⱼ)uⱼ

분할선량 분류에서 비는 경계를 찾고, 관측 생존율을 고정해도 치료군의 인과적 순위를 뒤집을 수 있음을 증명했다.

**형식증명 (Lean 4)**  5B=6E, 네 분할에서 경계 반례, 보정한 전 범위 분류 및 두 집단의 반사실적 생존 순위 역전을 증명했다. [명제](../lean/BioProblems/Statements/HepaticFractionChoice.lean) · [증명](../lean/BioProblems/Proofs/HepaticFractionChoice.lean)

**수치·기호 검증 (SymPy)**  세 가지 분할 수에서 두 경곗값의 양의 근, 총량 고정 시 감소식과 네 생존 시점의 가능한 범위를 계산했다. [검증 코드](../certificates/optimal-stereotactic-body-radiotherapy-13014021017786/verify.py) · [인증서](../certificates/optimal-stereotactic-body-radiotherapy-13014021017786/certificate.json)

**별도 수학 논증**

B는 생물학적 유효선량(BED), E는 2 Gy 등가선량(EQD2)이다. 양의 총량 D=nd에서 B=D+D²/(10n)이므로 분할 수가 커지면 B는 감소한다. 문턱 L에서 총량의 양의 해는 √(25n²+10nL)−5n이다. 분류 경계는 L=88.8과 100이다. 이는 논문 분류의 산술적 복원이다.

각 집단 비중은 259/602, 163/602, 180/602다. 한 시점에서 해당 처치를 실제 받은 사람들의 생존확률 pⱼ를 안다고 해도 다른 사람이 같은 처치를 받았을 때의 확률 uⱼ는 관측되지 않는다. 두 집단 비중 합은 항상 1 미만이므로 u를 한쪽에서 1, 다른 쪽에서 0으로 택하면 p에 관계없이 목표 집단을 앞서게 할 수 있다. 반대로 택하면 순위가 바뀐다. 첫 시점 이전 사망 또는 마지막 시점 이후 생존을 가정하면 네 시점의 단조성도 보존된다. 이는 모두가 각 처치를 받을 수 있다는 단순 모형에서도 생기는 한계다. Kaplan–Meier 추정치는 예시 확률로만 썼다.

**오식 감사**  계산 절의 E>74와 E<74는 n=4, d=√247−5에서 모두 거짓이다. 결론의 E≥74를 중간군에 적용하고 B≥100을 우선하면 중복 없이 분류된다.

**문제 분해 (로드맵)**  간경변 정도와 정상 간 허용 부피별 실제 허용 집합, 부작용 및 생존의 비교가 남는다. 관찰 자료만으로 최적 분할을 확정할 수 없다.

원문 파일 SHA-256  `6bf203eb55df3f29de631da8d7edb91c998739dbf765a311c903ad883d699cac`

## 신장 기능 저하 시 간 대사 효소와 수송체 영향 구별 · [use-physiologically-based-pharmacokine-i101002cpt1205](https://bioproblems.org/api/problems/use-physiologically-based-pharmacokine-i101002cpt1205)

**부분 해결** · [원문](https://doi.org/10.1002/cpt.1205) · PMC8246729, Methods R definition and CKD criterion, Tables 1–2, Fig 2 · 인용 55 · RCR 3.86

**등록 수리 명제**  Chronic kidney disease (CKD) differentially affects the pharmacokinetics (PK) of nonrenally cleared drugs via certain pathways (e.g., cytochrome P450 (CYP)2D6); however, the effect on CYP2C8-mediated clearance is not well understood because of overlapping substrate specificity with hepatic organic anion-transporting polypeptides (OATPs).

**등록 질문**  Chronic kidney disease (CKD) differentially affects the pharmacokinetics (PK) of nonrenally cleared drugs via certain pathways (e.g., cytochrome P450 (CYP)2D6); however, the effect on CYP2C8-mediated clearance is not well understood because of overlapping substrate specificity with hepatic organic anion-transporting polypeptides (OATPs).

**고정한 식**  R=AUCRs/AUCRo | 4o≤5s≤6o

중증 신장질환의 이중 기질 자료에서 세 효소·수송체 조합이 모두 허용 구간에 든다. 선택 기질 정보가 추가될 때의 차이도 확인했다.

**형식증명 (Lean 4)**  비율 기준과 선형 부등식의 동치, 반올림 허용 오차를 넘는 표 1의 모순, 표 2의 세 중첩 조합 및 선택 기질의 판정을 증명했다. [명제](../lean/BioProblems/Statements/RenalTransportContrast.lean) · [증명](../lean/BioProblems/Proofs/RenalTransportContrast.lean)

**수치·기호 검증 (SymPy)**  표 1의 8개 행과 표 2의 14개 행을 재계산했다. 표 2에서 총 농도와 비결합 농도가 동시에 범위에 든 것은 5행이다. [검증 코드](../certificates/use-physiologically-based-pharmacokine-i101002cpt1205/verify.py) · [인증서](../certificates/use-physiologically-based-pharmacokine-i101002cpt1205/certificate.json)

**별도 수학 논증**

총 노출량과 비결합 노출량에 각각 0.8≤R≤1.2를 적용한 교집합을 조사했다. 이는 논문의 두 수치를 함께 보는 보수적 진단이다. 레파글리니드의 (CYP2C8, OATP1B) 상대량 (%) 중 (47,50), (100,45), (100,40)이 남는다. 피타바스타틴은 (47,60), (100,60)이 남는다. 로시글리타존과 피오글리타존의 총 노출량은 47에서 기준 밖이고 100에서 안이다. 비결합 값은 두 조건 모두 밖이다. 따라서 교집합 기준으로 네 기질을 전부 통과하는 공통 후보가 표에 없고, 총량 기준만 쓰면 해석이 달라진다. 이 선별은 제시된 조합에 국한된다.

**오식 감사**  표 1 레파글리니드 유전형 행의 1.88/1.83은 표시값 기준 약 1.03이다. 각 입력을 ±0.005까지 허용해도 0.97로 반올림될 수 없다. 역수는 0.97과 양립하지만 오류 원인은 확정하지 않았다.

**문제 분해 (로드맵)**  전신 생리 기반 약동학 모형의 연속 모수 전 범위와 비결합 분율 불확실성에서 각 경로의 영향을 분리하는 문제는 남는다.

원문 파일 SHA-256  `f35936e895a8119ed564f7ad6e0bbc04ec7344c8913238704e10bcbd77d37281`

## 세포 실험에서 예측한 항암 효과와 종양 성장의 차이 · [growth-rate-model-predicts-01002psp412836](https://bioproblems.org/api/problems/growth-rate-model-predicts-01002psp412836)

**부분 해결** · [원문](https://doi.org/10.1002/psp4.12836) · PMC9469692, Results Modeling the intrinsic tumor growth, displayed TGR equation, Figs 1 and 3 · 인용 10

**등록 수리 명제**  To address these challenges, we propose a mathematical model integrating in vitro growth rate inhibition values with pharmacokinetic parameters to estimate in vivo drug response.

**등록 질문**  A major challenge in oncology drug development is to elucidate why drugs that show promising results in cancer cell lines in vitro fail in mouse studies or human trials.

**고정한 식**  z=(αd/TGEC50)^h | T=r+(1−r)/(1+z)

투여량 전 범위의 같은 종양 성장 곡선을 만드는 보정계수와 반응 농도의 비율을 구했다. 평균 노출이 같아도 효과 순위가 바뀌는 조건을 보였다.

**형식증명 (Lean 4)**  성장률 부호, 지수화한 입력 z의 유일 복원, 두 모수 비율의 동치, 동일 평균에서 반대 방향으로 달라지는 두 예를 증명했다. [명제](../lean/BioProblems/Statements/TumorResponseCalibration.lean) · [증명](../lean/BioProblems/Proofs/TumorResponseCalibration.lean)

**수치·기호 검증 (SymPy)**  반응 함수 미분과 역산, 보정계수의 공통 배율 불변성과 힐 지수 세 사례의 곡률을 확인했다. [검증 코드](../certificates/growth-rate-model-predicts-01002psp412836/verify.py) · [인증서](../certificates/growth-rate-model-predicts-01002psp412836/certificate.json)

**별도 수학 논증**

r은 포화 반응이고 h>0이다. r<1인 경우 T=1은 z=0에 해당하며 유한 z에서는 T>r이다. r=1이면 모든 입력이 같은 반응을 보이고 r>1에서도 두 모수의 공통 배율 불변성은 같다. r<0일 때만 z>−1/r에서 음의 반응이 나타난다. h,r을 고정하면 양의 용량 한 점에서 z를 알 때 양의 거듭제곱의 단사성에 의해 α/TGEC50만 식별된다. TGEC50을 외부 자료로 고정하면 이 모호성은 사라진다.

노출 평균의 한계를 보이기 위해 정규화한 순간 반응 1/(1+x²)을 택했다. 0과 2x에 각각 절반의 시간을 쓰는 반응 평균에서 x 고정 반응을 빼면 x²(2x²−1)/((1+4x²)(1+x²))이다. x=0 및 1/√2에서 같고 그 사이와 이후에 방향이 반대다. 이는 가능한 힐 반응 예이며 논문에서 적합한 개별 약의 시간 궤적을 대신하지 않는다.

**오식 감사**  본문 식과 그림 1의 입력 보정 방향이 일치한다. 보정된 용량 반응 곡선과 실험 중 순간 성장의 시간 평균을 구별했다.

**문제 분해 (로드맵)**  개별 세포주와 생체 내 약동학의 연결, 약물별 보정 오차 및 실제 예측 실패의 원인 분해는 남는다.

원문 파일 SHA-256  `6e8ef211d046a49ecc139024edbbc06fa80f076fb7f3a3902118ac2e92756e64`

