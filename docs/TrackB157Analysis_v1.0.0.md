# Track B 수리 검증 기록

판정은 등록된 질문의 범위에 따른다. 표본에서 얻은 모수 추정치와 모형의 수학적 성질을 구분한다. 인용 수는 조회 시점의 Europe PMC 또는 OpenAlex 집계다.

## 폐암 치료 연구에서 성향점수 짝짓기와 효과 추정 · [propensity-score-matching-after-multiple-i101002sim9658](https://bioproblems.org/api/problems/propensity-score-matching-after-multiple-i101002sim9658)

[Propensity score matching after multiple imputation when a confounder has missing data](https://pmc.ncbi.nlm.nih.gov/articles/PMC10946973/) · PMC10946973 · §§2.1–2.3, multiple imputation, §4 Application and Figure 4 · [인용 15회](https://europepmc.org/article/MED/36695043)

**완전 반증** · §2.3의 충분조건 주장에 대한 반례와 보정 정리

### 등록 질문과 범위

A classic approach to account for confounding is the use of propensity score techniques that provide consistent estimators of the causal treatment effect under four common identifiability assumptions for causal effects, including that of no unmeasured confounding.

환자 간 간섭 없음, 일관성, 양성성 및 조건부 교환가능성이 원문의 추정 성향점수 1대1 짝짓기에 충분한지 검토한다. 처치군 평균 효과와 모집단 효과, 재사용 여부와 허용 폭, 결측 대체 후 분산 규칙을 구분한다.

ATT=E(Y¹−Y⁰ given Z=1), e(X)=P(Z=1 given X), Vᴿ=W̃+(1+1/M)B̃−(1+1/R)U

### 결론

논문이 명시한 네 가정만으로는 대조군 재사용을 금지한 일대일 성향점수 짝짓기가 처치군 전체의 평균 효과를 일관되게 추정하지 못한다. 참값이 1/4인데 추정치가 1/2로 수렴하는 반례를 구성했다.

### 별도 수학 논증과 원문 대조

등록 문장에서 말한 일관성을 §2.3이 구체적으로 주장한 추정량, 즉 추정 성향점수에 의한 일대일 짝짓기의 처치군 평균 효과(ATT)로 검증한다. §4의 실제 구현은 최근접 이웃, 대조군 재사용 없음, 로짓 척도의 허용 폭 0.2이다. 모든 성향점수 추정법이 실패한다는 결론은 아니다.

독립 표본의 사전 특성 X가 H일 확률은 1/3이고 나머지는 L이다. 두 층의 처치 확률은 3/4, 1/8이다. 잠재 결과는 Y¹=1, Y⁰=1[X=H]로 정한다. 타인의 처치에 의존하지 않고 관측값은 실제 처치에 해당하는 잠재 결과로 둔다. 각 층에서 양쪽 처치가 가능하고 잠재 결과는 X의 함수이므로 조건부 독립이다. §2.2의 네 가정을 모두 만족한다. 참 ATT는 처치받은 사람 중 L의 비율인 1/4이고 모집단 평균 효과(ATE)는 2/3이다.

각 층의 처치군·대조군 수를 전체 표본 크기로 나눈 값은 강대수의 법칙에 의해 거의 확실하게 (3,1,1,7)/12로 수렴한다. 절편과 이진 X를 넣은 로지스틱 모형은 포화되어 네 셀이 비지 않는 순간부터 각 층의 표본비율을 적합한다. 두 로짓 차이의 극한은 log 21로 0.2를 넘는다. 따라서 충분히 큰 표본에서 다른 층과는 짝을 지을 수 없고 같은 층에서는 거리가 0이다. 순서와 동률 처리에 무관하게 각 층에서 적은 쪽의 수만큼 짝이 생긴다. 두 층의 쌍 수를 전체 표본 수로 나눈 극한은 각각 1/12이다. 평균 차는 1/2로 수렴해 편차가 1/4 남는다. Lean은 네 빈도의 수렴을 가정한 이후의 극한을 증명한다. 허용 폭을 없애고 처치군 전원을 짝지어도 H 대조군이 부족해 차이의 하한은 3/4다.

보정 정리도 같은 반례의 범위를 넘어서 쓸 수 있다. 유한 층, 양의 겹침, 유한한 일차 모멘트, 층 안에서 결과와 무관한 균등 짝짓기와 수렴하는 층별 평균을 가정한다. 각 층의 처치 질량을 tᵢ, 대조 질량을 cᵢ라 두면 층 내 일대일 비복원 짝짓기의 극한 가중치는 min(tᵢ,cᵢ)를 합으로 나눈 값이다. 모든 유계 층별 효과에서 일관될 필요충분조건은 이 가중치가 tᵢ/Σtᵢ와 같은 것이다. 충분성은 가중합의 등식, 필요성은 각 층의 지시함수를 효과로 대입하면 따른다. 모든 tᵢ≤cᵢ이면 충분하다. 대조군의 층 내 평균을 모두 써서 tᵢ로 가중하거나 대조군에 eᵢ/(1−eᵢ)를 적용하면 cᵢeᵢ/(1−eᵢ)=tᵢ로 원래 대상을 복원한다. 이 조건은 자료로 인과 효과를 정의할 수 있는 조건과 특정 추정량이 그 값에 수렴하는 조건의 차이를 보여 준다.

반례에는 결측이 없어 대체를 반복해도 선택 편차가 남는다. 결측이 있는 경우 두 단계 분산식은 같은 W와 B를 고정하면 (1+1/R)U만큼 작아진다. 실제 W와 B까지 같다는 가정은 별도다. M=R=2, 각 반복의 두 추정치가 −1,1이고 각 분산을 1로 놓은 산술 예에서는 B=0,U=2라 분산식이 음수가 된다. 이 예는 계산식의 무조건적인 비음성이 없음을 보일 뿐이다. 분산 보정은 점추정의 대상 변경을 고치지 못한다. 폐암 등록자료의 실제 나이별 효과를 반증한 것으로 해석하지 않는다.

### 검증 경계

[형식증명 (Lean 4)](../lean/BioProblems/Proofs/MatchedTreatmentConsistency.lean) · 두 층의 양성성, 모든 표본 배율에서의 편차, 빈도 수렴 가정 아래 추정 오차의 극한, 보정 비율과 필요충분조건

[비공허성](../lean/BioProblems/Statements/MatchedTreatmentConsistency.lean) · 기저 특성을 두 집단으로 나누고 처치·대조 질량을 각각 3 대 1과 1 대 7로 잡는다. 성향점수가 정확해도 대조군 부족 때문에 짝지은 처치군의 구성이 달라진다.

[수치·기호 검증 (SymPy)](../certificates/propensity-score-matching-after-multiple-i101002sim9658/verify.py) · 확률 질량, 적합 가능한 쌍의 상한, 짝짓기 허용 폭, 가중치 복원과 분산식의 산술을 확인했다.

[검증 인증서](../certificates/propensity-score-matching-after-multiple-i101002sim9658/certificate.json) · [등록 원본과 검증 범위](../problems/propensity-score-matching-after-multiple-i101002sim9658.json)

## 펨브롤리주맙 종양 내 표적 점유율을 측정하는 시점 · [minimally-sufficient-experimental-design-ide-41540023003251](https://bioproblems.org/api/problems/minimally-sufficient-experimental-design-ide-41540023003251)

[Minimally sufficient experimental design using identifiability analysis](https://pmc.ncbi.nlm.nih.gov/articles/PMC10771435/) · PMC10771435 · Results Figs. 5–8, protocol set P, sensitivity table, Methods profile likelihood and site-of-action model · [인용 12회](https://europepmc.org/article/MED/38184643)

**부분 해결** · 기존 모의실험의 설계 범위 및 비율 오류 검토

### 등록 질문과 범위

Here we define data as model-informative if it results in a unique parametrization, assessed through the lens of practical identifiability.

30일 내 하나·둘·세 시점의 표적 점유율 자료로 결합률과 합성률의 유일한 추정 및 실용적 식별이 가능한지, 시간 오차와 분포 변경 때 최소 설계와 강건성을 검토한다.

ζ=Σ(model−data)²/(2σ²), P={(4,t₂,t₃) with 5≤t₂≤10 and 16≤t₃≤30}

### 결론

논문에서 두 모수가 모두 식별된 최소 관측 수는 2회다. 첫날을 4일째로 고정한 세 시점 설계는 기준 조건에서 90가지 모두를 검사했지만 변동을 키우면 일부가 실패했다.

### 별도 수학 논증과 원문 대조

원문은 개별 측정의 분산을 고정하고 독립 가우스 오차를 쓴다. 음의 로그우도는 ζ에 모수 무관 상수를 더한 값이다. 관측마다 분산이 양수여야 하고 모수에 따라 변하면 로그분산 항도 포함해야 한다. 종양 미세환경에서 결합률과 표적 합성률을 바꾸며 얻는 측정값의 미분을 표준편차로 나눈 행을 (aᵢ,bᵢ)라 하자. 정보행렬의 행렬식은 Σᵢ<ⱼ(aᵢbⱼ−aⱼbᵢ)²이다. 두 열의 내적을 전개하면 대각항이 상쇄된다. 한 측정에서 이 값은 0이며 두 행이 독립이면 해당 두 관측에 역함수 정리를 적용해 국소적으로 모수를 구별한다. 한 행의 계수 부족만으로 특이점에서의 전역 유일성을 판정할 수는 없다.

Fig. 7에서 단일 시점은 양쪽 모두 성공한 예가 없고 두 날의 성공 쌍은 (1,3),(3,4),(4,6),(4,7),(4,10),(4,13)이다. 어느 쌍도 첫 측정일을 한 날 바꾼 모든 적법한 이웃을 포함하지 않는다. 한 예로 (4,7)의 둘째 날은 6일로 앞당길 수 있지만 8일로 늦출 수 없다. 모든 2일 일정에서 6/435는 1.38%이다. 표 2의 로그정규 행은 나열한 6개와 1.61%가 맞지 않는다. 1.61%는 7개에 해당하므로 어느 항목이 누락됐는지 임의로 보충하지 않았다. 표준편차를 25% 늘린 행의 (4,7) 하나를 기준으로 하면 100/435=0.229885…%이다. 25% 줄인 행의 13개는 2.99%이다.

세 날을 고르는 경우 본문의 4,060은 조합 30개 중 3개에 해당한다. Fig. 8의 임의 표본 1,126개 중 80개가 성공했다. 첫날 4일, 둘째 날 5–10일, 셋째 날 16–30일인 P는 6×15=90개다. 80개 성공 중 40%가 P였다는 문장과 Fig. 8F에서 P를 별도로 전수 확인했다는 문장을 구분한다. 첫날은 고정이므로 어떤 방향의 날짜 오차에도 견딘다는 보증은 없다. 보충 Fig. 5에서 표준편차를 높이면 둘째 날 5일, 8일이 권고에서 빠진다.

유계인 프로파일 신뢰구간과 모수의 유일성은 일반적으로 동치가 아니다. 예를 들어 (x²−1)²은 1 이하인 구간이 유계면서 최소점이 두 개다. 반대로 x≥0에서 (x/(1+x))²은 최소점이 0뿐이지만 1 이하인 집합은 무한하다. 이들은 논리적 예시이며 실제 약물 모형의 두 해를 찾았다는 뜻은 아니다. 설계의 전수 열거는 우도 최적화의 전수 재현과 구분했다.

### 검증 경계

[형식증명 (Lean 4)](../lean/BioProblems/Proofs/PembrolizumabProfileDesign.lean) · 권고 구간의 경계 및 원소 수, 성공률 반례, 민감도 행렬식, 한 시점의 영방향, 유계 집합과 유일성의 차이

[비공허성](../lean/BioProblems/Statements/PembrolizumabProfileDesign.lean) · 30일 중 두 날을 택하면 435가지, 세 날은 4,060가지다. 표 2의 1개 성공률은 약 0.23%다. 인쇄된 0.02%와 다르다.

[수치·기호 검증 (SymPy)](../certificates/minimally-sufficient-experimental-design-ide-41540023003251/verify.py) · 일정 전수 열거, 보고된 성공 집합의 크기와 비율, 민감도 행렬의 행렬식을 대조했다.

[검증 인증서](../certificates/minimally-sufficient-experimental-design-ide-41540023003251/certificate.json) · [등록 원본과 검증 범위](../problems/minimally-sufficient-experimental-design-ide-41540023003251.json)

### 문제 분해 (로드맵)

원문의 비선형 동역학과 오차 가정에서 프로파일의 전역 최소점이 유일한지, 표본 밖 일정까지 포함한 최적 시점과 허용 오차를 보증해야 한다.

## 항암제에 따른 유도만능줄기세포 유래 심근의 독성 차이 · [predicting-individual-specific-cardiot-har20231158222](https://bioproblems.org/api/problems/predicting-individual-specific-cardiot-har20231158222)

[Predicting individual-specific cardiotoxicity responses induced by tyrosine kinase inhibitors](https://pmc.ncbi.nlm.nih.gov/articles/PMC10123273/) · PMC10123273 · Methods, Mathematical modeling, Table 2, Scale Factor and Gion_new equations · [인용 12회](https://europepmc.org/article/MED/37101545)

**부분 해결** · 원문 심근 모형의 측정 가능 범위 재검증

### 등록 질문과 범위

The mechanisms underlying these drug-induced adverse events remain poorly understood.

두 공여자와 26개 티로신 인산화효소 억제제의 발현량을 전도도로 변환하는 과정에서 보존되는 차이와 소실되는 정보, 심장 독성 기전의 식별성을 따진다.

S=ΣY_TKI/ΣY_CTRL, Gion_new=Gion_default S

### 결론

같은 유전자별 변화율도 공여자별 기저 발현 비중이 다르면 전도도 변화 방향이 뒤집힌다. 총발현량 하나로 개별 이온통로의 반응을 역산할 수 없다.

### 별도 수학 논증과 원문 대조

본문은 가중합이라고 하고 표시식은 합을 쓴다. 양쪽에 같은 비음 가중치 wᵢ를 쓰면 모두 1인 경우를 포함한다. 대조 발현량 xᵢ, 처리 발현량 yᵢ, C=Σwᵢxᵢ>0, T=Σwᵢyᵢ라 하면 S=T/C다. xᵢ>0인 성분만 있고 변화율 aᵢ=yᵢ/xᵢ이면 S는 비중 wᵢxᵢ/C를 가진 평균이다. 따라서 최솟값과 최댓값 사이이며 양의 비중 성분이 모두 같은 끝값일 때만 그 끝값에 이른다. xᵢ=0,yᵢ>0인 성분은 신규 발현 항 wᵢyᵢ/C로 따로 더한다. C=0이면 비율은 정의되지 않는다. 기본 전도도가 0이면 유한한 배율을 곱해도 변화가 관측되지 않는다.

여러 전도도에 대한 집계 행렬을 W라고 할 때 양의 기준합과 양의 기본 전도도를 가진 각 행에서 두 발현 벡터 y,y′의 예측이 같은 조건은 W(y−y′)=0이다. 따라서 양의 내부에서 발현량을 유일하게 되찾으려면 열들이 독립이어야 하고 이 조건은 충분하다. 실제 영공간 차원은 Table 2의 경로별 연결 및 가중치에 달려 있다. 음이 아닌 조건의 경계에서는 허용 방향이 더 제한된다. |δC|<C이면 배율 오차는 (CδT−TδC)/(C(C+δC))로 정확히 주어진다. 작은 분모에서 같은 측정 오차가 크게 증폭된다.

별도 차단 계수 b와의 곱 bS만 측정한다면 (b/z,zS)도 허용 범위에서 같은 값을 준다. 발현 차이와 기능 차이가 독립적으로 관측되는 경우는 이 제약과 다르다. 원문의 두 공여자, 26개 약물과 생리 측정의 비교를 이 대수식만으로 임상 인과로 확장하지 않았다. 가중치 생략은 표기상 모호성이며 특정 계산 오류로 판정할 증거는 없다.

### 검증 경계

[형식증명 (Lean 4)](../lean/BioProblems/Proofs/TkiChannelAggregation.lean) · 배율의 상하한, 합으로 사라지는 변화 방향, 공통 배율 불변성, 공여자 간 역전, 발현 오차의 전파

[비공허성](../lean/BioProblems/Statements/TkiChannelAggregation.lean) · 두 유전자의 변화율이 2와 1/2일 때 기저 비중 3대1과 1대3은 배율 13/8과 7/8을 만든다. 관측값과 구분한 수학 예시다.

[수치·기호 검증 (SymPy)](../certificates/predicting-individual-specific-cardiot-har20231158222/verify.py) · 대조군 발현량에 따른 가중 평균, 양 끝값과의 차이, 미분 민감도 및 두 공여자 예시를 검산했다.

[검증 인증서](../certificates/predicting-individual-specific-cardiot-har20231158222/certificate.json) · [등록 원본과 검증 범위](../problems/predicting-individual-specific-cardiot-har20231158222.json)

### 문제 분해 (로드맵)

발현량에서 실제 전류·수축으로 이어지는 변환과 직접 약물 차단의 기여를 공여자별 측정에서 분리해야 한다.

## 소아 미다졸람의 경구 흡수와 두 대사체의 체내 노출 · [oral-bioavailability-metabolism-midazo-i101002cpt1890](https://bioproblems.org/api/problems/oral-bioavailability-metabolism-midazo-i101002cpt1890)

[The Oral Bioavailability and Metabolism of Midazolam in Stable Critically Ill Children: A Pharmacokinetic Microtracing Study](https://pmc.ncbi.nlm.nih.gov/articles/PMC7818442/) · PMC7818442 · Population pharmacokinetics, Tables 2–3, Fig. 3, Discussion · [인용 24회](https://europepmc.org/article/MED/32403162)

**부분 해결** · 기존 집단 약동학 표의 누락 가능성과 대사체 노출의 한계

### 등록 질문과 범위

Furthermore, the dispositions of the major metabolites 1-OH-midazolam (OHM) and 1-OH-midazolam-glucuronide (OHMG) after oral administration are largely unknown for the entire pediatric age span.

소아의 전 연령에서 경구 투여 뒤 두 대사체의 생성과 소실을 노출량과 구별한다. 몸무게 의존성, 생체이용률 개체차와 관측 중단을 포함한다.

Fᵢ=exp(log(F/(1−F)))/(1+exp(log(F/(1−F)))), CLᵢ=CL₅(W/5)^0.92, Vᵢ=V₅(W/5)^1.16

### 결론

표의 경구 생체이용률 식은 그대로 계산하면 모든 개인에게 같은 값을 준다. 개체차를 넣은 식과 관측 종료 이후의 면적 조건을 구했다. 두 대사체의 농도 곡선 아래 면적만으로 생성과 소실을 각각 추정할 수 없다.

### 별도 수학 논증과 원문 대조

Table 2에서 전형값 F가 0과 1 사이이면 exp(log(F/(1−F)))=F/(1−F)이다. 인쇄식 Fᵢ는 이 값을 1과의 합으로 나누므로 F와 같다. F가 공통이면 보고된 개별 범위를 설명할 수 없다. 개별 오즈 배율 z=exp(η)>0을 명시한 보정식은 Fᵢ=zF/(1−F+zF)이다. z에 대해 엄격히 증가하며 0과 1 사이의 모든 값을 갖는다. F=0,1에는 로그식이 정의되지 않으며 고정된 z의 연속 극한은 각각 0,1이다. 변량이 표의 전형값 안에 이미 포함됐다면 그 뜻을 별도로 적어야 한다. 표기만으로 실제 적합 코드에서 항이 빠졌다고 단정하지 않는다.

양의 체중 W에서 전형값 CL/V는 (0.98/8.70)(W/5)^−0.24, 체중당 CL은 (0.98/5)(W/5)^−0.08이다. 부모 약물의 이 두 지수만으로 대사체의 연령 의존성은 나오지 않는다. Fig. 3은 원물질의 마지막 관측까지의 노출과 달리 OHM과 OHMG에서 연령에 따른 음의 상관을 보고한다. Table 3의 단위 표기 ng/L/h는 농도 시간 적분의 차원과 맞지 않는다. 일정 농도 1 ng/L가 2시간 유지되면 면적은 2 ng·h/L이다. 시간을 두 배로 늘렸을 때 나누는 계산은 반으로 감소해 모순이다. 분석에 사용된 실제 단위의 변환 오류를 주장하지 않는다.

형성·소실을 구별할 수 없는 이유를 보이기 위한 독립 반례로, 물질량 단위의 선형 연속 대사와 일정한 분포용적을 가정한다. 부모 약물 유입 총량 FD, 대사율 k, 첫 대사체 전환분율 g, 다음 전환분율 r, 두 소실률 l,v>0에 대해 시작과 종료의 잔량을 0으로 놓고 수지를 적분하면 면적은 FD/k, gFD/l, rgFD/v다. (g,l,v)를 모두 절반으로 바꾸어도 전부 같다. 이 반례를 원문에서 적합한 추가 구획식으로 해석하지 않는다. 마지막 관측까지의 면적 A>0과 꼬리 T≥0에서 논문의 채택 조건 T≤A/5는 T/(A+T)≤1/6이다. A=0이면 양의 꼬리를 채택할 수 없고 총량 0에서 비는 정의되지 않는다. Table 3의 각 열 중앙값의 비는 개인별 비의 중앙값과 다를 수 있다.

### 검증 경계

[형식증명 (Lean 4)](../lean/BioProblems/Proofs/PediatricMetaboliteExposure.lean) · 인쇄식의 상수화, 개체차를 포함한 식과 단조성, 농도 시간 적분과 꼬리의 상한 및 서로 다른 대사 모수의 동등성

[비공허성](../lean/BioProblems/Statements/PediatricMetaboliteExposure.lean) · 전형값 0.66에서 오즈의 개별 배율이 2면 보정 생체이용률은 66/83이다. 보고된 개인 최솟값과 최댓값은 0.25, 0.85이다.

[수치·기호 검증 (SymPy)](../certificates/oral-bioavailability-metabolism-midazo-i101002cpt1890/verify.py) · 로그 오즈 변화, 체중 지수, 두 대사체의 적분 불변성과 분석에 포함된 표본 수를 대조했다.

[검증 인증서](../certificates/oral-bioavailability-metabolism-midazo-i101002cpt1890/certificate.json) · [등록 원본과 검증 범위](../problems/oral-bioavailability-metabolism-midazo-i101002cpt1890.json)

### 문제 분해 (로드맵)

연령 전 구간에서 생성·소실 경로와 개인차를 구별하는 자료가 필요하다. 두 번째 대사체는 마지막 관측까지 43명, 무한대까지의 면적 추정에는 22명만 포함됐다.

## 간 종양 위치 추적에서 경계 변위와 조직 물성의 영향 · [deformable-model-tracking-tumors-s115480090298x](https://bioproblems.org/api/problems/deformable-model-tracking-tumors-s115480090298x)

[A deformable model for tracking tumors across consecutive imaging studies](https://pmc.ncbi.nlm.nih.gov/articles/PMC2747734/) · PMC2747734 · Methods, Finite element method, Results and registration error · [인용 5회](https://europepmc.org/article/MED/19774096)

**완전 증명** · 본문에서 명시한 선형·등방·변위 경계 유한요소 결과의 재검증

### 등록 질문과 범위

Using this framework, the major challenge for tracking tumor location is not the tissue mechanical properties for FEM modeling but rather the evaluation of boundary conditions.

탄성 유한요소에서 경계조건이 종양 위치를 결정하고 재료 영향이 작다는 주장의 범위를 변위 경계, 체적력, 물성 배율·비율, 강체 모드와 관측 오차까지 검토한다.

Π=½uᵀKu−fᵀu, dᵢ=‖c_dest,i−c_deform,i‖

### 결론

표면 변위를 모두 고정하고 외력이 없으면 균질한 조직의 탄성계수 공통 배율이 종양 위치에서 정확히 소거된다. 푸아송비는 남고, 같은 경계 변위라도 위치를 바꾸는 예를 논문이 제시한 범위 안에서 구했다.

### 별도 수학 논증과 원문 대조

원문의 적출 간 분석에서는 균질 선형 등방성, 영률 E=11 kPa, 푸아송비 ν=0.47, 지정 표면 변위만 사용했다. 내부 절점 I와 지정 경계 B를 나누고 K=E K₀(ν), uᴮ=b라 두자. E>0이고 내부에 분포하중이 없을 때 K₀ᴵᴵuᴵ=−K₀ᴵᴮb다. 비퇴화 사면체가 면으로 연결되고 강체 운동을 모두 막을 만큼 경계 변위가 지정되면 내부 블록은 양의 정부호다. 실제로 에너지가 0이면 각 요소의 대칭 변형률이 0이므로 강체 운동이고, 인접 요소가 공통 면의 비공선 세 점에서 일치하면 같은 강체 운동이다. 고정점 조건으로 이 운동도 0이다. 따라서 영률에 대한 민감도는 정확히 0이다. 내부 위치의 선형 보간 연산자를 L이라 두면 경계 오차의 효과는 −L(K₀ᴵᴵ)⁻¹K₀ᴵᴮδb다. 유클리드 노름의 최악 증폭은 이 행렬의 최대 특잇값이며 해당 우특이벡터 방향에서 달성된다. 일정한 병진 오차는 내부에도 그대로 전달된다.

반대로 알려진 내부 힘 f가 있으면 (K₀ᴵᴵ)⁻¹f/E가 남고, 상대 강성이나 ν의 변경도 공통 배율이 아니다. 예를 들어 중심 0과 여섯 꼭짓점 ±eᵢ의 팔면체를 부호 조합마다 사면체로 나누고 ±e₁에 d e₁, 나머지 꼭짓점에 0을 준다. 각 사면체에서 변위 기울기의 열은 부호에 따라 ±(d e₁−u), ±(−u), ±(−u)이다. 응력 μ(G+Gᵀ)+λ tr(G)I에 중심 형상함수의 기울기를 곱해 합하면 혼합 부호가 사라져 (λ+4μ)u=(λ+2μ)d e₁이다. λ/μ=10과 23 모두 0.45<ν=λ/(2(λ+μ))<0.49를 만족하지만 답은 다르다. d를 임의로 작게 해도 비율은 같다. 따라서 논문의 결론은 영률의 공통 배율에 대해서는 정확하고, 모든 물성보다 경계 오차가 항상 우세하다는 일반 명제로 확대할 수 없다. 강체 자유도가 남으면 힘이 영공간과 직교할 때만 해가 있으며 영공간만큼 유일성이 사라진다.

연속 에너지에 인쇄된 외력의 더하기 부호는 바로 뒤 요소식의 빼기 및 Ku=F와 같은 힘 정의로는 양립하지 않는다. 강성 1, 힘 1에서 두 부호의 최소점은 각각 −1과 1이다. 외력의 일을 빼면 미분은 Ku−F이고 평형 주변 에너지 차이가 이차형식의 절반이 된다. 하중 없는 원문 적용에서는 이 부호 차이가 결과에 영향을 주지 않는다. Results에서 기록한 적출 간 최대 오차는 표면 정합법에 따라 9 mm, 5 mm였다. 여기서 증명한 것은 주어진 경계가 위치에 전달되는 관계이며 환자 데이터의 정합 알고리즘을 다시 실행한 것은 아니다.

### 검증 경계

[형식증명 (Lean 4)](../lean/BioProblems/Proofs/LiverBoundaryTransfer.lean) · 에너지 부호 반례·최솟값, 일반 선형계의 공통 배율 소거, 단순 격자의 오차 경계, 팔면체 절점과 물성 차이

[비공허성](../lean/BioProblems/Statements/LiverBoundaryTransfer.lean) · 8개 사면체에서 탄성 상수의 비 λ/μ가 10과 23이면 푸아송비가 각각 5/11과 23/48이다. 같은 표면 변위 d에 대한 중심 변위 차이는 13d/189다.

[수치·기호 검증 (SymPy)](../certificates/deformable-model-tracking-tumors-s115480090298x/verify.py) · 8개 사면체의 응력을 모두 합산해 중심 평형을 계산하고 강체 이동, 하중과 물성 대비를 검산했다.

[검증 인증서](../certificates/deformable-model-tracking-tumors-s115480090298x/certificate.json) · [등록 원본과 검증 범위](../problems/deformable-model-tracking-tumors-s115480090298x.json)

## 종양 억제 단백질 p53의 진동과 약물 제어 · [system-strategies-p53-recovery-ietsyb20170025](https://bioproblems.org/api/problems/system-strategies-p53-recovery-ietsyb20170025)

[System-based strategies for p53 recovery](https://pmc.ncbi.nlm.nih.gov/articles/PMC8687347/) · PMC8687347 · Table 1, Eqs. (1)–(15), Figs. 11–13, Hopf bifurcation · [인용 4회](https://europepmc.org/article/MED/29745903)

**부분 해결** · 기존 호프 분기 계산 보정과 별도 국소 안정성 판정

### 등록 질문과 범위

Bifurcation analysis is also performed on the p53 model to see the conditions for p53 oscillation.

고정점과 감쇠·지속 진동을 구분하고 명시한 계수의 호프 분기, 정상 복원과 진동 복원에 쓰인 약물 제어식의 부호와 특이점을 검토한다.

p′=σ−αp−k_f pm+(k_b+γ)c, r′=k_t p²−βr, m′=k_tl r−k_f pm+(k_b+δ)c−γm, c′=k_f pm−(k_b+δ+γ)c

### 결론

표 1과 식 (1)–(4)에서 γ만 바꿀 때 진동이 시작되는 국소 분기점은 0.27849122와 0.27849123 사이다. 논문이 제시한 0.25815에서는 평형이 안정하다. δ만 바꾸는 두 번째 분기점도 격리했다.

### 별도 수학 논증과 원문 대조

표의 kf=7200/1.44=5000, β=0.6, kt=0.03, ktl=1.4, α=0.1, σ=1000을 고정한다. 먼저 약물 입력을 제거한 식 (1)–(4)를 검토한다. 전령 RNA를 r, Mdm2를 m, 복합체를 c, 분해율을 g=γ>0과 d=δ>0, K=7200+d+g라 두자. 두 수지와 정상 전사 조건은 c=(1000−p/10)/d, r=p²/20, m=Kc/(5000p), g(m+c)=0.07p²이다. 따라서 양의 평형은 다음 다항식의 근과 일대일 대응한다.

E=35000dp³−100(1000−p/10)g(K+5000p)=0.

0<p<10000에서 p³/(K+5000p)는 양의 도함수를 가지며 반대편은 양에서 0으로 감소한다. 따라서 평형은 항상 하나이며 단순하다. p=0에서는 생산항이 양이고 p≥10000이면 복합체와 나머지 수지를 함께 만족하지 못한다. 네 비선형 방정식이라는 이유만으로 양의 평형을 여러 개 고를 수는 없다. 인쇄된 지속 목표의 p≤64.017,r≥211.359는 0.03p²<0.6r이고, 진동 목표의 p≤19.649,m≤6.476,c≥90.72는 5000pm<7211c다. 반올림 범위를 포함해 성립한다. m에만 붙는 약물 항으로는 이 두 불일치를 해소하지 못한다.

야코비안 J의 특성다항식을 χ(z)=z⁴+az³+bz²+hz+k로 쓴다. 인증서는 원식에서 직접 J를 미분한다. 두 단면에서 계수는 양수이고 H=abh−h²−a²k이다. 후르비츠 기준으로 H>0이면 ab>h도 성립해 안정하고, H<0이면 불안정하다. H=0에서는 χ=(z²+h/a)(z²+az+b−h/a)이며 b−h/a=ak/h>0이다. 단순 허수근 한 쌍과 음의 실수부를 가진 나머지 두 근을 갖는다.

인증서는 양의 평형식을 대입한 H의 분자를 E와 p에 대해 소거한다. d=11에서 g∈[0.2,0.38], g=0.2에서 d∈[4,11]을 각각 유리수로 다룬다. 각 구간의 소거식은 단 하나의 단순 실근을 갖는다. 양 끝에서 E의 양근을 이분해 얻은 구간 전체에서 H의 부호가 각각 (+,−) 및 (−,+)이므로 소거로 생긴 허근이 아니다. g=0.25815와 d=8도 각각 H>0이다. 양의 평형근이 단순하고 분모가 양수인 만큼 해당 가지에서 H가 중근이면 소거식도 중근이어야 한다. E의 최고차항은 사라지지 않는다. 따라서 H의 도함수는 0이 아니다. 허수근의 실수부가 접하기만 했다면 켤레쌍의 실수부를 0으로 놓고 나머지 계수를 그대로 움직인 곡선과 1차까지 같아 H의 도함수가 0이 되므로 횡단이 확인된다.

국소 주기해의 안정성은 [Kuznetsov의 첫 리아푸노프 계수 공식](https://var.scholarpedia.org/article/Andronov-Hopf)을 사용했다. 벡터장이 이차이므로 삼차항은 사라진다. s=iω, ω²=h/a에서 우고유벡터 q의 첫 성분을 1로 두고 r 성분은 0.06p/(0.6+s), c 성분은 −(0.1+s)/(d+s), m 성분은 1.4qᵣ/(g+s)−q꜀다. 단순근의 스펙트럼 사영 adj(sI−J)/χ′(s)의 첫 행이 정규화된 왼쪽 작용소다. 이 행을 다음 벡터에 작용시킨 실수부를 2ω로 나눴다. B는 벡터장의 이차 미분이다.

B(q̄,(2sI−J)⁻¹B(q,q))+2B(q,(−J)⁻¹B(q,q̄)).

SymPy로 근을 폭 10⁻⁴² 이하로 격리했다. 평형 p는 g에 따라 증가하며 d에 따라 감소한다. 뒤의 성질은 평형식의 K/d=(7200+g)/d+1에서 따른다. 따라서 양끝의 이분법으로 p도 가뒀다. 별도 mpmath 구간 산술로 행렬식을 직접 전개했을 때 첫 계수는 g 단면에서 (−0.000997,−0.000996), d 단면에서 (−0.000763,−0.000762)에 속한다. 두 경우 모두 초임계 호프 분기이며 해당 임계점 근처에서 g 증가 방향과 d 감소 방향으로 각각 작은 안정 주기해가 생긴다. 이 정규형과 횡단 해석은 별도 수학 논증이다. 국소 분기로 구간 전체의 진폭이나 약물 투여 효과를 보증하지 않는다.

식 (6)은 식 (3),(12)와 맞추려면 해리·분해 반환항에 (kb+δ)c가 필요하다. pm=2,c=1이면 서로 같은 항일 수 없다. 식 (7)의 오차를 목표에서 상태를 뺀 값으로 두고 목표가 일정하면 식 (10)의 전체 부호가 반대다. 약물 입력 전의 내적을 A, 입력 계수를 B=e₃ka3m으로 쓰면 실제 에너지 변화는 −A+Bn이다. B≠0에서 A/B는 0 변화만 만들고, 식 (13)의 n=A/(B+ε)는 −εA/(B+ε)를 준다. ε>0이어도 B=−ε에서 특이하고, A=0이면 엄격한 감소가 없다. A=−1,B=1,ε=1은 형식적으로 에너지가 증가하지만 음의 입력이라 물리적 반례로 쓰지 않았다. 예컨대 다른 양의 무입력 평형에서 A=0이고 목표가 달라도 입력은 0이다. B가 0이 아니면 (A−ρ)/B가 정확히 −ρ의 변화를 주지만 그 값이 허용된 입력이어야 한다. B=0에서는 A>0인 경우에만 엄격한 감소가 가능하다. 이 보정식은 방정식에 대한 판정이며 투여 지침이 아니다.

### 검증 경계

[형식증명 (Lean 4)](../lean/BioProblems/Proofs/P53RecoveryHopf.lean) · 평형 수지와 양근의 유일성, 인쇄 수치의 불일치, 특성다항식의 임계 인수, 오차 도함수의 부호와 분모 보정

[비공허성](../lean/BioProblems/Statements/P53RecoveryHopf.lean) · 표의 계수로는 보고한 두 목표점이 모두 평형식을 만족하지 않는다. δ=11에서 γ 임계점의 각진동수는 1.928과 1.929 사이이고 γ=0.2에서 δ 임계점은 5.5460418과 5.5460419 사이다.

[수치·기호 검증 (SymPy)](../certificates/system-strategies-p53-recovery-ietsyb20170025/verify.py) · 정확한 소거식과 실근 개수, 분기 양쪽의 안정성 부호를 검증했다. 두 단면에서 별도 구간 연산으로 첫 리아푸노프 계수의 음수 부호를 확인했다.

[검증 인증서](../certificates/system-strategies-p53-recovery-ietsyb20170025/certificate.json) · [등록 원본과 검증 범위](../problems/system-strategies-p53-recovery-ietsyb20170025.json)

### 문제 분해 (로드맵)

두 계수를 함께 바꾸는 경우의 전역 진동과 지속 시간, 비음 약물 입력을 포함한 폐루프 전체의 수렴과 실제 도달 범위가 남는다.
