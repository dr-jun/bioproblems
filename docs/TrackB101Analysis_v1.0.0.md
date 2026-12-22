# Track B 제101차 수학 검증

기존 질문과 수학적 범위를 보존했다. 상태는 원문 모형에 대한 판정이다. 임상 효과나 치료 권고로 확대할 수 없다. 기존 결과의 독립 재검증과 추가 분석이며 저자가 남긴 추측의 최초 풀이로 집계하지 않는다.

## 종양 클론의 계통수와 표지 변화 확률 · [bitphylogeny-probabilistic-framework-r-s1305901505926](https://bioproblems.org/api/problems/bitphylogeny-probabilistic-framework-r-s1305901505926)

**부분 해결** · [PMC4359483](https://pmc.ncbi.nlm.nih.gov/articles/PMC4359483/) · NIH iCite 76회 · BitPhylogeny, Eqs. (1)–(12), Tree-structured stick-breaking and the two transition models

유한한 이진 표지 M개와 관측 N개에서 클론의 구성과 계통수를 동시에 추론한다. 깊이·폭이 무제한인 분할 사전분포, 표지의 가역·비가역 전이, 임계값 관측을 모두 구분한다.

νᵥ∼Beta(1,α₀λ^depth) | E[Rₙ]=∏_{j<n}α₀λʲ/(1+α₀λʲ) | p=b+(a−b)w

**판정**  원문이 고정한 λ=2에서는 무한 계통수의 유한 노드들이 확률 1을 나누어 갖는다는 주장이 거짓이다. 평균 누락 질량의 양의 하한과 정상화 조건을 증명했다.

### 별도 수학 논증

**무한 분할의 결손.** 깊이 0인 뿌리로 질량 1이 들어온다고 하자. 한 노드가 ν 비율을 보유하고 나머지를 자녀에게 넘긴다. 독립 Beta(1,γ) 막대 분할에서 m개 형제 이후 남은 비율의 기댓값은 (γ/(1+γ))ᵐ이다. 감소수렴으로 형제 전체에 배정되지 않는 비율은 거의 확실히 0이다. 노드 수가 가산이므로 이 결론은 모든 부모에서 동시에 성립한다.

Rₙ을 깊이 n에 도달한 총질량이라 두자. 식 (1)의 독립 베타분포와 조건부 기댓값으로 E[Rₙ₊₁]=E[Rₙ]/(1+1/(α₀λⁿ))이다. 원문의 Inference에서 α₀=0.3, λ=2, γ=0.1을 고정한다. E[R₄]=81/2431이고 n≥0에 대해 E[R₄₊ₙ]≥(81/2431)(7/12+5/(12·2ⁿ))다. 실제로 다음 단계에서 곱하는 수는 1/(1+5/(24·2ⁿ))이고 괄호 값은 1 이하이므로 손실이 5/(24·2ⁿ)를 넘지 않는다. 따라서 무한 깊이로 빠지는 질량의 평균은 적어도 (81/2431)(7/12)>0.01이다. Rₙ은 [0,1] 안에서 감소하므로 극한과 기댓값을 교환할 수 있다. 원문처럼 합이 거의 확실히 1이면 이 평균이 0이어야 하므로 모순이다. 이 반례는 원문의 수식과 수치 조합을 겨냥한다. 실제 구현에서 별도 절단을 했는지는 판정하지 않았다.

**보정.** 0<λ≤1이면 비율이 α₀/(1+α₀)<1 이하라서 잔여 질량이 거의 확실히 0이다. λ>1이면 충분히 늦은 j 이후 1/(α₀λʲ)의 합을 1 미만으로 만들 수 있어 같은 하한 논증이 성립한다. 따라서 이 무한 모형에서 0<λ≤1이 필요충분하다. 깊이 상한을 별도로 정해 끝 노드에서 모두 보유하게 하는 방법도 있지만 유한 모형으로 바뀐다.

**표지 전이.** 식 (4)의 표지 인덱스는 관측 수 N이 아니라 M이다. 가령 M=2, N=1에서 두 독립 공정 이진 표지를 하나의 인자만으로 표현하면 네 조합의 총 질량은 2이고 보정한 곱은 1이다. 각 표지에서 두 라플라스 성분의 임계 초과확률이 a>b이면 실제 초과확률은 b+(a−b)w다. η=1, 중심 ±1, 척도 1에서는 a=1/2, b=exp(−2)/2다. 흡수상태에서 w=1을 주어도 실제 확률은 1/2이다. 목표 p∈[b,a]에서만 w=(p−b)/(a−b)로 보정할 수 있다. 밖에서는 성분을 임계값 양쪽에 절단하고 정규화해야 정확한 이진 전이가 가능하다. 가역 전이행렬은 정상행을 복제한 Π에 대해 Π+exp(−ρt)(I−Π)이고 비가역 모형의 정상상태는 흡수상태다. 베이지안 공동 추론에 필요한 확률법칙의 오류를 밝혔지만 종양의 실제 계통수 자체를 반증한 것으로 세지 않았다.

### 검증 범위와 오식 감사

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/ClonalThresholdKernel.lean) · 네 단계 이후 모든 깊이의 잔여량 하한과 정규화 실패, 보정 재귀의 수렴, 임계확률 혼합식의 반례와 역산
- [수치·기호 검증 (SymPy)](../certificates/bitphylogeny-probabilistic-framework-r-s1305901505926/verify.py) · 형제 분할 보존, 꼬리 상한과 40단계 검산, 전이 반군과 혼합 가중치
- 원문 대조 · 식 (1)·(2)의 정규화와 명시된 λ=2가 충돌한다. 식 (4)는 M개 표지마다 혼합 전체를 곱해야 한다. 식 (5)의 임계확률도 혼합계수와 일반적으로 다르다.
- 문제 분해 (로드맵) · 수정한 사전분포에서 원자료의 클론 수·구성·최빈 계통수를 함께 재추정하고 기존 보고와 대조.
- [등록 질문](../problems/bitphylogeny-probabilistic-framework-r-s1305901505926.json) · [가정과 증인](../lean/BioProblems/Statements/ClonalThresholdKernel.lean) · [인증서](../certificates/bitphylogeny-probabilistic-framework-r-s1305901505926/certificate.json)
- 원문 SHA-256 `0fff4e117bee6a09c22ac3d0576875e85bc7750a846002479167eb8fa12e2e57`

## 전립선암 방사성의약품의 신장 누적 방사능과 모형 선택 · [population-based-model-selection-emedi202301007](https://bioproblems.org/api/problems/population-based-model-selection-emedi202301007)

**완전 증명** · [PMC11384081](https://pmc.ncbi.nlm.nih.gov/articles/PMC11384081/) · NIH iCite 12회 · Eqs. (1)–(22), Tables 1–2, NLME-PBMS, leave-one-out and Discussion

13명 46개 측정값, 11개 후보, 시각 적합성 및 변동계수 0.50 미만, 보정 정보기준과 모형 평균에 대한 오차를 구분한다. 후보별 시간적분과 선택의 경계·비유일성까지 판정한다.

TIA=ΣAⱼ/(λphys+λⱼ) (부호 포함) | AICc=−2log L+2NK/(N−K−1) | wᵢ=exp(−Δᵢ/2)/Σⱼexp(−Δⱼ/2)

**판정**  논문이 정한 선택 기준에서 f3a가 유일하게 우세하다. 모형 평균과의 오차를 최소화하면 f3c가 선택된다. 기준을 바꾸면 답이 달라지는 이유와 인쇄 수치 오류를 밝혔다.

### 별도 수학 논증

**시간적분.** 식 (1)–(11)의 각 부호 있는 항 A exp(−(λphys+λ)t)는 A/(λphys+λ)로 적분된다. λphys=log(2)/6.6443일>0이고 λ≥0이라 λ=0도 유한하다. 적합 이전의 음의 항과 식 (8)의 합 계수도 같은 선형식에 넣는다. 여러 속도가 같으면 먼저 계수를 더해도 적분이 같다. f3a의 비음수 진폭 A,B에 대해 A+B>0이면 f3b의 비율은 A/(A+B), f3c는 B/(A+B)로 두어 같은 곡선을 나타낸다. 한 진폭이 0이면 끝값이고 둘 다 0이면 비율은 정해지지 않으나 적분은 0이다. 곡선의 등가성은 식 (12)의 서로 다른 모수에 적용한 혼합효과 분포의 등가성을 함의하지 않는다.

**선택 규칙.** 유한한 양의 최대우도 L과 N>K+1을 가진 적합 모형에서 식 (14)의 벌점은 2NK/(N−K−1)이다. N=K+1은 분모가 0이고 이하는 방법의 적용 범위 밖이다. 우도가 0이면 점수를 무한대로 처리하고 모든 후보가 부적격이면 선택은 보류한다. 원문에서 P를 최소화한다고 한 설명을 그대로 쓰면 같은 K일 때 L=1보다 L=2 쪽의 점수가 낮아지는 식과 충돌한다. 최대우도를 사용하거나 최소화하는 양을 −2log L로 정의해야 한다. 식 (16) 분모는 모든 적격 후보에 걸쳐 j=1부터 F까지 더한 하나의 값이어야 한다. 인쇄된 하한을 각 행 i로 읽어 동일 가중치 두 개에 적용하면 1/2+1=3/2다. 보정식은 합이 1이고 지수함수가 엄격히 증가하므로 최소 점수와 최대 가중치의 집합은 동률까지 정확히 일치한다.

**원래 자료에 대한 판정.** N=46, 13명의 신장 자료에서 표 1에 보고된 적합 결과를 입력으로 사용했다. 시각 판정과 최대 변동계수 <0.50을 모두 적용한다. f4b, f5a, f5b, f5c, f6a, f6b는 탈락한다. 남은 f3a, f3c, f4a, f3b, f2a의 가중치는 각각 51.72, 22.37, 18.96, 3.84, 3.11%이며 개별 반올림 오차 0.005%p에도 순서가 바뀌지 않는다. 따라서 논문의 질문에 대한 해당 자료와 기준의 답은 f3a이고, 새 환자에게 적용할 때 적분은 A₁/(λ₁+λphys)+A₂/λphys이다. 환자 한 명씩을 뺀 경우는 상위 세 함수만 비교한 별도 분석으로 원문에서 13번 중 12번 같은 선택이었다.

**다른 기준과 오식.** 표 2에는 모형 평균 대비 상대오차의 제곱평균제곱근이 f3c 2.0%, f3a 2.4%, f4a 4.5%, f2a 16.5%, f3b 23.5%로 주어진다. 식 (21)의 정의되지 않은 TIAC_MA는 설명에 맞게 TIA_MA로 읽고, 기준값이 양수일 때 RD=TIAⱼ/TIA_MA−1이다. 분모를 임의 배율로 바꾸면 TIAⱼ=2, TIA_MA=1의 100% 편차도 달라진다. 기준 0에서 상대오차는 정의되지 않는다. 이 오차는 참 누적량에 대한 정확도와 구별된다.

식 (20) 뒤 가정대로 세 방법의 우도가 같고 K=7,26,27이라면 벌점 차의 절반을 음의 지수에 넣는다. 두 작은 분율은 약 2.19978×10⁻²⁴ 및 5.17315×10⁻²⁷이다. 특히 K=26의 지수는 −55보다 크고 exp(55)<10²⁴이며 공통 분모는 3 이하라서 백분율은 100/(3·10²⁴)보다 크다. 인쇄된 2.2×10⁻²⁴%는 이 하한보다 작다. 이 오류는 우승 후보를 바꾸지 않는다. 판정은 공개된 적합 통계와 원래 선택 규칙에 대한 증명이다. 환자별 원자료의 재적합이나 모든 장기에서 같은 함수가 최적이라는 주장을 포함하지 않는다.

### 검증 범위와 오식 감사

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/RenalActivitySelection.lean) · 보정 가중치의 공통 분모와 반례, 정보기준과 순위, 반올림에도 유지되는 5개 후보의 순서, 잘못된 백분율의 엄밀한 하한
- [수치·기호 검증 (SymPy)](../certificates/population-based-model-selection-emedi202301007/verify.py) · 11개 함수 각각의 원시함수·무한 적분, 모수 벌점, 동등한 곡선 매개화와 두 성능 기준
- 원문 대조 · 식 (16)의 합 하한과 식 (21)의 분모 표기를 바로잡았다. 식 (14) 뒤의 P는 우도여야 한다. 식 (20) 뒤 IBMS의 2.2×10⁻²⁴는 분율이며 백분율은 약 2.2×10⁻²²%다.
- 문제 분해 (로드맵) · 명시한 원 모형의 수학 질문에 남은 필수 분기 없음.
- [등록 질문](../problems/population-based-model-selection-emedi202301007.json) · [가정과 증인](../lean/BioProblems/Statements/RenalActivitySelection.lean) · [인증서](../certificates/population-based-model-selection-emedi202301007/certificate.json)
- 원문 SHA-256 `adcad0df5ae06d9c3d0aeac6323b6dea57753068e2d59a090a8864a03e5619ef`

## 간이식 전 간암 유무와 타크로리무스 흡수 차이 · [population-pharmacokinetics-tacrolimus-har20241449535](https://bioproblems.org/api/problems/population-pharmacokinetics-tacrolimus-har20241449535)

**부분 해결** · [PMC11385303](https://pmc.ncbi.nlm.nih.gov/articles/PMC11385303/) · NIH iCite 8회 · Methods, covariate selection, Tables 1–3, final PopPK model and Discussion

간암 118명 및 비교군 78명의 약동학적 군 차이를 검토한다. 개별 효과와 체중·직접 빌리루빈 보정, 혼합효과 추정 오차와 유의성, 단일 구획 및 선형 소실을 포함한다.

C(t)=Da(exp(−kt)−exp(−at))/(V(a−k)) | CL=37.6 exp(ηCL)(DBIL/22.1)^−0.188 | V=1710 exp(ηV)(WT/70)^1.4

**판정**  단일 구획의 농도 곡선이 동일해도 흡수율과 분포용적이 달라지는 정확한 대칭을 증명하고 보고된 군 차이를 검토했다.

### 별도 수학 논증

a=Ka, k=CL/V로 놓는다. 단회 경구 입력에서 흡수 구획을 Da exp(−at)의 유입률로 표현하면 중앙 농도는 위 식이다. a=k이면 Dkt exp(−kt)/V이며 시간적분은 두 경우 모두 D/CL이다. a와 k를 교환하고 V를 kV/a로 바꾸면 같은 곡선이며 CL도 같다. 선형 중첩이므로 어떤 일정의 같은 다회 입력에도 성립한다. 양의 간격 h에서 반복 정상 직전값은 Da/[V(a−k)]에 1/(exp(kh)−1)−1/(exp(ah)−1)을 곱한 값이다. 흡수가 더 빠르다는 제약을 추가하거나 별도 자료가 있어야 이 대칭을 구분한다.

표 2의 0.354와 0.221 차이는 비교군 대비 약 60.18%다. 비교군 흡수율의 개인차 모수에 붙은 4959% 표시는 정밀도 해석에 주의를 요구한다. 우도비의 정규 근사가 성립할 때만 목적함수 차이 7.50은 자유도 2에서 꼬리확률 exp(−3.75)<0.05, 자유도 6에서는 exp(−3.75)(1+3.75+3.75²/2)>0.05이다. 논문의 단일 공변량 기준 3.84, 6.63을 전체 군별 분리에 자동 적용하지 않았다. 혈중 농도 모형에서 진단 변수가 빠졌다는 사실만으로 두 군의 동등성을 확정할 수 없다.

### 검증 범위와 오식 감사

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/TransplantTacrolimusContrast.lean) · 흡수율과 소실률 교환, 분포용적 및 면적 불변성, 흡수율 차이의 반올림 경계
- [수치·기호 검증 (SymPy)](../certificates/population-pharmacokinetics-tacrolimus-har20241449535/verify.py) · 구획 방정식, 같은 속도 극한, 반복 투여 직전 농도와 조건부 우도비 비교
- 원문 대조 · 표 2의 흡수율 60.2% 차이는 산술적으로 맞는다. 목적함수 7.50 감소의 검정 자유도는 모수별 단계 검정과 구분해야 한다.
- 문제 분해 (로드맵) · 실제 군 차이의 유의성에 필요한 공동 우도와 모수 제약, 원자료 및 불확실성 평가.
- [등록 질문](../problems/population-pharmacokinetics-tacrolimus-har20241449535.json) · [가정과 증인](../lean/BioProblems/Statements/TransplantTacrolimusContrast.lean) · [인증서](../certificates/population-pharmacokinetics-tacrolimus-har20241449535/certificate.json)
- 원문 SHA-256 `a22261c33a8caa368307a2a8827dbc88599c542d1d9e9679ce30cd5d187aff11`

## 소아 비만과 판토프라졸 제거 속도 · [evaluation-obesity-related-physiologic-101002jcph6122](https://bioproblems.org/api/problems/evaluation-obesity-related-physiologic-101002jcph6122)

**부분 해결** · [PMC11865358](https://pmc.ncbi.nlm.nih.gov/articles/PMC11865358/) · NIH iCite 1회 · Eqs. (8)–(14), Table 2, base model selection and exposure simulations

소아 39명, 두 구획의 선형 소실과 흡수 지연, 체중·대사형·비만의 조건부 효과, 간 기능에 대한 인과 가설과 투여 후 24시간 노출을 구분한다.

CL=6.3 (TBW/70)^p ·0.79^IM·0.07^PM·0.82^WS·exp(η) | AUC₀ᵀ=(Davailable−M(T))/CL

**판정**  체중 보정 지수와 대사형 효과에 같은 모수 번호를 쓴 식의 모순을 보이고 분리한 뒤 제거 속도와 노출의 관계를 도출했다.

### 별도 수학 논증

본문은 용적에 1, 청소율에 0.75의 지수를 고정한다고 설명하나 표 2는 V1,CL,V2,Q 순서로 1,1,0.75,0.75를 제시한다. 어느 쪽에서도 V2와 Q의 지수는 양수다. 그러나 식 (10)–(12)에서 IM과 PM의 θ₁₂, θ₁₃을 그대로 공유하면 표의 0.79와 0.07이 exp(양수)가 되어야 하므로 불가능하다. 독립적인 체중 지수 pV1,pCL,pV2,pQ와 대사형 로그계수 log(0.79), log(0.07), 비만 로그계수 log(0.82)를 사용하면 기준 체중에서 표의 효과가 복원된다. 두 배 체중에서는 2와 2^0.75가 달라 두 기재 방식을 구별한다.

체중과 대사형 및 개인 효과가 같다면 CL 비는 0.82다. 같은 이용 가능 투입량 D를 가지고, 흡수 지연 중인 양도 미흡수 잔량에 넣어 전 구획을 합하면 내부 이동은 상쇄되고 총량 감소율은 CL 곱하기 중앙 농도다. 무한 시간 노출의 비는 50/41이다. 시간 T의 비만군 잔량 a와 비교군 잔량 b에서는 a<0.18D+0.82b일 때만 비만군 노출이 더 크다. 따라서 전 시간 비를 논문의 24시간 기하평균 예측비 1.20과 동일시할 수 없다. 이 계산은 동일한 투입량과 이용률을 전제로 하며 처방을 결정하지 않는다.

### 검증 범위와 오식 감사

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/PediatricAllometryAudit.lean) · 같은 모수로 표현할 수 없는 지수와 대사형, 독립 지수로 보정, 물질수지와 잔량 조건
- [수치·기호 검증 (SymPy)](../certificates/evaluation-obesity-related-physiologic-101002jcph6122/verify.py) · 공변량 배율, 2배 체중의 지수별 차이, 누적 노출과 유한 시간 잔량
- 원문 대조 · 식 (10)과 (11)–(12)의 θ₁₂와 θ₁₃ 중복을 분리했다. 본문과 표 2의 CL 및 V2 체중 지수 순서도 달라 양쪽을 구분했다.
- 문제 분해 (로드맵) · 실제 분석 제어문에서 채택한 지수와 개인별 잔량, 간 생리 변수가 미치는 인과 효과 및 24시간 노출의 독립 검증.
- [등록 질문](../problems/evaluation-obesity-related-physiologic-101002jcph6122.json) · [가정과 증인](../lean/BioProblems/Statements/PediatricAllometryAudit.lean) · [인증서](../certificates/evaluation-obesity-related-physiologic-101002jcph6122/certificate.json)
- 원문 SHA-256 `0b75718d104e08ce8487cc66c7ed8bdb69ded9dbedc40e8efd2c2bd7c1fae2b5`

## 유방암 표현형 전환과 병용 효과의 구분 · [regulatory-network-spatial-reveal-cooperativ-12885026156912](https://bioproblems.org/api/problems/regulatory-network-spatial-reveal-cooperativ-12885026156912)

**부분 해결** · [PMC13036952](https://pmc.ncbi.nlm.nih.gov/articles/PMC13036952/) · NIH iCite 1회 · Eqs. (1)–(3), (6)–(13), Fig. 4, plastic phenotype switching

원문의 단일·이중·삼중 표현형과 비가소성 경계, 양의 점유율과 전이 속도, 정적 공존과 동적 전환의 차이를 구한다. 공간에서의 병용 효과를 별도 필수 분기로 남긴다.

QAB=k, QBA=kπA/πB | QEH=k, QHE=kπE/πH, QHM=ℓ, QMH=ℓπH/πM

**판정**  동일한 표현형 비율에서도 전환 속도가 달라질 수 있음을 증명하고, 두 반응의 공존에 따른 혼합 효과를 분리했다.

### 별도 수학 논증

세 상태를 E,H,M, 양의 정상분포를 a,b,c라 하자. 생성행렬 Q의 양방향 유량은 첫 변에서 ak, 둘째 변에서 bℓ로 일치한다. 따라서 −⟨x,Qx⟩π=ak(xᴇ−xʜ)²+bℓ(xʜ−xᴍ)²다. k와 ℓ이 모두 양수이면 상수 방향만 영공간이므로 정상분포가 유일하다. u=k, v=ak/b, w=ℓ, z=bℓ/c일 때 두 비영 감쇠율은 합 u+v+w+z, 곱 uw+uz+vz를 가지며 판별식은 (u+v−w−z)²+4vw다. 양의 서로 다른 두 값이다. 한 변만 사라지면 두 연결 성분의 초기 질량이 각각 보존되고, 둘 다 0이면 모든 분포가 정지한다. 점유율 0은 비율식을 적용하지 않고 양의 지지집합에서 따로 정의해야 한다.

두 상태에서는 B의 비율이 πB+(pB(0)−πB)exp(−kt/πB)이다. 모든 속도의 공통 배수는 정상비를 보존하며 시간축만 바꾼다. 두 표현형의 비율이 x,1−x이고 두 반응 지표가 각각 (A,C),(B,D)이면 같은 세포에서의 곱 평균에서 전체 평균들의 곱을 뺀 양은 x(1−x)(A−C)(B−D)이다. 조건부 상호작용이 없어도 이 항이 0이 아닐 수 있다. 공존에 따른 혼합 효과만으로 병용의 인과적 상승작용을 확정하지 않았다.

### 검증 범위와 오식 감사

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/BreastTumourPlasticityChain.lean) · 상세균형과 에너지 항등식, 두 비영 고유값의 분리, 혼합 공분산 분해
- [수치·기호 검증 (SymPy)](../certificates/regulatory-network-spatial-reveal-cooperativ-12885026156912/verify.py) · 행합, 정상분포, 양의 전환 모드와 연결이 끊어지는 경계
- 원문 대조 · 가중치가 0인 상태에 원문 비율을 대입할 수 없다. 양의 점유율에서는 두 생성행렬이 균형을 만족한다.
- 문제 분해 (로드맵) · 세포 이동과 위치별 노출, 병용 후 종양 부담의 상호작용을 포함하는 공간 모형 전체의 비교.
- [등록 질문](../problems/regulatory-network-spatial-reveal-cooperativ-12885026156912.json) · [가정과 증인](../lean/BioProblems/Statements/BreastTumourPlasticityChain.lean) · [인증서](../certificates/regulatory-network-spatial-reveal-cooperativ-12885026156912/certificate.json)
- 원문 SHA-256 `539d36ad0c3b8391e597c25f36b918e4c5a60e53793e9420933e1f08b6a55d18`

## 펨브롤리주맙 투여 간격 변경과 농도 변동 · [pharmacokinetic-variability-pembrolizu-jitc2026015204](https://bioproblems.org/api/problems/pharmacokinetic-variability-pembrolizu-jitc2026015204)

**부분 해결** · [PMC13331044](https://pmc.ncbi.nlm.nih.gov/articles/PMC13331044/) · NIH iCite 0회 · Determination and validation of the PK model, V and Cl equations, Fig. 3, Statistics

3주에서 6주 간격으로 바뀐 66명의 단일 구획 모형, 알부민과 체표면적, 요법별 분포용적 및 개인 내 변동을 반영한다. 농도 변화와 실제 이상반응의 관련성을 구분한다.

V=5339 A^−1.02 B^1.64 exp(ηV) | CL=110 A^−1.29 B^1.86 exp(ηCL) | q=exp(−τCL/V)

**판정**  투여 간격과 양이 함께 두 배가 되는 선형 모형에서 평균 노출이 같아도 최고 농도와 다음 투여 직전 농도가 반대로 변함을 증명했다.

### 별도 수학 논증

A,B는 각각 중앙값으로 나눈 알부민과 체표면적이다. 소실률은 (110/5339)A⁻⁰·²⁷B⁰·²²exp(ηCL−ηV)이다. 두 요법에서 이 값과 용적이 같고 주입 시간이 동일하면, 한 번의 투여가 주입 종료 시점에 기여하는 농도를 z로 놓을 수 있다. 일정 주입시간 u>0에서는 z=(D/V)(1−exp(−ku))/(ku)이고 u→0에서 D/V가 된다. 간격 τ, k>0이면 0<q=exp(−kτ)<1이다.

정상 주입 종료값은 P=z/(1−q), H=2z/(1−q²)다. 최고 농도비는 2/(1+q)>1, 다음 투여 직전값의 비는 2q/(1+q)<1이다. 같은 주입시간으로 생기는 공통 인자는 비에서 소거된다. 고정 CL의 평균 노출률 D/(CLτ)는 같다. 직전 짧은 간격을 마친 시점에 첫 두 배 투여를 하면 그 종료값 qP+2z는 새 정상값보다 zq/(1+q) 높고 이후 차이는 매번 q²배가 된다. q→1에서 두 비는 1에 접근하지만 소실률이 정확히 0이면 유한 정상농도는 없다.

공통 배율은 표준편차와 평균을 같이 바꾸므로 양의 평균에서 변동계수는 불변이다. 논문 그림 4는 변경 전 변동계수와 이후 이상반응의 연관성을 다룬다. 변경으로 생긴 단순 최고농도 배율과는 구별해야 한다. 요법별 V가 변하면 해당 요법의 z와 q를 다시 구해야 한다.

### 검증 범위와 오식 감사

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/PembrolizumabIntervalAudit.lean) · 정상 최고·최저 농도비, 엄격한 방향 차이와 전환 직후 과도응답
- [수치·기호 검증 (SymPy)](../certificates/pharmacokinetic-variability-pembrolizu-jitc2026015204/verify.py) · 공변량 지수, 첫 최고 농도, 회복 점화식, 주입시간 보정 및 변동계수 불변성
- 원문 대조 · V의 두 요법별 임의효과가 같을 때의 조건부 공식이다. 논문은 서로 다른 효과를 허용하므로 보편적인 환자별 증가율로 읽지 않았다.
- 문제 분해 (로드맵) · 개인별 임의효과와 이상반응 발생시점, 투여 주기 안팎의 변화 및 보정 회귀분석 재현.
- [등록 질문](../problems/pharmacokinetic-variability-pembrolizu-jitc2026015204.json) · [가정과 증인](../lean/BioProblems/Statements/PembrolizumabIntervalAudit.lean) · [인증서](../certificates/pharmacokinetic-variability-pembrolizu-jitc2026015204/certificate.json)
- 원문 SHA-256 `9a7ca933d2dc03a2deab1c3114c40679c63bd5c62971334582f1c69ba458c299`
