# Track B 수리 검증 · 20261222T1600E

등록 질문과 수학 명제 원문은 각 문제 JSON의 scope_audit에 고정했다. 아래 수학 논증 중 형식증명과 기호 인증서에 표시된 부분만 각 도구가 검사했다. 논문의 모형에 관한 결론이며 개별 임상 판단에 적용하지 않는다. 인용은 2026년 12월 22일 조회 기준이다.

<a id="WoundDiameterEllipse"></a>

## 피부 상처 크기와 각질형성세포의 기계 감지 · `spatiotemporal-dynamics-piezo1-localiz-7554elife65415`

[원논문](https://doi.org/10.7554/eLife.65415) · [전문](https://pmc.ncbi.nlm.nih.gov/articles/PMC8577841/) · [인용 153회](https://europepmc.org/article/MED/34569935) · [문제 분해 (로드맵)](../problems/spatiotemporal-dynamics-piezo1-localiz-7554elife65415.json)

PMC8577841 · In vivo wound healing assay, day 6, and migration analyses

피부 각질형성세포가 기계 자극을 감지해 상처를 메우는 과정에 PIEZO1은 어떤 영향을 미치는가?

상처의 장·단축 지름으로 구한 면적, 상대적 치유 비교, PIEZO1에 의한 각질형성세포의 이동과 재상피화 기전을 유지한다.

Methods의 지름 표기 반례와 보정

원문처럼 짧은 축과 긴 축을 지름으로 읽으면 상처 면적 식이 타원 면적의 정확히 4배가 된다. 모든 측정에 같은 환산법을 적용했다면 면적의 순위와 비율은 보존된다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/WoundDiameterEllipse.lean)　반지름으로 정의한 타원 넓이와 지름 곱의 관계, 양수에서의 엄격한 과대평가, 원의 반례, 순서와 비의 보존.
- [수치·기호 검증 (SymPy)](../certificates/spatiotemporal-dynamics-piezo1-localiz-7554elife65415/verify.py)　타원 단면 적분, 오차 배율, 원과 상대 변화, 두 지름 오차의 교차항.
- 비공허성 사례　지름이 각각 2인 원의 면적은 π이지만 기재식은 4π다.

서술은 6일째 상처의 두 지름을 측정한다고 명시한다. 반지름 a=dL/2, b=dS/2라 놓고 단위원을 두 방향으로 늘리면 넓이는 πab다. 단면 적분으로도 −1부터 1까지 2ab√(1−u²)를 적분해 같은 값을 얻는다. 따라서 두 수치가 실제로 지름이라면 보정식은 πdSdL/4이다. 반지름을 사용했다면 고쳐야 할 부분은 변수 설명이다.

같은 양수 4를 곱하는 변환은 순위와 분모가 양수인 비를 바꾸지 않는다. 실제 도표에서 일괄적으로 잘못된 단위를 썼다거나 PIEZO1의 효과 방향이 뒤바뀌었다고 결론내릴 수 없다.

실제 기록값이 지름인지 반지름인지, 비타원형 상처의 경계, 세포 이동과 조직 재상피화의 인과 경로를 판정해야 한다.

<a id="TranscriptPeakTies"></a>

## 세포주기 발현 정점과 항암제 감수성 · `expression-dynamics-periodic-transcrip-4077902200432w`

[원논문](https://doi.org/10.1186/s40779-022-00432-w) · [전문](https://pmc.ncbi.nlm.nih.gov/articles/PMC9762028/) · [인용 21회](https://europepmc.org/article/MED/36529792) · [문제 분해 (로드맵)](../problems/expression-dynamics-periodic-transcrip-4077902200432w.json)

PMC9762028 · Methods, circular three- and five-sample peak rules and ranking thresholds

세포주기별로 주기성을 보이는 전사체가 항암제 감수성을 예측하는 표지가 될 수 있는가?

8개 또는 10개 시점에서 순환 창의 최대값과 순위합, k₃와 k₅의 엄격 문턱, 동률, 전사체의 약물 반응 표지 기능을 구분한다.

기존 알고리즘의 동률 처리 반례와 판정 보정

8개와 10개 시점 모두에서 세 시점 창의 최대합이 동률이고 순위 기준도 양쪽이 통과하지만 가운데 값의 비율 때문에 정점 판정이 달라지는 정확한 반례를 구성했다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/TranscriptPeakTies.lean)　두 순환 배열의 모든 창 합과 순위합, k₃ 엄격 부등식과 동률 반례, 다섯 시점 창, 모든 동률 후보가 통과할 필요충분조건.
- [수치·기호 검증 (SymPy)](../certificates/expression-dynamics-periodic-transcrip-4077902200432w/verify.py)　두 크기의 순환 배열, 최대합 동률의 위치, 순위 문턱과 다섯 시점 창의 비율.
- 비공허성 사례　세 시점 합 34, 가운데 값 11, 순위합 19는 8개 표본 기준 두 문턱을 모두 넘는다.

원문은 최대합을 주는 중심을 택하고 큰 발현값에 높은 순위를 부여하는 기준을 사용한다. 예시 수열 (13,6,15,11,8,1,2,3)과 이 끝에 4,5를 추가한 수열을 고려한다. 값 자체의 동률은 없다. 첫 세 항과 세 번째부터 다섯 번째까지의 합이 모두 34다. 순위합은 각각의 수열에서 19와 25로 18 및 24를 엄격히 넘는다. 6/34는 0.3 미만, 11/34는 초과다.

최대합 M이 양수이면 모든 최댓값 위치가 통과할 조건은 그 위치들의 최소 순위합이 문턱을 넘고 최소 중심값의 10배가 3M을 넘는 것이다. 일부만 통과하면 처리 규칙에 의존한다고 표시할 수 있다. M=0이면 해당 비는 정의되지 않는다. 다섯 시점에서는 최대합 53, 가운데 세 항의 합 32, 순위합 30 또는 40이다. 32/53>0.6이고 15/32>0.3이다. 분자 지표 i는 본문의 중심 설명에 맞춰 n으로 읽었다. 위 예시는 출판된 실험의 관측값이 아니다.

실제 발현 자료의 동률 처리와 표본 순위 규약, 세포주별 위상 및 독립 자료에서의 항암제 감수성 예측력이 남는다.

<a id="ParticleSurvivalPooling"></a>

## 식도암 방사선 종류별 세포 생존과 손상 회복 · `differential-response-esophageal-cance-s1301401913269`

[원논문](https://doi.org/10.1186/s13014-019-1326-9) · [전문](https://pmc.ncbi.nlm.nih.gov/articles/PMC6615091/) · [인용 10회](https://europepmc.org/article/MED/31286978) · [문제 분해 (로드맵)](../problems/differential-response-esophageal-cance-s1301401913269.json)

PMC6615091 · Clonogenic survival assays, Results on survival and double-strand break repair

광자와 양성자, 탄소 이온을 조사한 식도암 세포에서 생존과 DNA 이중가닥 손상 회복은 어떻게 다른가?

세 종류 방사선에서 대조군으로 보정한 생존분율, 세 반복과 세 독립실험의 집계, DNA 손상 회복 속도 차이를 평가한다.

원문 생존 지표의 집계 순서와 관측 한계 분석

반복별 생존분율을 평균할 때와 집락 수를 먼저 합칠 때 조사 조건의 순위가 바뀔 수 있다. 두 시점이 일치해도 그 사이의 손상 신호는 정해지지 않는다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/ParticleSurvivalPooling.lean)　대조군 보정식의 조건, 세 반복의 가중 평균 비교 필요충분조건, 정수 집락 수 반례와 양수인 서로 다른 연속 경로의 끝점 일치.
- [수치·기호 검증 (SymPy)](../certificates/differential-response-esophageal-cance-s1301401913269/verify.py)　비율의 배율 불변성, 가중 차이 분해와 순위 역전 예시.
- 비공허성 사례　집락 수 1 대 2와 동일한 분모 4에서 생존분율은 1/2이다.

원문은 실험마다 세 반복을 평균한 다음 세 독립실험의 결과를 요약한다. 두 군의 분모가 동일한 예에서 반복별 비 x,y,z와 각 대조군 집락 수 a,b,c를 쓰면 합산 비와 단순평균 차이의 부호는 (a−b)(x−y)+(a−c)(x−z)+(b−c)(y−z)의 부호다. 대조군 집락 수가 0이면 그 반복의 비를 계산할 수 없다.

가상 예로 모든 분모가 200이고 대조 수가 (5,180,180)일 때 첫 조건 (5,45,45)은 단순평균 1/2이나 합산 비 19/73이다. 두 번째 조건 (2,72,72)은 두 방식 모두 2/5다. 첫 조건과 둘째 조건의 순위가 뒤집힌다. 같은 예를 세 독립실험에 반복해도 결론은 같다. 실제 자료의 반전이나 출판 오식으로 판정하지 않는다.

양수인 끝점 사이의 선형 경로에 t(T−t)를 더하면 끝점이 같고 구간의 중점은 다르다. 이는 손상 신호의 관측 간격 사이 변화에 관한 비유일성 예시다. 특정 복구 속도 법칙을 추가하면 별도의 식별성 검사가 필요하다.

각 세포주·조사 조건의 실제 독립실험별 집락 수, 잔류 손상 신호의 동역학과 생존 사이의 관계가 남아 있다.

<a id="GastricLymphomaToxicity"></a>

## 위 림프종 방사선 치료의 조사 범위와 정상 장기 부담 · `biophysical-acute-late-toxicity-ancers13061390`

[원논문](https://doi.org/10.3390/cancers13061390) · [전문](https://pmc.ncbi.nlm.nih.gov/articles/PMC8003236/) · [인용 9회](https://europepmc.org/article/MED/33808548) · [문제 분해 (로드맵)](../problems/biophysical-acute-late-toxicity-ancers13061390.json)

PMC8003236 · §§2.3–2.6, Eqs. (1)–(4), §3.3

위 림프종에서 계획 표적의 부피를 줄이는 것과 처방 선량을 낮추는 것은 정상 장기 부담 및 직접 독성에 어떤 차이를 만드는가?

선량과 계획 표적 부피가 다른 경우의 장기별 유효부피와 합병증 확률, 적분 하한과 지수 표기, 직접 독성 영향을 모두 다룬다.

출판 수식의 적분 및 부피 지수 반례와 보정

PMC 식 1의 적분 하한은 양의 무한대로 표시되어 중간점에서 확률이 −1/2이 된다. 하한을 음의 무한대로 고치면 1/2이고 선량 지수에 대해 비감소한다. 식 4의 1/m과 표준 부피 지수 1/n의 차이도 확인했다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/GastricLymphomaToxicity.lean)　가우스 적분의 전체값과 절반값, 역방향 적분 반례, 보정 확률의 단조성 및 여러 구간을 합한 유효선량에서 정규화 기준이 소거되는 항등식.
- [수치·기호 검증 (SymPy)](../certificates/biophysical-acute-late-toxicity-ancers13061390/verify.py)　잘못된 하한과 보정 하한의 정확한 적분값, 표준화 지수의 편미분과 두 지수 비교.
- 비공허성 사례　양의 가우스 정규화 상수가 존재하며 표준화 지수 0이 중간점이다.

정상조직 합병증 확률(normal tissue complication probability, NTCP)은 0과 1 사이여야 한다. 원문의 MathML에서 식 1의 적분 아래첨자는 ∞이고 위첨자는 t이다. 따라서 t=0에서 정규화된 양의 반직선 적분의 음수다. Φ(t)=1−∫ₜ^∞ φ(s)ds로 쓰면 이 문제가 사라진다. 모든 선량이 0일 때는 최대 선량에 의한 나눗셈을 피하고 유효선량을 0으로 연장한다.

원문은 m을 기울기, n을 부피 효과 모수로 둔다. 식 4의 1/m은 일반적인 1/n과 다르다. 양의 기준 D에 대해 D(Σvᵢ(dᵢ/D)^(1/n))^n=(Σvᵢdᵢ^(1/n))^n이다. 1/m을 쓰면 기준의 거듭제곱 D^(1−n/m)이 남는다. 예로 단일 선량 1, 상대 부피 1, m=1/2, n=1/4일 때 단순 정규화 기준을 2로 바꾸면 결과가 1에서 √2로 변한다. 이는 고정된 최대 선량을 임의로 바꿔도 되는 치료 계획을 뜻하지 않는다. 수학적 정규화 성질의 차이다. 비교 규약은 Philips Reference Guide의 Lyman–Kutcher 항목을 참조했다.

따라서 m, n, TD50이 고정된 장기에서는 보정 지표 Dmax·Veff^n의 대소로 모형 확률 방향을 판정한다. 기하학적 표적 부피 자체가 장기의 유효부피는 아니다. 출판된 식의 문제와 실제 분석에 사용된 소프트웨어의 수치 오류를 구분한다.

각 환자와 장기의 실제 선량·부피 히스토그램, 연구자가 계산에 쓴 지수와 임상 독성의 관계가 남는다.

<a id="RadioembolizationVoxelBias"></a>

## 간암 방사선색전술 영상의 방사능과 흡수선량 오차 · `comparison-methods-vivo-activity-i101002mp17174`

[원논문](https://doi.org/10.1002/mp.17174) · [전문](https://pmc.ncbi.nlm.nih.gov/articles/PMC11489031/) · [인용 2회](https://europepmc.org/article/MED/38772046) · [문제 분해 (로드맵)](../problems/comparison-methods-vivo-activity-i101002mp17174.json)

PMC11489031 · Activity quantification and Dosimetry algorithms, Eqs. (1)–(8)

간 종양 방사선색전술 뒤 영상의 움직임과 위치 오차가 방사능과 흡수선량 계산의 정확도에 어떤 영향을 미치는가?

움직임, 정합 오차, 측정 방사능과 투여 방사능의 차이, 세 선량 계산법의 편향과 실제 환자 정확도를 구분한다.

기존 보정식의 복원 조건과 반례

투여량으로 보정하면 지정한 영역의 총량은 정확히 보존된다. 모든 복셀의 참값까지 복원할 필요충분조건은 영역 안의 관측 분포와 참 분포가 비례하는 것이다. 두 복셀의 혼합은 총량 보존만으로 부족함을 보여준다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/RadioembolizationVoxelBias.lean)　유한 영역의 합 보존, 복셀별 복원의 교차곱 조건, 공통 배율 제거와 혼합 반례.
- [수치·기호 검증 (SymPy)](../certificates/comparison-methods-vivo-activity-i101002mp17174/verify.py)　지수 붕괴 적분, 정규화, 혼합 후 총량과 국소 오차, 상대 오차의 척도 불변성.
- 비공허성 사례　두 관측량 2와 3의 합을 10에 맞추면 첫 값은 4가 된다.

식 6의 영역과 투여량을 고정한다. 참 방사능 xᵢ의 총합이 s>0이고 관측값 yᵢ의 합 t>0일 때 보정값은 syᵢ/t이다. 합은 s다. 모든 i에서 syᵢ=txᵢ이면 정확히 복원되며 역도 성립한다. 같은 복셀 부피와 선량 환산 상수를 적용하면 이 결과는 국소 침착 계산의 선량에도 적용된다. 영역 밖 누락, 총량 0 또는 분모가 다른 선량비에는 적용하지 않는다.

예로 참값 (1,3)을 절반씩 섞으면 (2,2)가 된다. 이 경우 두 총량이 같고 영상 방사능의 전체 편향은 0이지만 두 위치의 오차는 각각 +1과 −1이다. 합 보존은 식 7의 공간 합성곱과 식 6의 환산이 같은 결과라는 증거가 아니다. 식 4–8에서 대조한 정규화 부분에는 확정적인 오식이 없다.

환자별 관류 영역, 움직임과 영상 정합, 복셀 에너지 전달 차이에 따른 세 계산법의 실제 오차 순위가 남는다.

<a id="FibrosisWoundClosure"></a>

## 피부 상처의 닫힌 면적과 섬유화의 관계 · `fak-differentially-mechanoregulates-mi-terials5c00667`

[원논문](https://doi.org/10.1021/acsbiomaterials.5c00667) · [전문](https://pmc.ncbi.nlm.nih.gov/articles/PMC12445294/) · [인용 2회](https://europepmc.org/article/MED/40709893) · [문제 분해 (로드맵)](../problems/fak-differentially-mechanoregulates-mi-terials5c00667.json)

PMC12445294 · Wound area analysis at 0, 12, 24, 36, 48 h and migration results

서로 다른 조직 강성에서 초점접착키나아제(FAK)는 세포 이동 및 상처의 재생과 섬유화를 어떻게 조절하는가?

부드럽거나 단단한 환경에서 남은 상처 면적과 닫힌 비율, 시간 변화 및 FAK가 재생과 섬유화를 가르는 기전을 유지한다.

기존 영상 분석 지표의 용어 반례와 보정

원문의 100Tᵢ/T₀는 남아 있는 면적 비율이다. 닫힌 비율은 100에서 이를 뺀 값이다. 같은 숫자를 폐쇄율로 읽으면 시작과 끝이 바뀌고 집단 간 순서도 반대로 해석된다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/FibrosisWoundClosure.lean)　처음과 완전 폐쇄 시점의 반례, 두 기간 폐쇄율을 합치는 법, 기저 면적이 다른 두 표본의 순위 및 확대 조건.
- [수치·기호 검증 (SymPy)](../certificates/fak-differentially-mechanoregulates-mi-terials5c00667/verify.py)　0–48시간을 대표하는 다섯 예시의 상보성, 두 기간 합성, 배율 불변성과 확대 사례.
- 비공허성 사례　처음 면적 5에서 2로 줄면 닫힌 비율은 60%다.

원문은 세포가 아직 채우지 않은 면적을 추적했다고 설명한다. 이 경우 시작 때 Tᵢ=T₀이고 남은 비율은 100%, 닫힌 비율은 0%다. 완전히 닫히면 반대다. 식은 상처 면적이라는 이름과 일치하고, 그 직전 문장의 닫힌 면적 백분율이라는 해석과 충돌한다.

두 기간의 닫힌 백분율을 p,q라고 하면 전체는 p+(100−p)q/100이다. 중간 면적이 0이면 그 면적을 분모로 한 두 번째 비율은 정의되지 않는다. 면적이 처음보다 커지면 닫힌 비율은 음수가 된다. 분자와 분모를 같은 배율로 환산해도 비율은 변하지 않는다. 식과 문구의 불일치만으로 저자들이 실제 도표를 거꾸로 계산했다고 단정하지 않는다.

실험 그래프의 실제 처리값과 조직 강성별 이동·수축의 분리, 장기 재생 또는 섬유화로 이어지는 인과성이 남는다.
