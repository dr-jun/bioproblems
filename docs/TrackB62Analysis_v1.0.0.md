# BioProblems Track B 62 · 2026-12-21 · v1.0.0

등록된 질문과 가정을 유지했다. 기계 검증한 범위와 별도 논증을 구별한다. 인용은 달리 표시한 경우 외에는 NIH iCite 조회값이며 RCR은 분야 보정 상대 인용 비율이다. 임상 처방이나 인과 효과를 추정하는 자료가 아니다.

## 전구세포가 분화를 시작할 때 상관 지표가 커지는 조건 · [fate-decision-high-dimensional-nalpbio2000640](https://bioproblems.org/api/problems/fate-decision-high-dimensional-nalpbio2000640)

**부분 해결** · [원문](https://doi.org/10.1371/journal.pbio.2000640) · PMC5189937, Fig. 2 and I_C definition, S2 Appendix B, eigenmode argument · 인용 253 · RCR 6.73

**등록 수리 명제**  But how progenitor cells overcome the stability of their gene expression configuration (attractor) to exit the attractor in one direction remains elusive.

**등록 질문**  But how progenitor cells overcome the stability of their gene expression configuration (attractor) to exit the attractor in one direction remains elusive.

**고정한 식**  I_C = mean|R(gᵢ,gⱼ)| / mean R(Sₖ,Sₗ) | Cᵢⱼ = Qᵢⱼ/(1−λᵢλⱼ)

임계 모드가 모든 유전자에 같은 크기로 작용하면 유전자 상관은 1로 가도 세포 간 상관은 그대로다. 한쪽으로 분화하는 확률과 이 지표를 구분했다.

**형식증명 (Lean 4)**  가역인 2차 조르당 행렬의 고유공간이 한 직선인 반례, 정상분산 방정식의 해, 공통 이동의 소거와 상관의 1까지의 차이를 증명했다. [명제](../lean/BioProblems/Statements/LineageCriticalIndex.lean) · [증명](../lean/BioProblems/Proofs/LineageCriticalIndex.lean)

**수치·기호 검증 (SymPy)**  대각화 반례, 정상 공분산, 행별 중심화와 단위벡터들의 평균 상관을 검사했다. [검증 코드](../certificates/fate-decision-high-dimensional-nalpbio2000640/verify.py) · [인증서](../certificates/fate-decision-high-dimensional-nalpbio2000640/certificate.json)

**별도 수학 논증**

S2의 이산 선형화에서 대각화할 수 있는 실수 고유기저를 택하고 시간 독립 잡음의 모드 공분산을 Q라 두자. |λᵢ|<1이면 정상 공분산은 Cᵢⱼ=λᵢλⱼCᵢⱼ+Qᵢⱼ다. 한 모드만 +1로 접근하고 다른 모드의 절댓값은 균일하게 1 미만이며 기저와 그 역이 유계라고 하자. Q₁₁이 양의 하한을 갖고 Q가 유계이면 이 모드의 분산만 발산한다. 해당 고유벡터의 두 적재량이 0에서 떨어져 있으면 두 유전자의 절대 상관은 1로 간다.

그러나 세포별 평균을 빼면 상수벡터 방향의 변동은 정확히 사라진다. 예컨대 첫 모드 방향이 모든 성분이 같은 단위벡터, 나머지 모드의 고유값이 1/2, 잡음이 등방 정규분포이면 같은 나머지 모드 표본을 쓰는 결합에서 세포 간 상관은 표본별로 불변이다. 중심화 후 길이가 1인 n개 행 uᵢ의 서로 다른 쌍 평균은 (‖Σuᵢ‖²−n)/(n(n−1))이다. 이 값은 음수일 수 있으며 0이면 지표는 정의되지 않는다. 또한 좌우 대칭 흡수 경계와 대칭 초기 상태에서 증폭 모드의 부호를 바꾸면 양쪽 이탈 사건이 교환된다. 대칭 잡음에서 이탈이 거의 확실하면 각 확률은 1/2다. 분산 증가만으로 특정 계통 선택은 나오지 않는다.

**오식 감사**  S2의 식 6 다음에서 전계수가 대각화를 보장한다는 추론은 틀린다. 대각 성분이 1/2이고 위쪽 비대각 성분이 1인 행렬이 반례다. 대각화 가정 또는 직접 공분산 방정식이 필요하며 식 24의 감소도 일반적이지 않다.

**문제 분해 (로드맵)**  실제 전구세포의 비선형 유전자 조절망에서 이탈 방향을 선택하는 비대칭 요인과 계통별 확률은 남는다.

원문 파일 SHA-256  `b3e4d07397f4cd41a51580d3df8ae4f4caf7cbc2083cd57f6a12296848484b89`

## 장샘 줄기세포의 크기와 세포주기가 클론 경쟁에 미치는 영향 · [comparing-individual-based-approaches-nalpcbi1005387](https://bioproblems.org/api/problems/comparing-individual-based-approaches-nalpcbi1005387)

**부분 해결** · [원문](https://doi.org/10.1371/journal.pcbi.1005387) · PMC5330541, Eq. 13, Table 3 and Figs. 5–7, crypt clonal comparison · 인용 145 · RCR 5.04

**등록 수리 명제**  However, it remains unclear how these approaches compare when applied to the same biological problem, and what differences in behaviour are due to different model assumptions and abstractions.

**등록 질문**  However, it remains unclear how these approaches compare when applied to the same biological problem, and what differences in behaviour are due to different model assumptions and abstractions.

**고정한 식**  Aᵢ < r_CI Aᵢ(0) | Cᵣ(s)=∫₀ˢ 1{A(t)≥rA₀}dt | t_S+t_G2+t_M=10 h

장샘 모형들이 세포 면적을 다르게 계산해도 분열 시점의 분포가 일치하는 정확한 조건을 구했다. 압박이 언제 발생했는지가 중요하다.

**형식증명 (Lean 4)**  부분 구간별 세포주기 진척의 단조성, 잘린 분포의 모든 시계에 대한 비교 조건과 사라진 클론 수의 항등식을 증명했다. [명제](../lean/BioProblems/Statements/CryptClockComparison.lean) · [증명](../lean/BioProblems/Proofs/CryptClockComparison.lean)

**수치·기호 검증 (SymPy)**  절단 정규분포의 정규화와 밀도, 면적 경곗값에서의 작동시간과 두 일정 간 차를 대조했다. [검증 코드](../certificates/comparing-individual-based-approaches-nalpcbi1005387/verify.py) · [인증서](../certificates/comparing-individual-based-approaches-nalpcbi1005387/certificate.json)

**별도 수학 논증**

식 13에서 단위시간에 1씩 진행하는 G1의 누적 작동시간을 Cᵣ라 하자. 초기 기준면적은 양수다. 정해진 면적 경로와 독립인 G1 요구시간 G에 대해 G1 완료는 Cᵣ의 첫 G 도달이다. 이후 압박은 S, G2, M을 정지시키지 않는다. t까지 분화·탈락이 없는 경로에서는 t<10일 때 분열확률이 0이고, 그 외에는 F_G(Cᵣ(t−10))다. G는 평균 매개변수 2, 분산 매개변수 1인 정규변수를 0.01 이상으로 제한한 것이다. 따라서 두 모형의 분열시각 분포가 일치할 필요충분조건은 모든 s에서 max(0.01,Cᵣ(s))가 일치하는 것이다. 유한 관찰기간은 해당 구간에만 적용한다. 한 경로의 시계가 다른 경로보다 항상 빠를 조건도 같은 방식으로 얻는다. 등호면 작동한다. Cᵣ가 유한한 값에서 정지하면 분열하지 않을 확률까지 포함한다.

서로 다른 모형에서 같은 G를 짝지을 때 앞선 기준은 분열 순서까지 비교한다. 세포주기 이후의 압박과 G1 압박을 맞바꾸면 총 압박시간이 같아도 완료시점은 달라진다. 관찰 구간 중 마지막 생존 자손이 사라진 계통만 클론 수 감소로 세어야 한다. 분열 시 색을 물려받고 외부 유입이 없으면 레이블 집합 T⊆S이므로 감소량은 |S∖T|이다. 동일 색의 다른 계통을 하나로 세는 관측 오차는 별개다.

**오식 감사**  식 13은 엄격한 부등호다. 표 3의 10시간은 G1 이후 단계에만 적용한다. 대조한 범위에 식의 부호 오류는 없었다.

**문제 분해 (로드맵)**  높이 6의 경계 처리와 이동·탈락·분열로 면적 자체가 바뀌는 각 공간 모형의 결합분포, 단일 클론 도달시간의 차이는 남는다.

원문 파일 SHA-256  `abf21ab332424d2b4a63cd49cf3ee8da84b89d2e154abfbb6f1c02b119b8bcd4`

## 세포 수로 암세포의 약물 적응 속도와 편차를 구별할 조건 · [identifiability-phenotypic-adaptation-low-ce-nalpcbi1013202](https://bioproblems.org/api/problems/identifiability-phenotypic-adaptation-low-ce-nalpcbi1013202)

**부분 해결** · [원문](https://doi.org/10.1371/journal.pcbi.1013202) · PMC12204626, Eqs. 1–12 and 17, Figs. 2–7 and §§2–3 · 인용 4 · RCR 1.11

**등록 수리 명제**  Despite the increased prevalence of experimental studies that interrogate this phenomenon, there remains a lack of applicable quantitative tools to characterise data, and importantly to distinguish between resistance as a discrete phenotype and a continuous distribution of phenotypes. To address this, we develop a stochastic individual-based model of plastic phenotype adaptation through a continuously-structured phenotype space in low-cell-count proliferation assays.

**등록 질문**  We apply our framework to assess the identifiability of key model parameters in several population-level data collection regimes; in particular, parameters relating to the adaptation velocity and cell-to-cell heterogeneity.

**고정한 식**  dX=−ν(X−T)dt+βdW | λ=g+kX | V′=β²−2νV, m′=−ν(m−T)+kV, (log M)′=g+km

세포 수 평균만으로는 적응의 크기와 세포 간 이질성이 서로 바뀔 수 있다. 선형 모형에서 평균과 분산을 연속 관측하면 두 효과가 분리되는 조건을 구했다.

**형식증명 (Lean 4)**  확산계수의 수치 반례와 보정, 가우스 밀도 항등식, 평균이 같은 두 모수와 기울기·분산을 함께 쓴 복원 유일성을 증명했다. [명제](../lean/BioProblems/Statements/AdaptationMomentLaw.lean) · [증명](../lean/BioProblems/Proofs/AdaptationMomentLaw.lean)

**수치·기호 검증 (SymPy)**  보정 편미분방정식의 잔차, 절댓값 평균의 편차 미분, 출생·사멸 횟수의 2차 모멘트 식을 검증했다. [검증 코드](../certificates/identifiability-phenotypic-adaptation-low-ce-nalpcbi1013202/verify.py) · [인증서](../certificates/identifiability-phenotypic-adaptation-low-ce-nalpcbi1013202/certificate.json)

**별도 수학 논증**

식 1에서 독립 표준 브라운 운동을 쓰면 2차 변동률이 β²이다. 전 실수축에서 보정한 식 4의 밀도를 M(t) 곱하기 N(m,V)로 놓고 나누면 x의 0,1,2차 계수가 위 세 식에 의해 모두 사라진다. 초기 분산 V=β²/(2ν), 초기 평균 0, T=1, ν>0인 한 구간에서 h=(log M)′=g+B(1−exp(−νt)), B=k+k²V/ν이다. B≠0이면 −h″/h′=ν다. g와 k가 알려져 있고 k≠0이면 V=ν(B−k)/k²다. k 미지이면 ν=1에서 (k,V)=(1,1/2),(1/2,4)는 같은 평균 곡선을 낸다.

식 10–12의 독립성 근사에서 세포수 분산 W는 W′=2hW+M E|λ|이다. M>0, σ²=k²V이면 E|λ|=2σφ(h/σ)+h(2Φ(h/σ)−1)이다. φ와 Φ는 표준정규 밀도와 누적분포다. σ>0에서 미분은 2φ(h/σ)>0이며 σ=0의 극한은 |h|다. 따라서 평균과 분산 곡선으로 σ를 복원하고 k=B−σ²/ν, V=σ²/k², β=√(2νV)를 얻는다. β는 음이 아니라고 둔다. k=0이면 표현형이 관측에 나타나지 않는다. B=0이면 곡률 비를 쓸 수 없고 σ>0이어도 임의의 ν에 대해 k=−σ²/ν를 택할 수 있다. β=0, k≠0인 극한은 결정론적이다. 시간 미분을 아는 이상적 관측과 논문의 유한 표본 추정은 다르다.

**오식 감사**  식 4의 β는 식 1과 같은 기호라면 β²/2로 바뀌어야 한다. β=0.05일 때 두 식의 분산 증가율 차이는 39/400이다.

**문제 분해 (로드맵)**  비선형 식 17과 유한 시점 표본의 실제 식별력, 이산 내성 모형과 연속 모형의 전반적인 구별은 남는다.

원문 파일 SHA-256  `7047a8cf11ea8256571a8dbe94604d7eca810e34e819801fa57dc15633a14659`

## 암세포 침윤 모형에서 허용되는 진행파 속도와 모양 · [investigating-wave-profiles-linear-4159802513088y](https://bioproblems.org/api/problems/investigating-wave-profiles-linear-4159802513088y)

**부분 해결** · [원문](https://doi.org/10.1038/s41598-025-13088-y) · PMC12314015, Eqs. 1–10, travelling coordinate and auxiliary derivative · 인용 2 · RCR 1.88

**등록 수리 명제**  By transforming the governing PDE into an ordinary differential equation using β-derivative and wave transformations, we derive exact solutions in the form of dark, bright, singular, mixed, complex, and combined soliton waves.

**등록 질문**  Despite advances in tracking tumor cell dissemination, the mechanisms underlying cancer invasion remain poorly understood.

**고정한 식**  ZΦ″−cΦ′+kΦ(1−Φ/N)=0, k=r−R | ℵ⁽²ʲ⁺ᵠ⁾=(ln δ)²ʲ ℵ⁽ᵠ⁾, q=0,1

밀도가 0과 수용량 사이에 머무는 전 실수축 진행파의 속도 경계를 구했다. 제시된 파동 중 상수로 소거되는 두 계열과 특이점을 구분했다.

**형식증명 (Lean 4)**  보조함수 도함수의 4차 반례와 전 차수 재귀, 위상평면 영역의 경계 부호와 판별식, 상수 계열의 소거를 증명했다. [명제](../lean/BioProblems/Statements/TumourFrontBarrier.lean) · [증명](../lean/BioProblems/Proofs/TumourFrontBarrier.lean)

**수치·기호 검증 (SymPy)**  식 8과 1–8차 미분을 확인하고 식 12·13의 잔차를 정의역에서, 식 15·16의 소거를 항등식으로 검증했다. [검증 코드](../certificates/investigating-wave-profiles-linear-4159802513088y/verify.py) · [인증서](../certificates/investigating-wave-profiles-linear-4159802513088y/certificate.json)

**별도 수학 논증**

식 1은 가중 일차 미분이다. 밑이 양수인 영역에서 식 4 각각의 거듭제곱 좌표가 가중치를 상쇄한다. 공간 미분을 두 번 합성하고 Z,N>0이라 하자. k>0에서 U(s)=Φ(−s)/N의 감소 전선 1→0은 ZU″+cU′+kU(1−U)=0을 만족한다. 에너지 Z(U′)²/2+k(U²/2−U³/3)의 미분은 −c(U′)²이다. 따라서 c>0이 필요하고 같은 상태로 돌아오는 비상수 펄스는 없다. c=0에서도 [0,1]에서 퍼텐셜이 엄격히 증가하므로 복귀 펄스는 없다. c²<4Zk이면 원점이 초점이고 선형 표준좌표의 각속도가 0이 아닌 값에 수렴하므로 양의 해로 접근할 수 없다.

반대로 c≥2√(Zk)에서 Zl²−cl+k=0의 작은 양근을 잡고 p=−U′라 두면 Zp′=kU(1−U)−cp다. 0<U<1에서 p=0이면 p′>0이고 p=lU이면 Z(p−lU)′=−kU²<0이다. (1,0)의 안쪽 불안정 가지는 이 영역에서 출발하여 지수 하한 U(s)≥U(0)exp(−ls) 때문에 유한시간에 0에 닿지 않는다. 유계 궤도의 극한집합은 U가 일정한 불변집합이므로 p=0, U=0이다. 중근도 포함한다. 방향 반전은 c 부호를 바꾸며 k<0이면 보완변수 1−U로 환원한다. k=0이면 전 실수축 유계해는 상수다. 식 12와 13은 k=−24Z, c=−10Z를 대입하면 잔차가 0이지만 식 13은 ξ=0에서 발산한다.

**오식 감사**  식 9의 고정된 로그 제곱은 4차에서 틀린다. 식 10에서 ln δ=2, B=1, ρ=16, ξ=0이면 64와 16이 다르다. 2회 미분마다 로그 제곱이 누적된다. 식 15·16은 정의역에서 모두 N이다.

**문제 분해 (로드맵)**  나머지 복소·혼합 해의 모든 매개변수 분기와 실제 암 침윤 기전에 대한 등록 질문은 남는다.

원문 파일 SHA-256  `a8efb1ddb97d1576ba0d398795a878847ba5202eaceb402d219823c6ecdac4f3`

## 줄기세포 분화 모형에서 장기 분포가 유일하고 수렴하는 조건 · [dynamical-properties-model-differentia-61687415320134](https://bioproblems.org/api/problems/dynamical-properties-model-differentia-61687415320134)

**부분 해결** · [원문](https://doi.org/10.1186/1687-4153-2013-4) · PMC3599082, threshold ergodic set, Eqs. 3–7 and discussion of aperiodicity · 인용 2 · RCR 0.06

**등록 수리 명제**  One of the major challenges in complex systems biology is that of providing a general theoretical framework to describe the phenomena involved in cell differentiation, i.e., the process whereby stem cells, which can develop into different types, become progressively more specialized.

**등록 질문**  One of the major challenges in complex systems biology is that of providing a general theoretical framework to describe the phenomena involved in cell differentiation, i.e., the process whereby stem cells, which can develop into different types, become progressively more specialized.

**고정한 식**  Pₖ=AᵏP₀ | xₖ₊₁=(1−p)xₖ+q(1−xₖ)

줄기세포 상태가 장기적으로 한 분포를 갖는 조건과 실제로 그 분포로 수렴하는 조건을 분리했다.

**형식증명 (Lean 4)**  두 상태에서 정상분포의 유일성, 교대 반례와 평균, 초기 오차가 (1−p−q)ⁿ배가 되는 공식을 증명했다. [명제](../lean/BioProblems/Statements/StemMarkovPeriod.lean) · [증명](../lean/BioProblems/Proofs/StemMarkovPeriod.lean)

**수치·기호 검증 (SymPy)**  주기 2 교환과 대각 원소 하나가 0인 비주기 행렬의 고유값·정상분포·두 걸음 전이를 확인했다. [검증 코드](../certificates/dynamical-properties-model-differentia-61687415320134/verify.py) · [인증서](../certificates/dynamical-properties-model-differentia-61687415320134/certificate.json)

**별도 수학 논증**

고정 문턱의 유한 열확률행렬을 닫힌 소통류와 일시상태로 분해한다. 각 일시상태에서 유한 길이로 닫힌 류에 도달할 양의 확률이 있으므로 유한성에 의해 공통 블록 길이와 양의 하한이 있다. 따라서 일시상태 질량은 기하급수적으로 사라진다. 각 닫힌 류는 기약이고 Perron–Frobenius 정리로 양의 정상확률이 유일하다. 전체 정상분포는 이들의 볼록결합이므로 유일성은 닫힌 류가 정확히 하나인 것과 동치다.

모든 초기분포에서 분포열이 수렴할 조건은 각 닫힌 류의 귀환 길이 최대공약수가 1인 것이다. 이 경우 각 류의 행렬 거듭제곱은 정상분포 열로 수렴하고 진입시각의 꼬리는 앞의 블록 상한으로 제어한다. 주기 d>1이면 한 순환 부분집합에서 시작한 질량이 순환해 수렴하지 않는다. 단, 시간 평균은 항상 각 류의 진입확률을 가중치로 한 정상분포로 수렴한다. 두 상태 교환은 유일한 (1/2,1/2)를 갖지만 점질량은 교대한다. p=1,q=1/2이면 첫 대각이 0인데도 두 걸음 행렬은 모든 원소가 양수다.

**오식 감사**  식 6 앞에서 비주기성이 유일성에 필요하고 모든 대각이 양수여야 한다는 설명은 두 반례로 배제된다. 한 기약류 안의 양의 자기고리 하나로도 비주기성이 충분하다.

**문제 분해 (로드맵)**  문턱 선택과 실제 유전자망에 따른 소통류의 변화가 세포 전문화의 순서를 어떻게 결정하는지 남는다.

원문 파일 SHA-256  `b7f2f7d851efd99c862da02f41db88cb2cb008af6e819407081d010589c1be3d`

## BCL-2 모형에서 세포 운명이 하나에서 셋으로 갈리는 임계점 · [dynamical-model-bcl-dependent-4154002500615w](https://bioproblems.org/api/problems/dynamical-model-bcl-dependent-4154002500615w)

**부분 해결** · [원문](https://doi.org/10.1038/s41540-025-00615-w) · PMC12717186, Eqs. 2–9, Fig. 2 and Tables 1 and 2 · 인용 1 · RCR 0.21

**등록 수리 명제**  Here, we integrate mathematical modeling, bifurcation analysis, and stochastic simulations to dissect how BCL-2 network architecture encodes multistability and fate plasticity.

**등록 질문**  The BCL-2 protein family governs critical cell-fate decisions between survival, senescence, and apoptosis, yet the dynamical principles underlying these choices remain poorly understood.

**고정한 식**  t=A₁², h=1+y², k=t+h², D=(hk)²+(450th+45k)² | P=(yk−40h²)D−400k(hk)²

표 2의 모수로는 표 1의 네 전환점이 재현되지 않는다. A₁=400에서 안정 평형은 2개가 아니라 3개이며 양의 전 구간의 전환점을 분리했다.

**형식증명 (Lean 4)**  축약식의 서로 겹치지 않는 세 상향 부호변화 구간에서 각각 영점의 존재와 양의 특성근에 대한 안정 판정의 동치를 증명했다. [명제](../lean/BioProblems/Statements/BclFateFolds.lean) · [증명](../lean/BioProblems/Proofs/BclFateFolds.lean)

**수치·기호 검증 (SymPy)**  17차 소거, 판별식의 양근 4개 격리, 다섯 구간과 원점의 실근 개수, 야코비 행렬의 특성다항식을 정확한 유리수로 검증했다. [검증 코드](../certificates/dynamical-model-bcl-dependent-4154002500615w/verify.py) · [인증서](../certificates/dynamical-model-bcl-dependent-4154002500615w/certificate.json)

**별도 수학 논증**

식 2–4와 표 2를 그대로 쓰면 x=A₁/h, z=450t/k+45/h이고 F(y)=400/(1+z²)+40h²/k이다. P=kD(y−F)이며 분모가 양수이므로 모든 실근은 0<y<440이고 각 실근이 평형 하나다. t>0에서 y에 대한 최고차항은 1이다. 판별식에서 t³⁸을 제거한 25차 다항식에 대해 인증서의 유리수 양 끝 a,b마다 t=(a+bu)/(1+u)를 대입해 분모를 없앤다. 데카르트 부호법칙으로 변동이 0 또는 1이면 해당 구간의 근 수가 정확히 정해진다. 끝점과 마지막 반직선도 검사했다.

A₁의 유일한 네 전환점은 각각 (11.034,11.035), (277.090,277.091), (521.289,521.290), (4414.852,4414.853)에 있다. 각 판별식 근이 단순하므로 다중근은 하나의 실수 이중근이고 횡단적이다. 실제로 삼중근이나 두 중근이면 결과식 행렬의 여차원이 2 이상이고 판별식도 중복된다. 단일 이중근 근방의 이차 인수 판별식이 단순하므로 근이 두 개씩 생기거나 사라진다. 표본 5,20,400,1000,5000의 단순근 수는 1,3,5,3,1이고 각 열린 구간에서 불변이다.

야코비 행렬의 행을 (−1,−a,0),(−b,−1,−c),(d,−e,−1)로 쓰면 다섯 기울기는 양수다. 고유값에 1을 더한 r은 r³=Ur+V, U=ab+ce, V=acd를 만족한다. 양근은 하나이고 나머지 두 근은 실수부가 음수다. 따라서 안정성은 1−U−V=1−F′(y)>0과 동치이며 단순근에서 기울기 부호가 번갈아 바뀐다. 안정 평형 수는 1,2,3,2,1이다. 네 경계에서는 충돌하는 두 가지 대신 양측 점근안정이 아닌 안장마디 하나가 있어 점근안정 수는 각각 1,2,2,1이다. A₁=0에서는 x=0이며 유일 단순근의 양의 기울기와 나머지 두 변수의 음의 대각합으로 안정하다.

**오식 감사**  표 1의 수치와 식 2–4·표 2를 함께 적용할 때의 불일치다. A₁=5도 안정 평형이 1개뿐이다. 기준 농도 10의 단위 환산만으로는 설명되지 않으며 논문 그림에 사용된 실제 설정은 단정하지 않는다.

**문제 분해 (로드맵)**  다른 모수에서의 분기 구조와 잡음에 의한 운명 전환, 기전 모형까지의 일반화는 남는다.

원문 파일 SHA-256  `7316cd41911fce7626c8788b4313fac2ffc776a64291478115e9771371a25c9f`

