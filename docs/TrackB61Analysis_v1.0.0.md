# BioProblems Track B 61 · 2026-12-21 · v1.0.0

등록된 질문과 가정을 유지했다. 기계 검증한 범위와 별도 논증을 구별한다. 인용은 달리 표시한 경우 외에는 NIH iCite 조회값이며 RCR은 분야 보정 상대 인용 비율이다. 임상 처방이나 인과 효과를 추정하는 자료가 아니다.

## 각질세포의 TGF-β 신호가 급격하게 달라지는 조건 · [quantitative-transient-sustained-trans-01038msb201122](https://bioproblems.org/api/problems/quantitative-transient-sustained-trans-01038msb201122)

**부분 해결** · [원문](https://doi.org/10.1038/msb.2011.22) · PMC3130555, Hill coefficient calculation Eqs. 1–3 and Fig. 4 · 인용 91 · RCR 2.03

**등록 수리 명제**  How variable TGF-β ligand doses quantitatively control intracellular signaling dynamics and how continuous ligand doses are translated into discontinuous cellular fate decisions remain poorly understood.

**등록 질문**  How variable TGF-β ligand doses quantitatively control intracellular signaling dynamics and how continuous ligand doses are translated into discontinuous cellular fate decisions remain poorly understood.

**고정한 식**  u=(x/b)ⁿ, y=u/(1+u), n=log(81)/log(S₉₀/S₁₀)

각질세포의 반응이 가파른 정도를 용량 폭으로 바꾸고, 적합곡선만으로 실제 불연속 전환을 결론내릴 수 없는 이유를 보였다.

**형식증명 (Lean 4)**  정규화 반응이 10%와 90%인 입력, 로그 용량에 대한 기울기 상한과 두 지점의 로그 간격을 증명했다. [명제](../lean/BioProblems/Statements/KeratinHillSwitch.lean) · [증명](../lean/BioProblems/Proofs/KeratinHillSwitch.lean)

**수치·기호 검증 (SymPy)**  역변환, 10–90% 폭, 로그 미분과 반응 중간점을 확인했다. [검증 코드](../certificates/quantitative-transient-sustained-trans-01038msb201122/verify.py) · [인증서](../certificates/quantitative-transient-sustained-trans-01038msb201122/certificate.json)

**별도 수학 논증**

Eqs. 2와 3의 양 끝 반응을 사용해 0과 1로 정규화한다. 감소형도 끝점을 교환해 증가형으로 바꾼다. 진폭이 0이면 두 수준을 정할 수 없다. b,n>0에서 S₁₀=b/9^(1/n), S₉₀=b·9^(1/n)이라서 기저 수준과 진폭의 차이는 폭에서 소거된다. 로그 용량 미분은 ny(1−y)로 b에서만 n/4이다. Fig. 5A–D에서 보고한 근사 지수 0.8과 4.5를 대입하면 S₉₀/S₁₀은 각각 243과 약 2.65이다. 45분과 24시간의 가파름이 달라지는 크기를 이 식으로 비교할 수 있다.

유한 지수에서는 양의 용량에 대해 해석적이며 불연속이 없다. n→∞이면 b 아래 0, 위 1, 같은 지점 1/2이다. 연속 신호를 개별 세포의 이진 판정으로 바꾸는 별도 문턱은 같은 집단 곡선과도 양립한다. 예컨대 양의 무작위 문턱의 누적분포를 이 Hill 함수로 정하면 집단의 활성화 비율이 정확히 y가 된다.

**오식 감사**  서로 다른 관측량의 절대 10%와 동적 범위의 10%를 구분했다. 인쇄식은 두 끝점을 제대로 정규화하면 일치한다.

**문제 분해 (로드맵)**  리간드 소모와 세포 내 동역학에서 두 시점의 차이가 어떻게 발생하는지, 실제 개별 세포 운명이 불연속인지는 남는다.

원문 파일 SHA-256  `06a13fbb7dc10a054f11b6068bf539c51fa55f528cd6ce44634fbee8f4a57f4c`

## 배아줄기세포가 분화 경로를 선택하는 시점과 비율 · [interplay-extracellular-signalling-dyn-242bio20148409](https://bioproblems.org/api/problems/interplay-extracellular-signalling-dyn-242bio20148409)

**부분 해결** · [원문](https://doi.org/10.1242/bio.20148409) · PMC4154298, Mathematical modelling of cell-fate adoption dynamics and Supplementary Fig. S5A–E · 인용 46 · RCR 1.03

**등록 수리 명제**  Despite the large amount of knowledge that we have accumulated to date about the regulation and control of self-renewal, efficient directed differentiation into specific tissues remains elusive.

**등록 질문**  Despite the large amount of knowledge that we have accumulated to date about the regulation and control of self-renewal, efficient directed differentiation into specific tissues remains elusive.

**고정한 식**  P′=−aP, D′=aP−bD, N′=nD, M′=mD, b=n+m | s′=αₛ, m=λM₀ Heav(s−s₀)

보충 그림의 구간별 해에서 초기값과 질량 보존을 깨는 항을 찾아 고쳤다. 전환이 늦어질수록 원시선 계통으로 갈 수 있는 비율이 작아지는 조건을 구했다.

**형식증명 (Lean 4)**  두 속도가 같을 때 해의 도함수, 다를 때 계수 관계, 최종 두 분기의 합, 인쇄식의 수치 반례와 지연에 따른 기울기 부호를 증명했다. [명제](../lean/BioProblems/Statements/StemFateRace.lean) · [증명](../lean/BioProblems/Proofs/StemFateRace.lean)

**수치·기호 검증 (SymPy)**  두 속도 경우 모두 초기값과 미분방정식 잔차, 전환 유량 및 잘못된 계수를 대조했다. [검증 코드](../certificates/interplay-extracellular-signalling-dyn-242bio20148409/verify.py) · [인증서](../certificates/interplay-extracellular-signalling-dyn-242bio20148409/certificate.json)

**별도 수학 논증**

Fig. S5A에서 a=λD, n=λN, m=λM(s), b=n+m으로 둔다. 구간 시작을 0으로 재설정하면 P=P₀ exp(−at)이다. b≠a에서는 D=D₀exp(−bt)+aP₀[exp(−at)−exp(−bt)]/(b−a)이고 b=a에서는 D=(D₀+aP₀t)exp(−at)이다. 이는 적분인자 해이므로 유일하다. b>0이면 L=P₀+D₀−P−D만큼 전환되고 N,M에 각각 nL/b,mL/b를 더한다. b=0이면 전환은 없고 D=D₀+P₀−P이다. 모든 구간에서 총합과 비음수성을 보존하며 여러 펄스의 경우 끝값을 다음 초기값으로 전달한다.

P₀=1, a,n>0이고 시각 T에 m이 0에서 양의 상수로 바뀌어 유지되면 M(∞)=m[P(T)+D(T)]/(n+m)이다. 미분하면 −mnD(T)/(n+m)이고 T>0에서는 엄격히 음수다. 따라서 얻을 수 있는 양의 비율은 (0,m/(n+m)] 전체이고 각 값에 대응하는 유한 전환 시각은 유일하다. 신호가 영원히 문턱에 도달하지 않으면 M=0이다. n=0이면 전환이 끝내 일어날 때 모두 M이 되고 a=0이면 시작 집단이 그대로다.

**오식 감사**  Fig. S5B에서 공명해에 붙은 1/2는 초기 도함수를 절반으로 만든다. 비공명해의 두 번째 지수도 −bt여야 한다. a=1,b=2,P₀=1,D₀=0이면 인쇄식은 0이고 실제로는 exp(−t)−exp(−2t)>0이다. N,M의 이동량 계수도 −n/(b−a),−m/(b−a) 대신 n/b,m/b이다.

**문제 분해 (로드맵)**  논문이 두 계통 외의 특정 조직을 효율적으로 만드는 일반 조건까지 확정한 것은 아니다. 실제 신호와 전환율의 정량 연결이 남는다.

원문 파일 SHA-256  `2fb26b49f02ad217c9eb4d8bc41423ba25d7d42050bfc2665bdf8d3020770f18`

## 표피 줄기세포의 칼슘 신호에서 공간 방향을 읽는 한계 · [cycle-controls-long-range-83jcb202302095](https://bioproblems.org/api/problems/cycle-controls-long-range-83jcb202302095)

**부분 해결** · [원문](https://doi.org/10.1083/jcb.202302095) · PMC10140546, Fig. 1K, Step 1 degree matrix and Steps 2–4, Eqs. 1–7 · 인용 24 · RCR 1.89

**등록 수리 명제**  Yet, how adult stem cells signal across regenerative tissue remains unknown due to challenges in studying signaling dynamics in live mice.

**등록 질문**  Yet, how adult stem cells signal across regenerative tissue remains unknown due to challenges in studying signaling dynamics in live mice.

**고정한 식**  R=(I+AD⁻¹)/2, Ψ₀=I−R, Ψⱼ=R^(2^(j−1))−R^(2^j)

세포 연결망에 따라 칼슘 신호를 원래 위치까지 복원할 수 있는 경우와 반대 방향의 신호가 겹치는 경우를 구별했다.

**형식증명 (Lean 4)**  두 정점의 차수 보정, 서로 바뀐 두 입력의 평균과 절댓값 일치 및 선형 연산자의 영공간 대칭을 증명했다. [명제](../lean/BioProblems/Statements/EpidermalWaveletBlind.lean) · [증명](../lean/BioProblems/Proofs/EpidermalWaveletBlind.lean)

**수치·기호 검증 (SymPy)**  두 정점에서 평균 행렬의 멱등성, 같은 출력과 고차 차분의 소멸을 확인했다. [검증 코드](../certificates/cycle-controls-long-range-83jcb202302095/verify.py) · [인증서](../certificates/cycle-controls-long-range-83jcb202302095/certificate.json)

**별도 수학 논증**

무향이고 고립점이 없는 원문 세포 그래프에 대해 R은 (I+D^(-1/2)AD^(-1/2))/2와 닮음이다. D+A의 이차형식은 간선마다 (uᵢ+uⱼ)²을 더한 값이다. 따라서 이분 연결성분이 없을 때 그리고 그때만 R이 가역이다. 이 경우 정점별 영차 계수를 모두 보관하면 R의 해당 거듭제곱을 역으로 적용해 입력을 유일하게 복원할 수 있다.

이분 성분이 있으면 그 양쪽에서 부호가 반대인 벡터 σ를 취한다. 다른 성분의 값은 0으로 둔다. d=D1, h=Dσ에 대해 Rd=d, Rh=0이다. 그러므로 d±εh (0<ε<1)는 양의 서로 다른 신호이지만 영차 평균이 같고 Ψ₀의 출력은 부호만 다르다. 더 높은 모든 차분은 0이다. 절댓값 이후의 모든 층에서도 같으므로 정점별 계수로도 두 신호를 구별할 수 없다. 시간마다 부호를 바꿔도 이 반례는 유지된다. 역이 존재하는 경우에도 정점 평균과 추가 차원축소 뒤의 역은 보장하지 않는다.

**오식 감사**  Step 1에서 차수 합의 상한이 i로 인쇄됐다. 한 간선의 첫 정점에서 0을 주어 D⁻¹이 없다. 모든 정점으로 합을 고치면 양 끝 차수 모두 1이 된다. 구현의 오류로 추정하지 않았다.

**문제 분해 (로드맵)**  개별 조직의 실제 신호 발생 기전, 세포주기와 장거리 전달의 인과적 연결은 남는다.

원문 파일 SHA-256  `e9dbfda1174b83ffef0cf300044da24f3382fde2221c6b8812a09601650b3e54`

## 초기 임상시험에서 최상위 용량이 통계적으로 배제되는 이유 · [improvements-escalation-overdose-contr-i101002pst1955](https://bioproblems.org/api/problems/improvements-escalation-overdose-contr-i101002pst1955)

**부분 해결** · [원문](https://doi.org/10.1002/pst.1955) · PMC8932137, Design methods 1, 2, 5 and 6, discussion of uniform support · 인용 0 · 임상시험 설계의 경계 명제

**등록 수리 명제**  The properties of EWOC have been studied to some extent, but some aspects of the design are not well studied, and its performance is not fully understood.

**등록 질문**  The properties of EWOC have been studied to some extent, but some aspects of the design are not well studied, and its performance is not fully understood.

**고정한 식**  Π(x)=Pr(γ≤x∣data), γ∼Uniform(l,u), ρ₀∼Uniform(0,θ) | x admitted when Π(x)<α

최상위 용량이 제외되는 정확한 이유와, 최저 단계의 관측을 아무리 늘려도 추정치가 바뀌지 않는 경우를 규명했다.

**형식증명 (Lean 4)**  상한에서의 배제, 두 영역의 사후확률 이동 방향, 공통 가능도 소거, 균일분포의 첫 격자 간격 조건을 증명했다. [명제](../lean/BioProblems/Statements/DoseGridEndpoint.lean) · [증명](../lean/BioProblems/Proofs/DoseGridEndpoint.lean)

**수치·기호 검증 (SymPy)**  정규화 가능한 예시 밀도에서 분위수와 평균, 격자 반올림 차이, 갱신식의 부호를 확인했다. [검증 코드](../certificates/improvements-escalation-overdose-contr-i101002pst1955/verify.py) · [인증서](../certificates/improvements-escalation-overdose-contr-i101002pst1955/certificate.json)

**별도 수학 논증**

원문에서 γ는 목표 반응 확률에 대응하는 양이다. 사전분포가 (l,u)에만 있고 유한 자료의 가능도가 양수이면 사후분포도 그 구간에만 있다. 따라서 α<1의 모든 분위수와 평균은 u보다 작고 이를 넘지 않는 격자점을 택하면 u를 선택할 수 없다. 일반 연속분포에서 최상점의 엄격한 허용 조건은 Π(u)<α이다. 정확히 같은 경우에는 원문에 적힌 엄격한 규칙과 이하 규칙을 구분해야 한다.

최저점 l의 관측만 있으면 가능도는 ρ₀^k(1−ρ₀)^(n−k)로 γ와 무관하다. 두 사전분포가 독립이면 γ의 사후분포는 처음과 같다. 두 번째 점 x₂에 대해 (x₂−l)/(u−l)≥α이면 엄격한 규칙은 첫 점에서 영구히 벗어나지 못한다. 다른 위치에서 자료를 얻은 뒤에는 독립성이 보장되지 않는다. 구간 양쪽의 현재 질량 p,q와 새 관측의 조건부 평균 가능도 r,s에 대해 새 왼쪽 질량은 pr/(pr+qs)다. p,q>0일 때 증가는 r>s와 동치이고 같은 경우는 불변이다. 이 계산은 임상시험 설계의 수리적 특성이다.

**오식 감사**  균일 사전분포에서 최상점의 배제는 아래로 내림한 최종 추정에 해당한다. 가장 가까운 점으로 반올림하거나 별도 앞보기 규칙을 적용한 중간 배정에는 그대로 적용되지 않는다.

**문제 분해 (로드맵)**  원문에서 비교한 여섯 설계와 모든 반응 곡선에서의 유한 표본 오차, 배정 효율의 전체 순위는 남는다.

원문 파일 SHA-256  `75ecbda5394b81aa72920b35d7f961ce8ee8d7d0d9b612a9062e83016187a07b`

## 망막모세포종에서 한쪽 눈과 양쪽 눈의 발생률 차이 · [theoretical-retinoblastoma-hereditary-non-he-11538025014835](https://bioproblems.org/api/problems/theoretical-retinoblastoma-hereditary-non-he-11538025014835)

**완전 증명** · [원문](https://doi.org/10.1007/s11538-025-01483-5) · PMC12202645, Eqs. 1–7, Figs. 3–8 and Table 1 · 인용 1 · RCR 0.50

**등록 수리 명제**  The two-hit model proposed by Knudson for retinoblastoma has been widely recognized as a standard model for cancer incidence. It successfully predicted the existence of the tumor suppressor gene known as "Rb1" by effectively demonstrating the overall patterns observed in clinical data covering both bilateral and unilateral retinoblastoma cases.

**등록 질문**  Regrettably, this disparity has remained unresolved.

**고정한 식**  u(t)=∫₀ᵗ(1−N/K)ds=log(N/Ninit)/λ | N₂/N=1−(1+au)exp(−au) [nonhereditary] | M₁′=−a₀M₁, M₂′=a₀M₁−b₀M₂

논문이 제시한 성장기 두 번의 변이만으로 양안과 단안 발생률을 동시에 맞출 수 없다는 결론을 해석적 상계로 재검증했다.

**형식증명 (Lean 4)**  두 번째 변이 비율의 상계, log(10⁶)<18, 양안 목표를 만족할 때 단안 발생률의 모형 상계와 평균이 같은 두 확률의 차이를 증명했다. [명제](../lean/BioProblems/Statements/RetinalTwoHitClock.lean) · [증명](../lean/BioProblems/Proofs/RetinalTwoHitClock.lean)

**수치·기호 검증 (SymPy)**  자체 성장 시간으로 바꾼 세 방정식, 성숙기 두 속도가 같은 경우와 다른 경우, 양안·단안 계산을 대조했다. [검증 코드](../certificates/theoretical-retinoblastoma-hereditary-non-he-11538025014835/verify.py) · [인증서](../certificates/theoretical-retinoblastoma-hereditary-non-he-11538025014835/certificate.json)

**별도 수학 논증**

원문 도입부의 질문은 표준 두 번 변이 모형이 관측된 발생량과 연령 분포를 함께 재현하는지이다. Eqs. 1–3의 합 N은 로지스틱 방정식을 만족한다. 성장 시간 u에서는 공통 증식항을 나눈 비율이 차례로 변하는 선형 사슬이다. 처음 한 정상세포에서 시작한 비유전군에서 정상 및 1회 변이 비중은 exp(−x), x exp(−x), x=au이다. 유전군의 초기 1회 변이세포는 exp(−x) 비율로 남는다. N≤K이므로 0≤x≤(a/λ)log K이고 1−(1+x)exp(−x)≤x²이다.

Fig. 3의 a=6.8×10⁻⁹, λ=0.1, K=10⁶을 쓰면 x<1.3×10⁻⁶이다. N₂의 증가에는 새 변이와 이미 변이가 일어난 세포의 증식이 모두 들어 있으므로 실제 새 사건의 누적량은 N₂ 이하이다. 이를 원문의 발생 강도로 해석하면 한 눈의 누적 위험은 Kx² 이하이다. 두 눈은 독립성을 요구하지 않고 합으로 상계한다. 같은 결론은 세포 수가 기대 개수라면 마르코프 부등식으로도 따른다. 잠복기 확률밀도의 합성곱과 출생 전 질량의 정규화된 재배분은 총량을 늘리지 않는다.

원문처럼 유전군 비중 3×10⁻⁵를 사용해 그 전원이 발병한다고 두어도 단안 U와 양안 B의 합은 3×10⁻⁵+2Kx² 이하이다. 양안 목표 B≥2.4×10⁻⁵를 맞추면 U<10⁻⁵이다. 원문 단안 관측 규모 약 3×10⁻⁵와 양립하지 않으므로 연령 분포까지 동시에 맞추는 해도 없다. 이는 해당 수치와 변이율 가정의 검정이며 다른 매개변수를 모두 배제하지 않는다.

별도 대안인 Eq. 7에서 첫 성분은 y exp(−a₀t)이고 두 번째는 z exp(−b₀t)+a₀y[exp(−a₀t)−exp(−b₀t)]/(b₀−a₀)이다. 같은 속도에서는 (z+a₀yt)exp(−a₀t)로 연장된다. 이 대안이 유일하다거나 임상 적합을 독립적으로 재현했다는 결론은 내리지 않았다.

**오식 감사**  Fig. 3의 평균 0.89를 사건 확률과 동일시하려면 가정이 더 필요하다. 1개를 확률 0.89로 갖는 분포와 2개를 확률 0.445로 갖는 분포는 나머지가 0이면 평균은 같고 사건 확률은 다르다. 위 상계에는 이 등치를 사용하지 않았다.

**문제 분해 (로드맵)**  등록 질문에 필요한 분기를 모두 다루었다.

원문 파일 SHA-256  `7b7c693aed5f886da8c752ae6c59a5123af1f26a6654ff12a3d9aa3c83427d6b`

## 종양 한 장의 영상으로 내성세포의 경쟁 관계를 구별하는 한계 · [spatial-statistics-infer-game-20250709664005](https://bioproblems.org/api/problems/spatial-statistics-infer-game-20250709664005)

**부분 해결** · [원문](https://doi.org/10.1101/2025.07.09.664005) · PMC12338505, Eq. 1, Fig. 1b, Agent-based model and data acquisition · 인용 0 · bioRxiv 사전 공개본

**등록 수리 명제**  A key challenge in implementing such strategies is efficiently identifying interaction between drug-sensitive and drug-resistant subpopulations.

**등록 질문**  A key challenge in implementing such strategies is efficiently identifying interaction between drug-sensitive and drug-resistant subpopulations.

**고정한 식**  P=((A,B),(C,D)), Δ(x)=(1−x)(B−D)−x(C−A) | per update death=0.009, birth≤0.1

서로 반대되는 두 경쟁 관계에서도 200단계 뒤 똑같은 종양 영상이 관측될 확률은 양수다. 완벽한 단일 영상 분류에는 수학적 한계가 있다.

**형식증명 (Lean 4)**  증식률의 차이, 무변화 확률 하한, 공통 영상에 의한 평균 오분류 하한과 단일 내성세포 소실 가능성을 증명했다. [명제](../lean/BioProblems/Statements/ResistanceGameOverlap.lean) · [증명](../lean/BioProblems/Proofs/ResistanceGameOverlap.lean)

**수치·기호 검증 (SymPy)**  혼합 균형점과 상반된 두 보상 행렬, 세포가 변하지 않을 확률과 소실 예를 확인했다. [검증 코드](../certificates/spatial-statistics-infer-game-20250709664005/verify.py) · [인증서](../certificates/spatial-statistics-infer-game-20250709664005/certificate.json)

**별도 수학 논증**

두 표현형이 같은 이웃 조성 x에서 각자 받는 평균 보상의 차이는 Δ이다. 내부 교차점은 분모가 0이 아닐 때 (B−D)/(B−D+C−A)이다. 기울기가 0이면 차이가 항상 같고, 두 끝점 차이가 모두 0이면 전부 중립이다. 공간 격자에서는 서로 다른 이웃을 경험하므로 이 계산만으로 승자를 정할 수 없다.

허용 범위에서 A=B=0.1, C=D=0.05인 경우와 두 행을 바꾼 경우를 비교한다. 같은 허용 초기 영상에서 각 세포의 갱신 직전에 출생 시도와 사망의 조건부 확률 상계를 적용하면 합집합 부등식으로 무변화 확률이 적어도 0.891이다. 통상적인 한 단계 한 세포 한 번 갱신 규칙에서 세포 수 m을 고정하는 무변화 경로는 양쪽 모두 확률이 적어도 p=0.891^(200m)이다. 공통 초기 영상을 확률적으로 선택하면 그 영상의 질량을 추가로 곱한다. 두 경우를 같은 비중으로 주었을 때 이 영상을 보는 임의의 무작위 분류기도 평균 오차 p/2 이상이다. 12개 공간 통계량으로 압축해도 마찬가지이다. 하한은 매우 작아 실용적인 정확도를 예측하지 않는다.

**오식 감사**  본문 침입 이득의 부호를 유한 격자에서 반드시 정착한다는 뜻으로 해석하면 사망 사건이 반례다. 독립적인 순차 시행 예에서 번식하지 않고 사망할 확률은 (1−p_birth)·0.009>0이다. 기대 성장 차이와 정착 확률을 구별했다.

**문제 분해 (로드맵)**  실제 표본 분포에서 효율적으로 도달할 수 있는 오차와 서로 다른 갱신 규칙에서의 정보 손실은 남는다.

원문 파일 SHA-256  `2c114c09d6460cea6920b68d7ca95507c3d48cb1170c40420d2f9ed3e72a9d56`

