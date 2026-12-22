# Track B 110 · 논문 수식과 등록 질문의 대조

2026년 12월 22일 · 논문에 제시된 모형과 자료에 대한 재검증입니다. 환자별 진료 판단이나 동료 심사를 의미하지 않습니다. 미해결 분기는 등록 질문에 남겨 두었습니다.

## 폐암 정위 방사선량 계산의 오차 한계 · [performance-dose-calculation-algorithm-jacmpv15i24662](https://bioproblems.org/api/problems/performance-dose-calculation-algorithm-jacmpv15i24662)

[PMC5875463](https://pmc.ncbi.nlm.nih.gov/articles/PMC5875463/) · Eq. (1), Tables 1–2, Figs. 1–5 · Europe PMC 인용 84회 · partial

AXB와 몬테카를로 계산의 네 환자 비교, PBC·AAA와 AXB의 열 환자 비교에서 감마 통과율, 표적 일치도와 선량 차, 표적 크기 및 개별 환자에 대한 추론을 구분한다.

고정된 표적과 처방 체적에서 일치도의 정확한 가용 범위를 구했다. 두 계산법의 평균 오차 순서는 개인별 우열을 보장하지 않는다.

양의 두 체적 a,b와 교집합 v를 쓴다. 음이 아닌 일치도 w의 필요충분조건은 wb≤a 및 wa≤b이다. v=√(wab)로 교집합과 두 차집합의 크기가 모두 음이 아니며, 이들을 겹치지 않게 놓으면 실현된다. w=1이면 영측집합을 제외하고 두 체적이 일치한다. 분모가 0인 계획에는 원식이 정의되지 않는다.

표 1에서 3% 기준과 2% 기준의 최저 통과율은 95.5%, 83.6%다. 표 2의 D50 차이(%)로 AAA에 0.2, 19.1, 2.4625 여덟 개를 두고 PBC에 58.3, 7.8, 23.3625 여덟 개를 둔다. 각각 평균 3.9와 25.3, 보고한 극값을 보존한다. 이 순서에서는 둘째 사례가 역전되며 양쪽을 정렬해 짝지으면 모두 AAA가 작다. 실제 환자 수치가 아닌 요약통계의 식별 한계다.

**오식 감사**  표의 수치로 오식을 단정할 수 없다. 15.1 cc의 통과율이 두 기준 모두 최저이나 D5 차이는 4.2 cc에서 더 크다.

**[형식증명 (Lean 4)](../lean/BioProblems/Proofs/LungBenchmarkBounds.lean)**  일치도의 경계와 등호 조건, 주어진 값의 실현 가능성, 표의 순위 반례.

**[수치·기호 검증 (SymPy)](../certificates/performance-dose-calculation-algorithm-jacmpv15i24662/verify.py)**  표 1의 통과율 극값과 차이, 표 2의 일곱 평균 및 중앙선량 요약을 동시에 맞추는 반례.

**문제 분해 (로드맵)**  원래 영상·선량장에 대한 환자별 오차와 감마 지도 재구성, 표적 크기와 오차의 독립적 관계가 남는다.

원문 XML SHA-256 `6517ee0e6cfe7766c0caf5785755af720082b6d4a6217ced4510b4d31e2ecd6b`

## 종양세포의 영양분 공동 이용과 증식 문턱 · [cooperative-nutrient-scavenging-is-4158602508588w](https://bioproblems.org/api/problems/cooperative-nutrient-scavenging-is-4158602508588w)

[PMC11981941](https://pmc.ncbi.nlm.nih.gov/articles/PMC11981941/) · Fig. 1, Fig. 2 and Supplementary Information, Analytical population growth model and Mechanistic biochemical model, Table 11 · Europe PMC 인용 36회 · partial

체적 고정, 양의 속도와 반포화 상수, 비음수 농도에서 펩타이드 분해·영양분 소비·기저 사멸이 협동적인 초기 밀도 효과를 형성하는 조건을 검증한다. 무영양·무세포, 정점 접촉 및 자원 고갈을 포함한다.

영양분이 부족한 상태에서 세포 수가 처음 증가하기 위한 초기 세포 수의 임계값을 적분으로 결정했다. 공급이 없는 닫힌 모형에서는 결국 세포 수가 0에 수렴한다.

[보충자료의 두 모형과 표 11](https://pmc-oa-opendata.s3.amazonaws.com/PMC11981941.1/41586_2025_8588_MOESM1_ESM.pdf)에서 z는 AQ, x는 Q 농도이다. 양의 상수, 비음수 초기값을 쓴다. 경계에서 벡터장은 내부를 향하거나 접한다. N+YV(z+x)의 도함수는 −dN이므로 해는 유계이고 전역 존재한다. ∫N dt가 유한하며 N의 도함수가 유계다. 만일 N이 양의 수준을 무한히 자주 넘으면 서로 겹치지 않는 일정 길이 구간들에서 적분이 발산하므로 N→0이다. 처음 N=0이면 그대로다.

N₀>0이면 유한 시간에 N>0이다. ξ=∫N dt/V로 바꾸고 농도 방정식만 ξ≥0으로 연장한다. dz/dξ=−h, dx/dξ=w=h−g/Y이다. z₀>0이면 z+p log z=z₀+p log z₀−Hξ라서 z→0이다. w가 0인 곳마다 dw/dξ=−h′h<0이다. 따라서 x는 감소하거나 한 번 오른 뒤 감소한다. 실제로 임의의 ε>0에 대해 충분히 늦게 x≥ε이면 w≤−g(ε)/(2Y)여서 결국 x→0이다. z₀=0이면 z는 계속 0이고 x는 증가하지 않는다.

r≤d면 증가 불능이다. r>d면 x*=bd/(r−d)를 넘어야 증가한다. 처음 초과하거나 같으면서 w₀>0이면 곧바로 증가 구간이 있고, 처음 같으면서 w₀≤0이면 없다. 처음 미만일 때 연장한 x의 최고값이 문턱 이하이면 접촉을 포함해 증가하지 않는다. 초과하면 첫 상승 교점 L까지 D(ξ)=V∫₀^ξ(d−g(x(s)))ds가 증가한다. N=N₀−D이므로 N₀>D(L)일 때만 유한 시간에 그 교점을 지나 증가한다. 작거나 같으면 첫 영점까지 V∫dξ/(N₀−D)가 발산한다. 영점 근처 분모가 거리의 상수배 이하이기 때문이다. 이 전역 시간 논증은 별도 수학 논증이다.

비교용 앨리 모형에서 0≤a<K이면 개체당 성장률은 (a,K)에서 양수이고 정점은 (K+a)/2다. a≥K이면 [0,K]에서 양의 값이 없다.

**오식 감사**  보충자료의 속도식을 그대로 적용했다. 일시적 성장과 무한 시간 양의 평형은 다른 결론이다.

**[형식증명 (Lean 4)](../lean/BioProblems/Proofs/TumourCooperativeClock.lean)**  자원 수지, 시간 변경, 증식 문턱, 정점 부호, 누적 손실의 끝점 판정과 중간값, 앨리 효과의 정점.

**[수치·기호 검증 (SymPy)](../certificates/cooperative-nutrient-scavenging-is-4158602508588w/verify.py)**  반포화 반응함수와 도함수, 전구체 적분식, 자원 보존식과 정점 전개.

**문제 분해 (로드맵)**  실측 혼합 클론의 협력 효과를 다른 분비·경쟁 기전과 분리해 설명하는 부분이 남는다.

원문 XML SHA-256 `e49619505db32cc122a572c85d95d482c95c74178df18e13a69909a3a273ac6d`

## 유방암 클론의 표현형 전환과 지속성 · [cancer-exhibit-clonal-diversity-1098rsob160283](https://bioproblems.org/api/problems/cancer-exhibit-clonal-diversity-1098rsob160283)

[PMC5356442](https://pmc.ncbi.nlm.nih.gov/articles/PMC5356442/) · Fig. 2, Methods §§4.13, 4.15 and 4.23, Supplementary Table 1 · Europe PMC 인용 34회 · partial

실측한 세 시점의 상피·간엽 비율과 500개 클론 모의실험의 분열·표현형 전환·치료를 구분한다. 고정 비율, 전이 확률의 허용 범위, 소멸과 순수 상태, 장기 안정성을 판정한다.

1,372개 클론의 평균 상관 0.89를 재현하고, 평형에서 실제 상태를 바꾸는 비율과 모형 계수를 구분했다.

같은 비율의 분열 후 총세포 수가 양수이면 n회 갱신한 분율은 z+(1−u)ⁿ(f₀−z)이다. 허용 확률은 0≤u≤1/max(z,1−z)이다. u=0은 항등, 0<u<2이면 유일한 z로 수렴한다. u=2는 z=1/2에서만 허용되어 평형 외에는 주기 2다. z=0,1은 한 방향만 가능하며 소멸 뒤 분율은 정의되지 않는다. 평형에서 방향을 합친 전환율은 2uz(1−z)이다. 내부 조성에서 목표 v≥0을 맞추려면 u=v/[2z(1−z)]이며 v≤2min(z,1−z)일 때만 가능하다. 양 끝에서는 v=0만 가능하다.

[보충표 1](https://pmc-oa-opendata.s3.amazonaws.com/PMC5356442.1/rsob160283supp1.xlsx) B3:D1374의 로그 비를 소수 일곱째 자리로 반올림했다. 0·7·14일의 세 상관은 약 0.90248, 0.87681, 0.88190이다. 분율 1/(1+2⁻ˣ)로 환산하면 시작·끝 차가 0.15 미만인 클론은 1,116개(81.34%), 세 시점 범위 기준은 985개다. 도함수 상한 log(2)/4를 적용하면 반올림에 따른 차이 변동이 인증서의 최소 여유보다 작다.

**오식 감사**  §4.23의 계수 0.2를 실제 전환 비율로 읽으면 균등 조성·D=1에서 10%가 된다. 20%를 맞추려면 이 예에서 u=0.4다.

**[형식증명 (Lean 4)](../lean/BioProblems/Proofs/BreastCloneSwitch.lean)**  분율 반복의 닫힌식과 수렴, 유일성, 전환율 상한과 20% 해석 반례, 목표 전환율의 보정과 허용 조건.

**[수치·기호 검증 (SymPy)](../certificates/cancer-exhibit-clonal-diversity-1098rsob160283/verify.py)**  보충표 1의 세 열로 상관 세 쌍과 15%p 기준을 계산하고 질량과 고유인자를 확인했다.

**문제 분해 (로드맵)**  상태별 선택적 사멸이 있는 500클론 치료·휴지기 모의실험과 실제 계보에 대한 전환 속도 식별은 남는다.

원문 XML SHA-256 `b5f7393cf4c0bdd5b033d0aa46c8ce3dc2d41533901500d9c200d45505d0c75f`

## 호흡에 따른 폐암 양성자 치료 최적화 · [potential-improvements-robustness-opti-ancers11010035](https://bioproblems.org/api/problems/potential-improvements-robustness-opti-ancers11010035)

[PMC6356681](https://pmc.ncbi.nlm.nih.gov/articles/PMC6356681/) · Methods Eqs. (1)–(6), phase and scenario tables · Europe PMC 인용 29회 · partial

호흡 10상, 거리·정렬 불확실성, 단일 강도 지도, 순위 절단과 계단함수의 경계를 포함해 최악 비용의 전역 최소화와 임상 비교 범위를 검토한다.

순위와 엄격한 부등식으로 생기는 불연속 손실의 전역 최솟값을 유한 개의 볼록 최적화 문제로 환원했다.

유한한 선량 행렬, 고정된 상대체적에 대응하는 선량 순위, 음이 아닌 가중치와 공통 강도 z≥0를 전제로 한다. 하한 제약은 부등호를 반대로 처리한다. 상한 기준 1, 절단값이 두 체적소 중 큰 선량인 경우 (1,3), (3,3)의 손실은 0이나 중점은 양수다. 호흡상별 최악값을 더하면 한 상황을 모든 상에 공통 적용한 최악값보다 작지 않으며 두 상의 비용이 (0,2),(2,0)이면 4와 2다.

전역해를 구하려면 10상과 9상황 전체에서 각 선량의 순서와 기준 대비 부호, 강도 0의 여부를 동시에 정한다. 동점도 별도 면으로 둔다. 비어 있지 않은 각 상대적 열린 다면체의 폐포에서 면 내부의 활성 항을 그대로 고정한다. 각 비용은 가중 잔차 제곱합이므로 상마다 상계 변수를 두고 모든 상황의 비용 이상으로 제한한 뒤 그 합을 최소화한다. 이 볼록 문제는 무한히 뻗은 면에서도 해가 있다. 모든 가중 잔차를 한 벡터로 보낸 아핀 상은 다면체라 닫혀 있고, 그 제곱 노름은 목적함수의 9배 이하라 유한한 하위수준집합이 유계다. 최소점을 원래 면의 폐포로 들어 올린다.

순위 선량은 연속이며 실제로 경계에서 엄격히 활성인 항은 면 내부에서도 활성이다. 따라서 폐포에서 원비용은 고정한 비용 이하이고 자신의 면에서는 같다. 각 폐포의 최소값 중 가장 작은 것이 전역 최솟값이며 그 값을 주는 면들의 고정 문제 최소점 합집합이 정확히 전체 해다. 임의의 전역해에 그 자신의 면을 적용하면 역포함도 성립한다. 폐포의 잔차 논증은 별도 증명이며 Lean의 추상 결합 정리는 공통 정의역의 경우다.

**오식 감사**  원식의 양 끝 등호는 비용을 0으로 만든다. 상한에서 왼쪽 극한을 함수값으로 쓰면 다른 문제가 된다.

**[형식증명 (Lean 4)](../lean/BioProblems/Proofs/ProtonPhaseEnvelope.lean)**  강도 치환의 전사성, 두 경계의 값, 비볼록 반례, 최악 상황 합의 순서와 유한 최솟값 결합 원리.

**[수치·기호 검증 (SymPy)](../certificates/potential-improvements-robustness-opti-ancers11010035/verify.py)**  두 체적소 반례, 제곱 매개변수 반례, 시나리오 순서 차이와 곡률.

**문제 분해 (로드맵)**  실제 열 환자 선량 행렬의 최적해와 D95·일치도 및 호흡 보정 효과의 임상 비교는 남는다. 분모가 0인 평가지표는 별도 처리해야 한다.

원문 XML SHA-256 `155d17b139e2f9cf2d61d49b15ab0a6a72ba59252b16d14602a5219cd34709d4`

## 저산소 종양에서 효소와 HIF 활성의 순서 · [progressive-deactivation-hydroxylases-contro-33research0651](https://bioproblems.org/api/problems/progressive-deactivation-hydroxylases-contro-33research0651)

[PMC11960303](https://pmc.ncbi.nlm.nih.gov/articles/PMC11960303/) · Figs. 2–4, Supplementary Method S1 (1)–(9), Tables S1–S2 · Europe PMC 인용 21회 · partial

산소 0–21%와 산소 환산 상수 9.86에서 PHD-2와 FIH의 활성·비활성, HIF-1α 두 형태, miR-182 피드백 및 분기 해석을 원식과 대조한다.

총효소량 고정 시 두 효소의 평형이 유일하며 산소에 따라 증가한다. 산소가 0일 때 두 HIF 형태의 평형을 구했다.

[보충 방법 S1](https://pmc-oa-opendata.s3.amazonaws.com/PMC11960303.1/research.0651.f1.pdf)에서 x,y는 각각 완전 활성형과 수산화형 HIF이다. P=Ap/(1+A)이며 F의 잔차는 [0,h]에서 연속이고 엄격히 감소한다. 왼쪽 끝은 음이 아니고 오른쪽 끝은 양이 아니므로 해는 유일하다. h=0 또는 B=0이면 F=0이다. 양의 총량에서는 산소를 올리면 이전 평형에서의 잔차가 양수가 되어 평형이 증가한다. O>0에서 B/7>A이지만 총량을 독립적으로 바꿀 수 있어 이 부등식만으로 활성 효소량의 순서는 정해지지 않는다.

O=0이면 P=F=0이다. 식 (1)–(2)는 0.4−2.01x=0, 0.0001−0.008y=0으로 줄어 x=40/201, y=1/80이다. 표 S1의 일부 시작값을 그대로 넣은 작은 잔차는 반올림 가능성을 남긴다.

**오식 감사**  보충 식 (3)의 첫 항에 y⁴/(x⁴+5⁴)가 인쇄되어 x=1,y=10이면 1을 넘는다. 표 S2의 y 반포화 해석은 y⁴/(y⁴+5⁴)와 맞는다. 저자 코드의 구현은 단정하지 않는다.

**[형식증명 (Lean 4)](../lean/BioProblems/Proofs/HydroxylaseOxygenOrder.lean)**  포화함수 단조성, FIH 잔차의 엄격한 감소, PHD 평형, 무산소 평형과 힐 항 반례·보정.

**[수치·기호 검증 (SymPy)](../certificates/progressive-deactivation-hydroxylases-contro-33research0651/verify.py)**  잔차 양 끝점과 미분, 산소 친화도 순서, 표 S1 반올림 초기값의 오차와 무산소 방정식.

**문제 분해 (로드맵)**  산소 변화에 따라 총량이 달라지는 피드백 전체에서 분기점과 두 안정 상태, HIF 활성의 순서를 판정하는 문제가 남는다.

원문 XML SHA-256 `8282395dfc57d039a4de60f288990fc7a785d7e70b1034a7add16e3fb9510ce6`

## 유방암 세포 경쟁에서 접착력과 탈락 에너지 · [force-transmission-is-master-41563025021509](https://bioproblems.org/api/problems/force-transmission-is-master-41563025021509)

[PMC12133594](https://pmc.ncbi.nlm.nih.gov/articles/PMC12133594/) · Fig. 2g, Methods Eqs. (1)–(7) and Supplementary Fig. 7 · Europe PMC 인용 20회 · partial

같은 체적의 원기둥·원뿔·구 변형에서 기질 접착, 동종·이종 접촉 및 강성이 탈락 에너지 순서를 정하는 조건을 확인한다. 동점과 힘 전달의 공간적 기전을 분리한다.

같은 체적과 접촉 경로에서 탈락에 필요한 순일의 순서가 바뀌는 정확한 조건을 구했다.

[보충 그림 7](https://pmc-oa-opendata.s3.amazonaws.com/PMC12133594.1/41563_2025_2150_MOESM1_ESM.pdf)에서 반지름 R=10 μm를 쓰면 원기둥과 원뿔 높이는 각각 4R/3과 4R이다. 옆넓이는 8A/3과 √17 A이다. 시작과 끝의 면적은 14A/3과 4A이므로 중간 면적은 순변화에서 소거된다. 옆면 절반을 동종 접촉으로 세고 두 세포의 이종 접촉 항이 같을 때, a,b는 기질 접착 계수, c,d는 동종 접착 계수, k,l은 면적 변화 계수다.

W₁>W₂일 필요충분조건은 k−l<3(a−b)+2(c−d)이며 등호면 동점이다. c=2,d=1,k=l=1일 때 a=b=1이면 양의 차가 나지만 a=1,b=2이면 음이다. a=b=1, k=3,l=1이면 동점이다. 다른 경로나 접촉 비율에는 이 상쇄를 가정할 수 없다.

**오식 감사**  식 (7)의 단순화에 필요한 공통 경로를 명시했다. 순일의 차이를 중간 에너지 장벽의 최댓값으로 해석할 수 없다.

**[형식증명 (Lean 4)](../lean/BioProblems/Proofs/BreastExtrusionWork.lean)**  순일 차이와 동점의 필요충분조건, 접착만으로 순서가 정해지지 않는 반례, 공통 항 소거와 면적 합.

**[수치·기호 검증 (SymPy)](../certificates/force-transmission-is-master-41563025021509/verify.py)**  원기둥·원뿔·구의 체적과 겉넓이, 동점·순방향·역방향 예시.

**문제 분해 (로드맵)**  경로상의 최대 장벽, 세포 간 힘의 공간 전파와 관측되는 경쟁 결과의 인과관계가 남는다.

원문 XML SHA-256 `8e28bdadc8c053f754c99c82ff8062c529d9fc945f61e1de9ba03a86a4843734`
