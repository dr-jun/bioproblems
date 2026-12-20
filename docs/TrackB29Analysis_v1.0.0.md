# Track B · 29 · 원논문 수식과 해결 범위

원래 공개 질문과 명제는 JSON에 보존했다. 각 항목에서 형식증명과 계산이 다루는 범위를 구분했다. 아래 본문은 별도의 수학 논증이다. 판정은 두 기계 검증과 본문을 함께 사용한다. 논문의 생물학적 해석과 임상 효과를 새로 검증한 것은 아니다. 인용 수는 2026년 12월 20일 NIH iCite 조회값이다.

<a id="StressInteractionIndices"></a>

## 스트레스와 항암제 병용효과 판정 · `systems-modeling-anti-apoptotic-nalpcbi1003358`

[문제 분해 (로드맵)](../problems/systems-modeling-anti-apoptotic-nalpcbi1003358.json) · [Systems modeling of anti-apoptotic pathways in prostate cancer: psychological stress triggers a synergism pattern switch in drug combination therapy](https://doi.org/10.1371/journal.pcbi.1003358) · [원문](https://pmc-oa-opendata.s3.amazonaws.com/PMC3854132.1/PMC3854132.1.xml) · [NIH iCite 인용 41회](https://icite.od.nih.gov/api/pubs?pmids=24339759)

Synergism switch, Eqs. (18)–(19), Figs. 8–9.

Two index definitions, unequal doses and boundaries, stress-dependent switch, model fit and biological mechanism.

스트레스에 따른 항암제 반응 변화와 두 병용 지수는 어떻게 연결되는가?

원문 (19)와 총량 일치 비교의 판정이 뒤집히는 예를 찾았다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/StressInteractionIndices.lean) 범위는 세 경계, 동일 총량의 필요충분조건, 판정 역전과 독립확률 범위이다.
- [수치·기호 검증 (SymPy)](../certificates/systems-modeling-anti-apoptotic-nalpcbi1003358/verify.py) 범위는 용량 반응 예와 Loewe 값, 백분율 환산이다.

**효과 기준.** 양의 병용 반응 z에 대해 (19)의 분자인 단독 반응 두 값 중 큰 것을 z와 비교하면 세 판정이 모두 결정된다. z=0이면 지수의 몫 자체를 쓰지 않는다. 분자가 양수면 병용이 열세이고 함께 0이면 관측 효과가 동률이다. (18)도 단독 곡선에서 같은 효과를 내는 양의 역상이 정의된 범위에서만 사용한다. 역상이 여러 개면 선택 규칙이 더 필요하다.

같은 단위로 환산한 두 입력 a,b의 합을 고정한다면 단독 기준은 각각 a+b여야 한다. (19)의 2a,2b가 이를 동시에 만족하는 것은 a=b일 때뿐이다. 예컨대 f(t)=t/(1+t), (a,b)=(1,2), 병용 효과 7/9인 수학적 예에서 (19)는 4/5를 분자로 쓰고 총량 일치식은 3/4를 쓴다. 이 값들은 7/9의 서로 다른 쪽에 있다. 같은 예의 Loewe 값은 6/7, 독립사건 기준은 5/6이다. 두 물질의 서로 다른 단위를 그대로 더해 해석할 수는 없다. 이 반례는 (19)의 비교 문구에 관한 것이며 관측된 전환의 반례가 아니다.

독립 효과율은 1−(1−x)(1−y)이므로 [0,1]을 벗어나지 않는다. 백분율로는 X+Y−XY/100이다. 60과 60을 분율처럼 넣으면 음수이고 올바른 결과는 84다. 음수 보고의 실제 구현 원인은 원문만으로 확정하지 않았다. 스트레스 전후 같은 입력 쌍에서 전환을 증명하려면 각 조건의 병용 반응과 단독 최댓값의 차이가 경계를 건넌다는 추가 정보가 필요하다.

원래 동역학과 측정 불확실성에서 스트레스가 내성과 병용 반응을 바꾸는 기전은 남아 있다.

<a id="DoseIntervalAdjoint"></a>

## 반복 투여 모형의 최적해와 기울기 · `optidose-computing-individualized-optimal-dr-1095702101819w`

[문제 분해 (로드맵)](../problems/optidose-computing-individualized-optimal-dr-1095702101819w.json) · [OptiDose: Computing the Individualized Optimal Drug Dosing Regimen Using Optimal Control](https://doi.org/10.1007/s10957-021-01819-w) · [원문](https://pmc-oa-opendata.s3.amazonaws.com/PMC8550736.1/PMC8550736.1.xml) · [NIH iCite 인용 15회](https://icite.od.nih.gov/api/pubs?pmids=34720180)

Assumption Optimal Control Problem, Remark 3.1, Eqs. (1)–(12) including graphics 8 and 11.

All regularized finite input groups, routes, jumps, possible clipping, reduced gradient and global existence. Distinguish model applications and empirical convergence from the existence theorem.

경로와 투여 시각이 정해진 개인별 최적 입력을 어떻게 계산하는가?

전역 해의 존재와 모든 경로의 수반식을 재검증했다. 일차 정지 판정만으로는 전역성을 보장하지 못한다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/DoseIntervalAdjoint.lean) 범위는 유한 상자의 최소 달성, 수반 소거, 경계 부호와 구간 절단, 정지점 반례이다.
- [수치·기호 검증 (SymPy)](../certificates/optidose-computing-individualized-optimal-dr-1095702101819w/verify.py) 범위는 선형 상태 예의 미분과 구간 질량이다.

**존재와 전역 근사.** (6)–(7)의 각 입력을 r=Σuᵢbᵢ로 쓴다. bᵢ는 고정 시각들의 구간 지시함수 합에 투여 경로별 상수를 곱한 벡터다. 겹치는 부분은 더하고 T에서 자른다. 양의 길이 w와 시작 s<T일 때 실제 질량 비율은 (min(T,s+w)−s)/w이다. 구간 끝점의 중복은 적분에 영향이 없다. V와 폭은 양수다. 원문의 전역 Lipschitz 조건과 시간 연속성으로 구간별 초기값 문제를 순차적으로 풀면 유일한 H¹ 해를 얻는다. 차의 적분식과 Grönwall 부등식으로 균일 거리의 상계는 exp(LT) Σ‖bᵢ‖₁ |Δuᵢ|이다. 따라서 유한 닫힌 상자에서 상태가 공통 유계이고 연속 출력과 제곱적분 가능 표적의 추적 비용도 연속이다.

A=g_y라 하자. z′−Az=f, z(0)=z₀의 해는 같은 추정으로 균일하게 제어되며 z′=Az+f로 H¹ 추정도 얻는다. 상태 선형화의 역이 유계이므로 원문의 미분 가정에서 음함수 정리로 상태 미분이 존재한다. 변화량 h에 대해 z′=Az+Σhᵢbᵢ, z(0)=0이다. 출력함수를 H, 표적을 Href로 쓰면 (11)의 p′=−Aᵀp+∇H(H−Href), p(T)=0도 역시간으로 유일하다. (pᵀz)′ 적분으로 (12)의 성분 nᵢαᵢ−∫pᵀbᵢ를 얻는다. 상자 안 선분에 대한 오른쪽 미분은 음수가 아니므로 (9)가 성립한다. 양의 성분이면 하단, 음이면 상단, 0이면 어느 위치도 가능하고 고정 좌표에서는 부호 제한이 없다.

(4)–(5)의 순간 입력은 H¹ 가정을 그대로 쓰지 않는다. 투여 전 초기값에서 시작하여 시각 0을 포함한 각 고정 시각에서 상태를 uᵢe 또는 uᵢe/V만큼 이동한다. 유한한 매끄러운 흐름의 합성이라 연속성과 미분이 성립한다. 점프의 상태 미분은 항등이므로 p는 연속이고 z의 점프만큼 경계항이 남는다. 위 적분 대신 각 투여 시각의 p와 점프 계수의 내적 합을 뺀다. 짧은 직사각형 입력의 극한에서도 각 구간 평균은 연속인 수반의 해당 값에 수렴한다. 실제로 원시 입력 누적량의 차는 폭에 비례하는 L¹ 오차이고 적분식으로 상태의 L¹ 오차도 같은 차수다. 공통 유계 영역에서 g_y와 출력 도함수의 균등연속성, 제곱적분 가능 표적, 역시간 차이 추정으로 수반은 균일 수렴한다.

양쪽 정식화 모두 콤팩트성으로 전역 해가 있다. 상자 각 변의 2ⁿ 등분 격자에서 최소를 취하면 조밀성과 균등연속성으로 최소값이 전역값에 수렴하고 모든 집적점이 전역 해다. 계수 0과 상수 출력이면 유일성은 실패한다. 반면 단위 시간에 y′=u, y(0)=0, H(y)=y², 표적 1, 가중치 0이면 J=u⁴/10−u²/3+1/2이다. 0은 (9)를 통과하나 1보다 비싸다. 그러므로 정지 판정은 전역 인증을 대신할 수 없다. 이는 논문의 일차 필요조건에 대한 반례가 아니다.

원문 수치 알고리즘이 보고한 각 비선형 사례와 이동 지평의 실제 해에 대한 독립적인 최적성 검증이 남는다.

<a id="PanCancerEnvelope"></a>

## 여러 암세포에 대한 병용 순서와 최악 반응 · `combination-treatment-optimization-pan-nalpcbi1009689`

[문제 분해 (로드맵)](../problems/combination-treatment-optimization-pan-nalpcbi1009689.json) · [Combination treatment optimization using a pan-cancer pathway model](https://doi.org/10.1371/journal.pcbi.1009689) · [원문](https://pmc-oa-opendata.s3.amazonaws.com/PMC8747684.1/PMC8747684.1.xml) · [NIH iCite 인용 11회](https://icite.od.nih.gov/api/pubs?pmids=34962919)

Combination treatment optimization, Eqs. (1)–(8).

Seven components, three penalties, single and robust scenarios, any number of steps, zero and positive viability, mechanistic response and global optimization.

여러 암세포에 대해 최악의 증식을 최소화하는 병용 계획은 무엇인가?

지수성장 가정에서 순서 불변성을 보이고 단계별 반응과 누적 반응을 분리했다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/PanCancerEnvelope.lean) 범위는 곱과 합의 순열 불변성, 이단계 개선, 누적량 보정 및 곱 오차이다.
- [수치·기호 검증 (SymPy)](../certificates/combination-treatment-optimization-pan-nalpcbi1009689/verify.py) 범위는 유한 사례 전수 비교와 지수 곱이다.

**누적량과 한 단계의 구별.** 같은 세포주에서 이전 상대량을 C라 두면 (6)의 우변은 C exp((η(τᵢ)−η(0))T)이고 (7)은 지수 인자 Vᵢ만이다. 두 좌변을 같은 뜻으로 쓰면 C=Vᵢ=1/2에서 1/4와 1/2가 충돌한다. 보정식은 C₀=1, Cᵢ=Cᵢ₋₁Vᵢ이며 귀납법으로 (8)과 (5)를 얻는다. 0인 인자도 나눗셈 없이 처리된다. 유한 곱과 합은 순열로 불변이므로 약제 조합의 다양성과 시간 순서의 효과는 구분된다. 두 조합의 반응이 (a,b),(b,a), 0≤a<b이고 비용이 같으면 섞어 쓸 때 최악값 ab는 같은 조합을 반복할 때의 b²보다 작다. 세 번째 선택지를 포함한 인증서는 유한 예에 한정된다.

**전역 오차.** α≥0인 7차원 단체와 그 n회 곱을 쓴다. 비어 있지 않은 유한 세포주 집합에서 각 반응 V가 연속이면 세 벌점 모두 연속이고 최솟값이 존재한다. 더 구체적으로 0≤V≤B이고 ℓ¹ 기준 공통 연속성 계수가 ω라 하자. 각 좌표를 간격 h로 내림하면 실행 가능하고 한 단계 오차 거리는 7h 이하이다. 곱의 차이는 한 인자씩 바꾸어 nBⁿ⁻¹ω(7h) 이하이며 유한 최댓값도 이 상계를 유지한다. 벌점의 Lipschitz 상수 K는 절댓값 합, 제곱합, 로그합 순서로 1, 2α, 1이다. 격자 최솟값에서 연속 최솟값을 뺀 값은 0 이상, nBⁿ⁻¹ω(7h)+7n|λ|Kh 이하이다. n=1은 곱 오차의 계수를 1로 읽고 α=0이면 선택지가 하나다. 단일 세포주와 (4)도 포함한다. (1)의 정상점이 복수일 수 있어 연속성은 일반적으로 자동이 아니다.

실제 경로 모형에서 정상점 선택과 연속성, 개별 최적값의 엄밀한 오차 인증이 남는다.

<a id="StrictPeakPenalty"></a>

## 호르몬 모형의 최고치 제한과 총량 최소화 · `optimal-contraception-dosing-strategy-nalpcbi1010073`

[문제 분해 (로드맵)](../problems/optimal-contraception-dosing-strategy-nalpcbi1010073.json) · [Toward an optimal contraception dosing strategy](https://doi.org/10.1371/journal.pcbi.1010073) · [원문](https://pmc-oa-opendata.s3.amazonaws.com/PMC10101497.1/PMC10101497.1.xml) · [NIH iCite 인용 8회](https://icite.od.nih.gov/api/pubs?pmids=37053167)

Eqs. (1)–(16), optimal control section after Fig. 4, integral with fourth power and 28-day horizon.

Original delay equations, dose minimum, strict peak constraint, tracking objective, continuous interpolants, individual or joint inputs and timings.

원래 호르몬 방정식에서 총량과 투여 시기를 동시에 최소화할 수 있는가?

엄격한 최고치 조건만 적용하면 연속적인 축소가 가능한 양의 총량 해는 최소일 수 없다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/StrictPeakPenalty.lean) 범위는 최고치 연속성 아래의 엄격한 개선, 추적항과 네제곱 비교이다.
- [수치·기호 검증 (SymPy)](../certificates/optimal-contraception-dosing-strategy-nalpcbi1010073/verify.py) 범위는 연속 및 구간별 제어의 적분, 열린 경계이다.

**열린 조건.** 원문에 쓰인 28일의 연속 비음수 제어 중 동시 축소가 허용되는 집합을 생각한다. 각각에 대한 단독 제어도 포함한다. 지연 이력은 고정한다. (1)–(16)의 분모가 양수이고 거듭제곱 항이 국소 Lipschitz인 정상 영역에 궤적이 머무는 경우, 그 콤팩트한 궤적 주위의 작은 관에서 상수 L을 고를 수 있다. 두 입력을 r배 하고 원래 상태와의 차이의 시점 t까지의 최대를 E(t)라 하자. 지연 차이도 E로 제어되므로 관을 벗어나기 전 E(t)≤L∫₀ᵗ(2E(s)+|1−r|‖u‖∞)ds이다. Grönwall 상계로 r을 1에 가깝게 잡으면 최초 이탈이 불가능하다. (15)의 직접 항까지 합치면 P4도 균일 수렴한다. 최고치의 차이는 균일 거리 이하라서 최고치 p(r)는 1에서 연속이다.

p(1)<5이고 총량 m>0이면 어떤 0<r<1에 대해 p(r)<5 및 rm<m이다. 따라서 엄격한 최고치 조건 하나 아래에서는 양의 최소 총량을 달성할 수 없다. 비음수 연속 제어의 총량이 0이면 항등적으로 0이다. 영 입력이 허용되며 조건을 충족하면 이미 최소이고, 아니면 위 가정 아래 달성점이 없다. 등호를 허용하거나 이산 제어만 허용하면 이 논증이 적용되지 않는다.

**별도 목적함수.** 원문의 적분은 P4 추적 오차, 첫 입력의 일차항, 둘째의 네제곱항이다. 같은 적분을 갖는 상수 x와 xt/14도 네제곱 적분이 16/5배 다르다. 제곱 추적 오차가 더 작아도 최고치가 더 클 수 있다. 이들은 목적함수의 비교 예이며 원래 지연 방정식의 환자별 궤적을 제시한 것이 아니다. LH 봉우리 부재처럼 단순 축소로 유지되지 않을 수 있는 조건, 실제 보간 제약, 원문 비용의 전역 최소와 시기까지 반증한 것으로 확대하지 않는다.

원래 지연계의 전체 판정 조건과 보간 제약에서의 최적 시기 및 비용 인증이 남는다.

<a id="PrognosisOccupancy"></a>

## 암 예후 분류와 장기 개입의 최적성 · `optimal-cancer-prognosis-network-uncertainty-s1363701400203`

[문제 분해 (로드맵)](../problems/optimal-cancer-prognosis-network-uncertainty-s1363701400203.json) · [Optimal cancer prognosis under network uncertainty](https://doi.org/10.1186/s13637-014-0020-3) · [원문](https://pmc-oa-opendata.s3.amazonaws.com/PMC5270461.1/PMC5270461.1.xml) · [NIH iCite 인용 6회](https://icite.od.nih.gov/api/pubs?pmids=28194170)

PBN intervention, Eqs. (3)–(16), Theorem 1 and tie rule.

Finite state, action and network sets, ergodic controlled kernels, occupation LP and reconstruction, all classes, observation and posterior, ties, zero priors and deterministic selection.

유한 확률망에서 장기 개입과 베이즈 예후 분류를 어떻게 최적화하는가?

기존 정리를 재검증했다. 결정적 최적 정책은 선택할 수 있지만 임의의 최적 점유량에서 자동으로 나오지는 않는다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/PrognosisOccupancy.lean) 범위는 점유량 복원, 지지 축소 경계, 분류 손실 부등식, 정규화와 동점 예이다.
- [수치·기호 검증 (SymPy)](../certificates/optimal-cancer-prognosis-network-uncertainty-s1363701400203/verify.py) 범위는 동점 전이, 무작위 점유량, 모든 소형 분류기 비교와 사후확률이다.

**장기 제어.** 유한 상태 S, 유한 행동 A는 공집합이 아니다. 각 결정적 정상 정책에서 기약이고 비주기적이라는 원문 가정을 사용한다. 무작위 정상 정책에서도 각 행마다 양의 확률로 쓰는 행동을 하나 고르면 그 결정적 사슬의 모든 양의 간선이 보존된다. 따라서 기약성과 비주기성이 유지된다. 유일한 정상분포 π의 모든 성분이 양수이고 시간평균이 초기값과 무관하게 π로 수렴한다.

임의의 이력 의존 정책에서도 0부터 N까지의 기대 방문 빈도 ν_N(x,a)를 만든다. 질량은 1이고 상태별 유입과 유출의 차이는 시작과 N+1 시점 확률의 차이를 N+1로 나눈 것이다. 비용의 liminf를 달성하는 부분열에서 다시 수렴 부분열을 취하면 극한은 (6) 다음의 선형계획을 만족한다. 따라서 원문의 limsup 비용도 이 계획의 최솟값 이상이다. 임의의 정상 정책이 실행 가능점을 주고 제약집합은 닫힌 단체의 닫힌 부분집합이라 최솟값이 있다.

역으로 실행 가능점의 행합 m이 양수인 행에 (7)을 쓰고 영인 행에는 임의 정책을 넣는다. 균형식에 의해 m은 그 정책의 정상분포다. 위 기약성으로 영인 행은 실제로 없다. 비용 보존으로 하한에 도달한다. 양의 원소 수가 가장 작은 최적점을 고른다. 균형식 하나는 종속이므로 정규화 포함 계수행렬의 계수는 |S| 이하이다. 양의 열이 더 많으면 그 지지 위에 영이 아닌 영공간 방향 d가 있다. 합이 0이므로 두 부호가 모두 있다. 작은 양방향 이동이 가능하므로 목적함수 기울기는 이 방향에서 0이다. t=min_{dᵢ>0}νᵢ/dᵢ로 ν−td를 취하면 지지가 줄어 모순이다. 행마다 한 원소만 남아 결정적 최적 정책을 얻는다.

정확한 한정은 ‘그렇게 선택할 수 있다’이다. 두 행동의 전이행렬이 모두 모든 원소가 1/2인 2×2 행렬이면 각 원소 1/4의 점유량도 최적이나 (7)은 무작위다. 이는 유한 사슬의 동점 예이며 특정 실험망에서 동점이 있었다는 뜻은 아니다.

**분류.** 나쁜 상태의 최적 확률을 s, 무개입 확률과의 차를 Δ라 하자. s<α이면 Δ<β₁일 때 1, 나머지는 2다. s≥α이면 Δ≥β₂일 때 3, 나머지는 4다. 이 규칙은 최적 정책이 여럿이어도 일정하다. 관측은 개입 전 분포를 쓴다. wᵢ(x)=Σ_{R∈Θᵢ}Λ(R)πᴿ(x)라 두면 0–1 손실의 기댓값은 Σₓ(Σᵢwᵢ(x)−w_{ψ(x)}(x))이다. 유한한 각 행에서 최대값을 택하고 동점이면 최소 첨자를 택하면 (13)과 (14)를 얻는다. 다른 선택과의 차이는 비음수 항들의 합이므로 최적성도 역으로 특징지어진다. 사전질량 0인 반은 (9)로 나누지 않고 가중치 0으로 둔다. 행합은 전체 사전질량 1과 기약성으로 양수이므로 (15)는 정규화되고 주어진 망에서 정답 집합의 확률이 (16)이다. 이로써 유한망 정리와 제어 문제를 재검증한다. 실제 환자에서의 성능 추정은 이 정리의 결론에 포함되지 않는다.

<a id="BloodMarrowModes"></a>

## 혈액 속 종양 DNA와 골수 세포량의 관계 · `modeling-early-treatment-response-isci2023108271`

[문제 분해 (로드맵)](../problems/modeling-early-treatment-response-isci2023108271.json) · [Modeling early treatment response in AML from cell-free tumor DNA](https://doi.org/10.1016/j.isci.2023.108271) · [원문](https://pmc-oa-opendata.s3.amazonaws.com/PMC10690559.1/PMC10690559.1.xml) · [NIH iCite 인용 5회](https://icite.od.nih.gov/api/pubs?pmids=38047080)

Equations 1–3 and STAR Methods, explicit solutions and sensitivity equations for models 1–3.

One, two and three compartments, all positive rates and their coincidences, initial pools, observation scale, sensitivities, identifiability and clinical inference.

혈중 종양 DNA로 골수 세포량과 이동 속도를 구분할 수 있는가?

세 속도가 겹치는 해의 누락항과 민감도 부호를 고쳤다. 제거 속도를 고정해도 관측이 같은 두 해를 구성했다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/BloodMarrowModes.lean) 범위는 두 시점의 식별 조건, 특이해 두 개, 변환식과 미분 재귀식, 초기 기울기 및 부호 반례이다.
- [수치·기호 검증 (SymPy)](../certificates/modeling-early-treatment-response-isci2023108271/verify.py) 범위는 속도 일치 다섯 유형의 역변환과 미분식 및 동일 출력이다.

**모든 속도 중복의 공통 보정.** 표 2를 기준으로 B′=−dB, M′=dB−bM, P′=bM−cP, y=aP라 둔다. Eᵣ(t)=exp(−rt)이고 *를 시간 합성곱으로 쓰면
B=B₀E_d, M=M₀E_b+d E_b*B, P=P₀E_c+b E_c*M이다.
적분인자로 각 식의 초기값과 미분식이 동시에 확인되고 순차적으로 유일하다. 두 단계에서는 M을 빼고 dB를 P의 유입으로 쓴다. 한 단계에서는 유입도 없다. 변환 변수 z>0에서 X=(X₀+F)/(z+r)는 각 단계의 라플라스 변환이다. 독립 매개변수에 대한 방향 미분은 δX=(δX₀+δF−Xδr)/(z+r), δy=aδP+Pδa이다. 먼저 미분하고 그 다음 속도들을 일치시켜야 한다. 이 재귀식은 서로 다른 속도, 세 가지 두 속도 일치 및 삼중 일치에서 모두 정칙이다. 고정된 초기량 대신 (3)을 쓰면 M₀=cP₀s_c/b에도 연쇄법칙을 적용한다.

STAR Methods의 삼중 일치식에서 gM₀t 항을 빠뜨리면 g=33, 초기량 모두 1일 때 P′(0)이 −33이지만 표 2는 0을 준다. 보정값은 (P₀+gM₀t+g²B₀t²/2)E_g이다. 두 번째와 세 번째 속도만 같을 때의 양의 지수항도 d=1, b=c=2, B₀=1이면 2eᵗ로 발산하나 합성곱은 0으로 감쇠한다. 한 단계의 c 민감도는 −atP₀E_c이다. 두 단계의 초기 P₀ 민감도는 aE_c이며 양의 지수는 t>0에서 틀린다. 세 단계에서 B의 b 민감도는 0이고 −tB는 d에 대한 값이다. 이들 오식에 대한 공통 대체식이 위 재귀식이다. 개별 인쇄 항 전부를 Lean으로 대조했다는 의미는 아니다.

**비식별성과 예외.** c=33을 고정하고 B₀>0과 두 연속 관측 B,y가 주어지면 B로 d를 구한다. w=y′+cy로 두면 w′+bw=abdB이다. 두 시점에서 w/B가 다르면 두 계수가 유일하므로 b,a,M₀=w(0)/(ab),P₀=y(0)/a와 s_c도 복원된다. 비가 상수 k이면 (b−d)k=abd라서 b>d가 필요하다. d=B₀=k=1, y(0)=1/33에서 (b,a,M₀,P₀)=(2,1/2,1,2/33) 및 (3,2/3,1/2,1/22)는 모두 (1)–(3)을 만족하고 같은 관측을 준다. 따라서 일반 위치에서의 식별성과 모든 점에서의 유일성은 구별해야 한다. 두 단계는 w=adB라서 a도 정해진다. 한 단계는 aP₀만 보인다. 이 분석은 개별 연속 자료에 관한 것이며 모집단 모수 추정은 별도이다.

혼합효과와 측정 오차가 있는 임상 자료에서 골수량을 복원하는 문제는 남는다.

<a id="GlobalBasisFailure"></a>

## 빈혈 제어에서 임의 기저의 수렴 보장 · `individualized-drug-dosing-rbf-galerkin-jcmpb201706008`

[문제 분해 (로드맵)](../problems/individualized-drug-dosing-rbf-galerkin-jcmpb201706008.json) · [Individualized drug dosing using RBF-Galerkin method: Case of anemia management in chronic kidney disease](https://doi.org/10.1016/j.cmpb.2017.06.008) · [원문](https://pmc-oa-opendata.s3.amazonaws.com/PMC6287741.1/PMC6287741.1.xml) · [NIH iCite 인용 4회](https://icite.od.nih.gov/api/pubs?pmids=28774438)

RBF-Galerkin method, Eqs. (1)–(18), flexibility claim after (18), MRHC (19)–(20).

Fixed and arbitrary global radial functions and points, continuous and quadrature constraints, all sizes, convergence to the exact optimal state and control, distinguish MRHC simulation.

빈혈 모형에서 임의의 전역 방사기저로 개인별 최적 제어를 근사할 수 있는가?

무조건 보간 유일성과 잔차만으로 얻는 최적쌍 수렴에 반례를 구성했다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/GlobalBasisFailure.lean) 범위는 상수 기저의 퇴화, 유일한 영 제어, 제약을 지키는 비용 개선과 단사 조건이다.
- [수치·기호 검증 (SymPy)](../certificates/individualized-drug-dosing-rbf-galerkin-jcmpb201706008/verify.py) 범위는 상태 방정식, 초기값 및 행렬 계수이다.

**반례의 범위.** (6)의 정의는 상수 ρ=1도 허용한다. 두 중심이 달라도 보간행렬의 두 열은 같다. 비상수 1+r²도 번역들의 차원이 3 이하라 네 중심에서 특이하다. (18) 다음의 무조건 유일성 문장은 성립하지 않는다. 단, 이 사실만으로 특정 수치 예의 실패를 추론할 수 없다.

상수 커널에서는 초기조건으로 두 상태가 항상 0이다. (11)의 첫 잔차 또는 (13)의 가중합은 k,τ와 가중치 합이 양수이면 상수 입력까지 0으로 강제한다. 이 해는 경로 제약도 지키며 각 부등식의 여유는 상수로 나타낼 수 있다. 모든 크기에서 잔차는 정확히 0이다. 반면 (1)–(5)의 수학적 예로 목표 편차 1, k=1/1000, τ=60, 평형 입력 1000을 두자. 일정 입력 10이면 s=t/60에서 x₂=(1−(1+s)e⁻ˢ)/100, x₁=se⁻ˢ/6000이다. 미분과 초기조건은 직접 대입으로 일치한다. eˢ≥1+s로 제약을 만족하며 (2)의 피적분함수는 전 시간에서 영 입력보다 작다. 따라서 영 해열은 어떤 양의 지평에서도 최적쌍으로 수렴하지 않는다. 수치는 방정식의 반례용이며 환자 자료에서 추정한 값이 아니다.

**보정.** 서로 다른 중심에서 엄밀한 양의 정부호 커널이면 영공간의 비영벡터가 양의 이차형식과 모순이라 보간이 유일하다. 단순 예는 대각 1, 비대각 1/2이다. 약한 잔차 소거에서 강한 소거를 도출하려면 잔차가 시험공간에 속하고 그 위의 Gram 사상이 단사인 경우면 충분하다. 제어가 u로 L² 수렴하며 초기 오차와 동역학 잔차가 각각 0과 L²의 0으로 가면 변분공식과 Cauchy–Schwarz에 의해 상태 균일 오차는 exp(‖A‖T)(초기 오차+√T(‖B‖‖Δu‖₂+‖잔차‖₂)) 이하이다. 최적성까지는 극한의 실행 가능성과 각 실행 가능 비교쌍에 대한 비용 회복열이 더 필요하다. 이때 이산 최소 부등식에 극한을 취하면 된다.

실제로 사용한 기저와 이동 지평 제어에 대한 정확도 및 개인별 성능의 독립 검증이 남는다.

<a id="OralRateAmbiguity"></a>

## 경구 자료로 흡수와 제거를 구분할 수 있는가 · `is-one-compartment-model-11095023035821`

[문제 분해 (로드맵)](../problems/is-one-compartment-model-11095023035821.json) · [Is the One-Compartment Model with First Order Absorption a Useful Approximation?](https://doi.org/10.1007/s11095-023-03582-1) · [원문](https://pmc-oa-opendata.s3.amazonaws.com/PMC10547630.1/PMC10547630.1.xml) · [NIH iCite 인용 3회](https://icite.od.nih.gov/api/pubs?pmids=37594592)

Models based solely on oral data, Eqs. (1)–(9), Bateman and IG input, Discussion.

Bias in absorption time and exposure with unknown disposition, positive and coinciding rates, IG mixture, empirical gamma curve and population fits.

경구 관측만으로 평균 흡수 시간과 노출량의 편향을 결정할 수 있는가?

정확한 곡선에서 흡수와 제거의 교환 모호성을 분류하고 혼합식의 중복 첨자를 고쳤다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/OralRateAmbiguity.lean) 범위는 교환, 합과 이차 계수에서의 복원, 편향과 혼합 평균의 보정이다.
- [수치·기호 검증 (SymPy)](../certificates/is-one-compartment-model-11095023035821/verify.py) 범위는 적분, 동일 속도 극한, 원점 미분과 로그 오목성이다.

**정확한 곡선의 정보량.** 흡수와 제거 속도 a,b>0, 양의 초기 기울기 q에 대해 (5)는 q(E_b−E_a)/(a−b)로 쓸 수 있다. Eᵣ=exp(−rt)이다. 같아지면 qtE_b다. 원점에서 1,2,3차 미분은 q, −q(a+b), q(a²+ab+b²)라서 합과 곱을 복원한다. 따라서 가능한 순서 없는 쌍은 유일하다. 반대로 순서를 바꿔도 같은 곡선이다. 크기 계수가 미지인 모형에서는 둘 다 가능하다. MAT 오차는 교환 시 (a−b)/(ab)로 부호가 달라지고 속도 일치 시 0이다. 같은 관측만을 쓰는 모든 추정량의 두 절대오차 중 큰 값은 |1/a−1/b|/2 이상이며 중점이 이 하한을 달성한다. 전 속도 범위에서는 이 하한이 유계가 아니다. AUC=q/(ab)와 MBRT=1/a+1/b는 양쪽이 같다. CC″−C′²=−q²E_{a+b}이므로 양의 시간에서 로그 오목성이 필수다.

**인쇄식.** (1)에 두 번 쓰인 f₁은 혼합 평균을 MT₁으로 만든다. p=1/2, 두 평균 1과 3이면 (3)은 2다. 뒤의 성분을 f₂로 바꾸면 정규화된 역가우스 성분의 기댓값 선형성으로 (3)이 복원된다. 일반적으로 비음수 입력과 처분 응답의 시간 합성곱에서 질량은 곱이고 정규화 일차 모멘트는 합이다. 이는 t=s+r로 치환하고 비음수 적분 순서를 바꾸면 된다. 따라서 (9)는 MBRT에서 MDRT를 한 번 빼는 식이다. 원문에 번호 (6)이 두 번 나오므로 감마 곡선은 모양 k>1로 구별한다. 치환 x=bt로 AUC=AΓ(k)/bᵏ, MBRT=k/b이지만 이 경험 곡선만으로 MAT의 분해가 정해지지 않는다.

모형이 다른 경우와 유한 인구집단 자료에서 보고한 개별 추정 편향의 재검증이 남는다.
