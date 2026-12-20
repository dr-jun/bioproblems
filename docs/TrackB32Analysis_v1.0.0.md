# Track B 32차 수리 검증

이 문서는 원문 질문과 해석 논증을 잇는다. 원문 질문, 명제, 출처, 검토 범위와 파일 해시는 각 문제 JSON의 scope_audit에 보관했다. 형식증명에 적은 범위만 Lean으로 검사했다. 나머지 분석과 수치 예의 역할은 따로 명시했다. 모델상 결과로 임상 선택을 권하지 않는다. 인용은 2026년 12월 20일 NIH iCite 기준이다.

<a id="MSCMechanotransductionMemory"></a>

## 줄기세포가 배양 바닥의 단단함을 기억하는 조건 · `mathematical-mechanotransduction-reveals-how-s129180170429x`

[원논문](https://doi.org/10.1186/s12918-017-0429-x) · [전문](https://pmc-oa-opendata.s3.amazonaws.com/PMC5434622.1/PMC5434622.1.xml) · [인용 49회](https://icite.od.nih.gov/api/pubs?pmids=28511648) · [문제 분해 (로드맵)](../problems/mathematical-mechanotransduction-reveals-how-s129180170429x.json)

Peng et al., (1)–(6), (12)–(16), two seeding passages, Fig. 6.

All six states with feedback and its ablation, zero stiffness, saddle-node versus duration, stochastic landscape and transition times.

배양 시간은 평형식의 독립 변수가 아니다. 고유값이 0이 되는 조건과 배양 전환 조건을 분리했다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/MSCMechanotransductionMemory.lean) 범위는 행렬식과 기울기 등가, 시간 미분, 비퇴화 횡단, 피드백이 없을 때 접힘 배제이다.
- [수치·기호 검증 (SymPy)](../certificates/mathematical-mechanotransduction-reveals-how-s129180170429x/verify.py) 범위는 6차 특성다항식과 영점 조건, 피드백 제거와 강성 미분이다.

**평형의 접힘과 배양 시간.** 식 (1)–(6)의 SAA를 x, YAP/TAZ를 y, 네 계통을 zᵢ로 쓰자. 단단함 S를 고정하면 우변은 (F(S,z)−d₁x, k₅x−d₂y, Gᵢ(x,y)−cᵢzᵢ)다. cᵢ=dᵢ₊₂이다. F는 식 (1)의 네 항을 합친 생산률로 두고, Gᵢ는 식 (3)–(6)의 서로 다른 활성·억제항을 그대로 둔다. 평형에서는 y=k₅x/d₂, zᵢ=Gᵢ(x,y)/cᵢ다. 이를 대입한 첫 우변을 R(x,S)라 하면 R=0이 정확히 평형 조건이다. S>0이면 x=0에서 양수이고 포화 상한 x=Σkᵢ/d₁에서는 음수다. S=0에서는 영점 자체를 포함하여 비음수 근을 검사한다.

bᵢ=F_zᵢ, uᵢ=Gᵢ,x, vᵢ=Gᵢ,y로 두면 특성다항식은 다음과 같다.

P(λ)=(λ+d₁)(λ+d₂)Πᵢ(λ+cᵢ)−Σᵢ bᵢ[(λ+d₂)uᵢ+k₅vᵢ]Πⱼ≠ᵢ(λ+cⱼ).

마지막 다섯 행을 소거하면 얻어지고, 다항식 항등식이므로 소거 중 분모가 0인 경우도 포함한다. P(0)=−d₂(Πcᵢ)Rₓ다. 따라서 내부에서 영고윳값은 정확히 Rₓ=0일 때 생긴다. P′(0)≠0이고 다른 허수축 근이 없고 Rₓₓ≠0이면 S>0에서 R_S>0이므로 단순 접힘이다. 실제로 S−S* = −Rₓₓ(x−x*)²/(2R_S)+o((x−x*)²)이다. 안정 가지 판정은 P의 나머지 근까지 요구한다. S=0의 한쪽 미분, Rₓₓ=0과 다중 영근은 이 판정에 포함되지 않는다.

첫 배양 시간 τ는 고정 배지의 벡터장에 들어가지 않는다. 따라서 (S,τ)를 두 독립 전개변수로 사용하면 (R,Rₓ)의 매개변수 야코비안에서 τ 열이 0이다. 순위 2인 일반 첨점 전개를 이 두 축으로 만들 수 없다. 대신 두 번째 배양에서 흡인영역 경계를 국소적으로 B(X)=0이라 할 때, 첫 배양 흐름 Φ의 전환 조건은 H(S,τ)=B(Φ_S(τ,X₀))=0이다. 매끄러운 분리면을 횡단하면 H_τ=∇B·f_S≠0이고 전환시각의 기울기는 −H_S/H_τ다. 형식증명의 횡단 보조정리는 이때 H를 그 점의 미분값으로 나눈 경우다.

**확률항.** (14)의 평형 공분산은 안정 야코비안 J에서 Σ=∫₀^∞exp(tJ)2D exp(tJᵀ)dt로 유일하다. 미분해 양 끝값을 취하면 식 (14)가 되고 동차 차이는 시간발전으로 0이 된다. 단순 영근에서 왼쪽 영벡터 w가 wᵀDw>0을 만족하면 양변을 w로 끼워 모순이 되므로 유한 정지 공분산은 없다. 이는 국소 정규근사 한계다. 확률밀도의 실제 장벽 통과 시간은 이 식으로 정해지지 않는다.

실제 분리면과 전환 시간, 퇴화점, 확률 장벽 통과 시간은 미해결이다.

<a id="SaturationPulseInverse"></a>

## 방사선 뒤 종양 부피로 성장과 민감도 구분 · `proliferation-saturation-index-adaptive-baye-00220191589013`

[원논문](https://doi.org/10.1080/09553002.2019.1589013) · [전문](https://pmc-oa-opendata.s3.amazonaws.com/PMC7081883.1/PMC7081883.1.xml) · [인용 28회](https://icite.od.nih.gov/api/pubs?pmids=30831050) · [문제 분해 (로드맵)](../problems/proliferation-saturation-index-adaptive-baye-00220191589013.json)

Sunassee et al., (1), fraction update immediately after (1), alpha/beta constraint, (2) and Bayesian fitting.

Fixed carrying capacity, unknown growth, sensitivity and saturation, individual and common parameters, pulses, identification and actual predictions.

서로 다른 두 조사 전후 관측으로 반응과 수용량을 복원했다. 식 (2)의 AIC는 같은 모수 수에서 잔차 순위를 거꾸로 매긴다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/SaturationPulseInverse.lean) 범위는 두 점에서 선형 계수 식별, 한 점 반례, 보존 범위, 인쇄식과 보정식의 순위이다.
- [수치·기호 검증 (SymPy)](../certificates/proliferation-saturation-index-adaptive-baye-00220191589013/verify.py) 범위는 조사 사이의 흐름, 두 점 역산과 포화 경계, 잔차 민감도이다.

**정확한 관측과 논문의 적합.** 원문의 상수 K>0, λ≥0, α≥0과 고정된 양의 분할 크기 d를 두고 β=α/10을 쓴다. 조사 사이의 정확한 시간 Δ 흐름은 KV exp(λΔ)/(K+V(exp(λΔ)−1))이다. 조사 시점의 사상은 x↦x−gx(1−x/K), g=1−exp(−α(d+d²/10))이다. 두 사상은 [0,K]를 보존한다. 따라서 임의의 주말 간격과 유한한 횟수도 합성으로 계산한다. 0과 K는 공통 고정점이며 이들만 관측하면 성장률과 민감도를 잃는다.

양의 조사 직전 크기 x와 직후 x⁺를 둘 다 관측한다고 하자. 상대 감소량 L(x)=1−x⁺/x=g−mx, m=g/K다. 같은 분할 크기에서 서로 다른 x,y가 있으면 m=(L(x)−L(y))/(y−x), g=L(x)+mx다. m>0, 0<g<1이면 K=g/m, α=−log(1−g)/(d+d²/10)가 유일하다. K보다 작은 양의 두 크기를 잇는 비조사 구간에서 λ는 두 log(V/(K−V)) 차를 경과 시간으로 나눈 값이다. K가 우선 알려진 단일 환자 모형에서는 한 번의 비포화 관측으로 g가 정해진다. 반대로 g와 λ가 공통으로 알려지고 g>0일 때 x/K=1−L(x)/g여서 포화도를 한 번에 구한다. 조사 한 쌍만 있고 K가 미지라면 x=1, (K,g)=(2,1/2),(3,3/8) 모두 x⁺=3/4를 준다. g=0 또는 d=0이면 조사로 K를 알 수 없다. 무조사 비상수 연속 곡선에서는 V′/V의 절편과 기울기로 λ와 K를 복원한다. 상수 자료만으로는 λ=0과 포화를 구별하지 못한다.

**식 (2).** 인쇄된 2k−2log(RSS/n)은 k,n이 같을 때 잔차 제곱합이 큰 쪽을 선호한다. n=4, RSS=4와 16에서 두 번째 값이 2log4만큼 작다. 독립 등분산 정규오차에서 −2log L=n log(2πσ²)+RSS/σ²이고, RSS>0이면 σ²=RSS/n에서 최소다. 따라서 보정한 AIC는 공통 상수를 제외하고 2k+n log(RSS/n)이다. 분산 추정까지 세면 공통 2가 추가된다. 이 경우 두 번째 값은 4log4만큼 크다. RSS=0에서는 분산의 양의 내부 최적점이 존재하지 않는다. 다른 오차 모형에는 해당 우도를 사용해야 한다. 이 판정은 기재된 식에 관한 것이며 실제 적합 코드가 그 식을 실행했다는 뜻은 아니다.

원문의 환자별 간헐적 영상은 위의 정확한 전후 쌍과 다르다. 파라미터를 공유하는 모형의 실제 예측 오차와 사후분포를 이 역산으로 보증할 수 없다.

간헐적인 영상 자료에서의 예측 성능과 환자별 모수 불확실성 평가가 남는다.

<a id="SpermatogonialStemStochasticFate"></a>

## 생식 줄기세포 집단의 소멸과 유지 · `capacity-stochastic-self-renewal-differentia-83jcb200907047`

[원논문](https://doi.org/10.1083/jcb.200907047) · [전문](https://pmc-oa-opendata.s3.amazonaws.com/PMC2779229.1/PMC2779229.1.xml) · [인용 22회](https://icite.od.nih.gov/api/pubs?pmids=19948499) · [문제 분해 (로드맵)](../problems/capacity-stochastic-self-renewal-differentia-83jcb200907047.json)

Wu et al., (1)–(3), Fig. 5, Materials and methods and Discussion, extrinsic input.

Preserve prior growth and clone calculation, finite niche, joint daughter law, extinction, environmental regulation and in-vivo scaling.

딸세포의 평균이 같아도 소멸이 달라진다. 유한한 틈새에서 소멸 판정과 수명 상계를 구했다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/SpermatogonialStemStochasticFate.lean) 범위는 생성함수 고정점, 같은 주변확률 반례, 세대별 기하 상계와 극한이다.
- [수치·기호 검증 (SymPy)](../certificates/capacity-stochastic-self-renewal-differentia-83jcb200907047/verify.py) 범위는 딸세포 결합분포, 평균, 소멸 확률식 및 용량별 검사이다.

**같은 평균으로 다른 운명.** 원문에서 s는 딸세포 한 개가 줄기세포인 주변확률이다. 두 딸이 모두 줄기세포인 확률 r은 max(0,2s−1)≤r≤s를 만족한다. 자식 수 0,1,2의 확률은 a=1−2s+r, 2(s−r), r이다. 평균 2s는 r과 무관하다. 일정한 환경에서 부모들 사이의 분열이 독립일 때 자손 생성함수 G는 G(x)−x=(x−1)(rx−a)를 만족한다. 소멸확률은 0에서 출발한 G 반복의 극한인 최소 고정점이다. 연속성과 단조성으로 임의의 비음수 고정점 아래에 머물며 극한도 고정점이다. r>0이면 min(1,a/r)이고 r=0이면 a>0에서 1, a=0에서 0이다. 특히 s=1/2에서 r=0이면 영구히 한 자식이 남지만 r=1/2이면 거의 확실히 소멸한다. 기존 초기 배양의 세대별 생존 비율은 줄기세포가 사라지지 않는 가정에서 읽어야 한다.

**유한한 틈새와 피드백.** 외부 유입이 없고 용량 K≥1인 임의의 유한 상태 모형을 생각한다. 줄기세포가 사라진 상태들을 흡수시키고, 생존 상태 사이의 전이행렬을 Q라 하면 초기 행분포 π에서 n세대 후 생존 확률은 정확히 πQⁿ1이다. 양의 확률로 도달 가능한 닫힌 생존 통신류가 있으면 영구 생존 확률이 양수다. 그런 류가 없으면 모든 도달 가능한 생존 상태에서 소멸로 가는 유한 경로가 있다. 경로 길이의 최댓값 L과 경로 확률의 양의 최솟값 ε를 택하면 mL세대 생존확률이 (1−ε)ᵐ 이하이므로 반대 방향도 성립한다. 이때 도달 부분에서 평균 수명은 π(I−Q)⁻¹1이다. 닫힌 류가 있으면 그 류를 별도 흡수 집합으로 분리해 일시 상태에서 같은 역행렬로 도달 확률을 구한다.

더 일반적으로 과거와 현재 환경을 조건으로 각 부모가 자식 0명을 낼 확률이 a₀>0 이상이고 부모 간에 조건부 독립이면 매 세대 소멸 확률은 상태가 어떻든 적어도 a₀ᴷ이다. 따라서 생존 꼬리는 (1−a₀ᴷ)ⁿ 이하, 평균 세대수는 a₀⁻ᴷ 이하다. a₀=1이면 첫 세대에 소멸하고 a₀=0이면 결론이 보장되지 않는다. 용량 1에서 고정 a>0이면 꼬리 (1−a)ⁿ과 평균 1/a가 정확하다. 보충 유입이 있거나 공간 상관이 강할 때는 독립 하한을 그대로 적용하지 않는다. 생체 내 GDNF와 공간에 따른 전이법칙은 배양의 평균 성장식에서 추정할 수 없다.

실제 조직의 환경 피드백과 개체 수에 따른 생존 시간의 정량 법칙이 남는다.

<a id="AngiogenesisChemoResistance"></a>

## 내성 종양의 치료 전환 조건 · `angiogenesis-chemotherapy-resistance-optimiz-00432021036579`

[원논문](https://doi.org/10.1007/s00432-021-03657-9) · [전문](https://pmc-oa-opendata.s3.amazonaws.com/PMC8236485.1/PMC8236485.1.xml) · [인용 22회](https://icite.od.nih.gov/api/pubs?pmids=34050795) · [문제 분해 (로드맵)](../problems/angiogenesis-chemotherapy-resistance-optimiz-00432021036579.json)

Bodzioch et al., system (1), (2), (6), (7)–(8), Optimal control problem, Table 2.

Original vascular dynamics, arbitrary finite horizon, combined schedules, nonnegative weights, resistance penalty, singular arcs and global synthesis.

임의의 유한 기간에서 치료의 전환식과 특이 구간의 유일 후보를 도출했다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/AngiogenesisChemoResistance.lean) 범위는 선형 비용 최소점, 제어항 소거와 특이 구간의 모든 대수 분기이다.
- [수치·기호 검증 (SymPy)](../certificates/angiogenesis-chemotherapy-resistance-optimiz-00432021036579/verify.py) 범위는 로그 성장과 저항 비용을 포함한 전환식의 두 번 미분이다.

**임의의 유한 기간에서의 필요조건.** 상태 X=(x,y,z)=(N₁,N₂,K), 끝시각 H>0, 약제들 u,v∈[0,1]로 둔다. f(X,v)는 원문 (1)의 u=0 우변이고 g=(−β₁x,0,−βz)다. ℓ=x+η₂y+ξ(1+tanh((y−x)/ε))/2, ε>0을 그대로 쓴다. 원문의 첫 running weight가 변하는 표기에서는 x를 η₁x로 바꾸면 같다. 초기 총량과 혈관량이 양수라고 하자. 기존 성장 상계와 z′≥−Cz로 유한 구간의 양의 혈관량 하한을 얻는다. N=x+y가 이 하한보다 작으면 N′≥−β₁N이다. 따라서 총량도 0에서 떨어져 있고 두 좌표는 경계에서 안쪽 또는 접선 방향이다. 이로써 로그 특이점을 피하면서 모든 제어에 공통인 유계 영역을 얻는다. 제어의 약한 별 부분열과 균일 수렴하는 상태 부분열을 취해 적분 방정식에 대입하면, u가 선형으로 들어가고 v가 주어져 있어 극한도 허용되며 비용이 수렴한다. 최적 제어는 존재한다.

H₀=ℓ+p·f, H_c=H₀+uφ, φ=θ+p·g이다. 고정 끝시각과 자유 종단 상태로 비정상 승수는 종단값 0인 동차 수반계를 주므로 배제된다. p(H)=(ω₁,ω₂,0)이며 p′=−∂_X H_c다. 최소 원리에 따라 거의 모든 점에서 φ>0이면 u=0, φ<0이면 u=1이다. φ=0에서는 일차 조건만으로 결정되지 않는다. 특히 φ(H)=θ−β₁ω₁x(H)가 0이 아니면 연속성에 의해 끝구간이 결정된다.

**특이 구간.** D를 상태 미분이라 하고
ψ=p·(Dg f−Df g)−Dℓ·g로 두면 φ′=ψ다. f의 v 항은 z 좌표의 선형 배율이라 g와의 괄호가 0이다. 따라서 ψ는 u와 v에 직접 의존하지 않는다. v가 가측이어도 v′ 항 없이 거의 모든 점에서

ψ′=A+B u,  A=D_Xψ·f−D_pψ·D_XH₀,  B=D_Xψ·g−D_pψ·D_Xφ.

특이 구간에서 φ=ψ=0이고 B≠0이면 유일한 후보는 −A/B다. 범위를 벗어나면 그 구간은 성립하지 않는다. B=0이고 A≠0이면 불가능하며 둘 다 0이면 고차 조건이 필요하다. 두 끝값을 포함해 이 분류는 필요조건이다. 모든 허용 가중치를 0으로 놓을 수 있는 일반형에서는 모든 제어가 최적이다. x 항의 가중치를 1로 고정한 인쇄식에는 이 특수 예를 적용하지 않는다. 일정한 중간 투입이 최적이라는 일반 결론은 나오지 않는다.

전역 검증의 충분조건도 명시할 수 있다. 도달 영역에서 미분 가능한 V가 V(H,X)=ω₁x+ω₂y와 V_t+ℓ+D_XV·f+min(0,θ+D_XV·g)=0을 만족하면 임의의 궤도에서 dV/dt+ℓ+θu≥0이다. 적분하면 V가 비용 하한이고 거의 모든 시각에 최소를 택하는 궤도에서 등호가 성립한다. 이러한 V의 실제 구성과 퇴화 구간의 최적성은 별도 문제다.

고차 특이 구간과 전역 최적 치료 경로의 결정이 남는다.

<a id="OccupancyMassBalance"></a>

## 세포 형광으로 약물의 표적 결합률을 알 수 있는 조건 · `quantification-cellular-drug-biodistri-2adtp202000125`

[원논문](https://doi.org/10.1002/adtp.202000125) · [전문](https://pmc-oa-opendata.s3.amazonaws.com/PMC8114878.1/PMC8114878.1.xml) · [인용 6회](https://icite.od.nih.gov/api/pubs?pmids=33997266) · [문제 분해 (로드맵)](../problems/quantification-cellular-drug-biodistri-2adtp202000125.json)

Cellular drug biodistribution, Eq. (1), Fig. 1 and 2, derivation from total and free target.

Measured carrier versus proportional reporter signals, all mass balances and concentration limits, unknown calibration, real delivery and target occupancy.

총량과 비점유 표적의 형광 보정값이 주어진 경우의 유일한 해를 구했다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/OccupancyMassBalance.lean) 범위는 물리적 해의 유일성, 역산과 허용 범위의 동치, 보정값 반례이다.
- [수치·기호 검증 (SymPy)](../certificates/quantification-cellular-drug-biodistri-2adtp202000125/verify.py) 범위는 결합 평형의 판별식과 단조성, 0과 포화 경계이다.

**원문의 평형식.** 보정한 총 표적 T=γ BFP, 비점유 표적 F=α BFL, 결합량 B=T−F, 총 약물량 D, 해리상수 k를 둔다. 직접 측정한 값은 형광 신호이며, 양의 보정계수가 알려져 있고 원문의 선형 측정·평형 가정을 만족할 때의 결론이다. 평형 조건은 0≤B≤min(T,D), (T−B)(D−B)=kB이다. 가능한 두 해 b,c의 차는 (b−c)(T+D+k−b−c)=0이다. 둘째 인자가 0이면 모든 비음수 여유가 0이어서 역시 b=c다. 구간 양 끝에서 좌변과 우변 차는 TD와 −k min(T,D)여서 해가 존재한다. 한 점 구간도 같다. 물리적인 해는 작은 근

B=(T+D+k−√((T−D)²+2k(T+D)+k²))/2

이다. T,D,k가 동시에 0이면 B=0이고, 이외에는 2TD를 큰 쪽 분자 T+D+k+√…로 나눈 식이 동치다.

T,k>0이면 유한한 해의 필요충분조건은 0<F≤T다. B/T=1−F/T이고 D=T−F+k(T/F−1)이다. F=T이면 D=0이며 F→0에서 D는 발산한다. 도함수는 −1−kT/F²여서 완전 점유에 가까울수록 같은 측정 오차가 큰 농도 오차로 이어진다. T=0이면 B=0이나 점유율 자체가 정의되지 않는다. k=0을 질량수지의 극한으로 허용하면 B=min(T,D)이다. F=0이면 D≥T라는 하한만 남고 F>0이면 D=B다.

**관측의 한계.** T=2,D=2와 T=3,D=4는 k=1에서 모두 F=1이고 점유율은 1/2와 2/3이다. 같은 두 형광 원시값이라도 γ를 모르면 이 두 경우를 구별하지 못한다. 점유율에는 α/γ가 필요하고 농도에는 절대 보정도 필요하다. 운반체 형광 하나만으로 두 신호가 정해진다는 식은 없다. 따라서 이 계산은 논문의 경쟁 결합 측정식을 재검증하고 역산의 한계를 규정한다. 전달체 신호로 실제 세포의 방출과 결합을 추정하는 추가 관계는 실측 문제로 남는다.

운반체 신호에서 실제 세포 내 방출량을 정하는 관계와 실측 검증이 남는다.

<a id="PsoriasisMSCControl"></a>

## 건선 면역 모형의 안정성과 치료 간격 · `mathematical-insight-control-disease-psorias-41598024712513`

[원논문](https://doi.org/10.1038/s41598-024-71251-3) · [전문](https://pmc-oa-opendata.s3.amazonaws.com/PMC11413237.1/PMC11413237.1.xml) · [인용 3회](https://icite.od.nih.gov/api/pubs?pmids=39300232) · [문제 분해 (로드맵)](../problems/mathematical-insight-control-disease-psorias-41598024712513.json)

Kushary et al., (2), (8)–(11), Lemma 3, (12)–(22), Theorem 4 and Tables.

Preserve all invariant-region, projection and pulse claims. Unique equilibrium global stability, Table 1 versus universal parameters, original remission objective and joint control.

보조정리 3의 조건과 양립하는 불안정한 유일 양의 평형을 찾았다. 정리 4의 사영 상한도 바로잡았다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/PsoriasisMSCControl.lean) 범위는 평형 대입과 유일성, 행렬식과 불안정근, 보정 안정 충분조건, 경계 접선과 사영이다.
- [수치·기호 검증 (SymPy)](../certificates/mathematical-insight-control-disease-psorias-41598024712513/verify.py) 범위는 원식 직접 미분과 고윳값, 유일 양의 근과 상한 오류이다.

**보편 안정성의 반례.** 논문의 식 (2)와 보조정리 3에 적힌 양의 모수 가정을 쓴다. 아래 수치는 정리를 검사하기 위한 무차원 예다. 표 1의 환산값이나 임상 투여값으로 쓰지 않는다. 먼저 공통 시간 배율을 적용하기 전의 값을 둔다.

- (α_T,α_D,α_K,α_SM)=(1/2,2,28,1), (μ_T,μ_D,μ_K,μ_SM)=(1,1,1/2,1).
- η=126, T_max=252, β₁=54, β₂=2, γ₁=γ₂=1, ξ=7/8.
- 네 우변 전체에 1/4을 곱한다. 즉 모든 α, μ, β, η, ξ를 4로 나누고 두 γ와 T_max를 그대로 둔다. 이 단계까지가 실제 반례의 계수 지정이다.

S=1이고 D=2/(1+T), K=56+112T/(1+T)다. 식 (2)의 첫 우변을 f라 하면 4(1+T)f=−(T−1)(T²+46T+1)/2이므로 유일한 양의 평형은 (1,1,112,1)이다. 양의 유입으로 좌표면 위 평형은 없다. S의 독립 고윳값은 −1/4이다. 나머지 세 변수의 야코비안은 행별로 (−1/4,−27/4,−7/32), (−1/4,−1/2,0), (7,7,−1/8)이다. 특성식은

(λ+1)(λ²−λ/8+3/16) = λ³+(7/8)λ²+λ/16+3/16.

따라서 보조정리 3의 하한은 max(1/4,1/4), 중간값은 C₁=7/8이고 상한 1보다 작다. 그러나 C₁C₂−C₃=−17/128이고 근 (1±i√47)/16은 실수부가 양수다. 내부 평형이라 작은 섭동을 양의 영역에서 취할 수 있다. 선형화 불안정성 정리에 따라 국소 안정성과 전역 점근 안정성이 모두 실패한다. 본문에서 C₁C₂>C₃를 독립적으로 가정하면 이 예는 그 가정을 만족하지 않는다. 반례가 겨냥하는 것은 바로 그 부등식이 기재된 보조정리 조건에서 자동으로 따라온다는 추론이다.

**보정.** μ_SM>0일 때 삼차식의 모든 근이 열린 좌반평면에 있는 필요충분조건은 C₁>0, C₃>0, C₁C₂>C₃이다. 비음수 실수부를 가진 근을 실수부와 허수부로 나눠 배제하는 방향을 형식화했다. 역방향은 실근 −w와 나머지 인자 λ²+sλ+t를 취하면 w,s,t>0이고 C₁C₂−C₃=s(t+ws+w²)>0이다. 등호에서 C₁,C₃>0이면 순허수 쌍이 생겨 비선형 판정이 더 필요하다. 식 (8)의 모든 면에서 엄격 음이라는 표기도 성립하지 않는다. S=B₄에서는 도함수가 0이다. 하한 S_min≤B₄라면 하단 면에서 안쪽 또는 접선 방향이고, 다른 세 좌표에는 기존 부등식이 적용된다.

**제어 문제.** (15)의 u 항은 상수항을 빼면 W(u−Φ)²이다. W>0일 때 구간 최소점은 (18)의 [0,u_max] 사영이다. 정리 4의 상한 1은 u_max<1일 때 일반적인 사영식이 될 수 없다. Φ=2, u_max=1/2에서 두 사영값은 각각 1과 1/2이다. 이는 사영식 자체에 대한 반례이며 특정 환자 궤도에 대한 주장은 아니다.

식 (13)을 식 (19)의 공동 비용으로 연장하고, 펄스 비용이나 상한을 전혀 주지 않는 해석에서는 유한한 최적 펄스가 없다. 첫 펄스 직후부터 유한 길이 H의 구간에서 K_b를 같은 초기값의 K_b′=α_K−μ_K K_b 해로 두자. 변분상수법으로 K−K_b는 양의 지수 커널과 (1−u)(P₁(S)+P₂(S))TD의 합성곱이다. 따라서 유한 투입에서 양의 시간에 엄격히 양수다. 반면 u=0, 고정 주기, 첫 투입량 δ에 대해 S≥δ exp(−μ_SM H)이고 T,D는 δ와 무관하게 유계다. γ₁,γ₂>0이면 K−K_b는 균일하게 O(δ⁻¹)로 간다. 비용 하한 ∫K_b는 달성되지 않는다. 이 결과는 무제한 투입이라는 수학적 해석에만 해당한다. 본문은 실제 횟수와 간격의 제한을 별도로 논의한다. 임상 제한을 둔 공동 최적화와 특정 표 1의 전역 안정성은 이 반례로 판정하지 않는다.

표 1의 전역 안정성과 제한된 주기·투입량·제어의 공동 최적화가 남는다.

<a id="InvasionItoFlux"></a>

## 세포 밀도식에서 개별 암세포의 이동 법칙 찾기 · `stochastic-differential-equation-cancer-cell-00285023019344`

[원논문](https://doi.org/10.1007/s00285-023-01934-4) · [전문](https://pmc-oa-opendata.s3.amazonaws.com/PMC10271912.1/PMC10271912.1.xml) · [인용 2회](https://icite.od.nih.gov/api/pubs?pmids=37318599) · [문제 분해 (로드맵)](../problems/stochastic-differential-equation-cancer-cell-00285023019344.json)

Sect. 2 critical question, Eqs. (1)–(5), (6)–(21), tests (22)–(26), (34)–(37).

Relate the full advection-diffusion operator and Itô drift/covariance in d=2,3, including variable and degenerate diffusivity, nonuniqueness, localization, decay and bounded domain flux.

위치에 따라 확산이 변할 때 개별 암세포의 이동 계수와 공분산을 정하는 필요충분조건을 재검증했다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/InvasionItoFlux.lean) 범위는 임의 차원의 계수 비교, 유속 등가, 음의 분산 반례와 실수 제곱근, 경계 유속이다.
- [수치·기호 검증 (SymPy)](../certificates/stochastic-differential-equation-cancer-cell-00285023019344/verify.py) 범위는 2·3차원에서 대칭 이방성 확산의 전체 미분식, 두 수치 예의 계수와 퇴화점이다.

**원문 질문의 판정 범위.** §2가 명시한 질문은 밀도 방정식의 이류 A와 확산 D에서 이토 방정식의 이동 계수와 잡음 계수를 어떻게 정하는가이다. 원문 (4)는 D=VVᵀ를 요구하므로 대칭 양의 준정부호다. 차원 2, 3, 위치별 계수, 공간 미분이 가능한 원문의 전개 범위에서 두 연산자가 모든 초기 분포에 대해 일치하는 조건을 구한다. 표본 하나의 경로 법칙을 통계적으로 추정하거나 임의의 경계에서의 수치 오차 순위를 주장하지 않는다.

**양방향 증명.** 내부에 지지된 매끄러운 시험함수 φ를 택해 (1)을 두 번 부분적분한다. 그 결과 시험함수에 작용하는 연산자는

Lφ=(A+div D)·∇φ+D:∇²φ,  (div D)ᵢ=Σⱼ∂ⱼDᵢⱼ.

이토 공식에서 같은 연산자는 b·∇φ+(σσᵀ):∇²φ/2다. 두 표현이 같으려면 b=A+div D, σσᵀ=2D여야 한다. 각 내부 점에서 선형·이차 다항식에 그 점 근처에서 1인 매끄러운 절단함수를 곱해 임의의 기울기와 대칭 헤세 행렬을 지정할 수 있기 때문이다. 두 계수 행렬은 대칭이므로 반대칭 시험행렬과의 내적은 자동으로 0이다. 이로써 형식증명이 쓰는 전체 행렬에 대한 가정이 따른다. 약한 계수의 경우 같은 등식은 분포 의미로 읽고, 해당 미분이 함수로 표현될 때만 점별 드리프트라 부를 수 있다.

역으로 위 두 식을 대입하면 확률 유속의 i성분은 bᵢu−Σⱼ∂ⱼ(Dᵢⱼu)=Aᵢu−ΣⱼDᵢⱼ∂ⱼu다. 이 등식은 모든 밀도에 성립해 충분하다. 각 점에서 직교 대각화로 비음수 고윳값의 제곱근을 취하면 σ=√2 V가 항상 있다. 잡음의 직교 변환은 공분산을 바꾸지 않는다. 반대로 같은 공분산을 갖는 정사각 인자들은 행벡터의 그람 행렬이 같으므로 행공간의 등거리를 전체 공간에 연장하면 직교 변환으로 연결된다. 영공간이 있어도 성립한다. D=0인 점에서 잡음은 0이고, 음의 고윳값이 하나라도 있으면 실수 인자가 없다. 이 판정은 계수 대응 자체이며, 비정칙 계수에서 해의 존재나 경로별 유일성을 부가적으로 가정하지 않는다.

**모멘트와 경계.** (10)의 소멸 조건 아래 φ=xᵢ, xᵢxⱼ로 자른 시험함수의 극한을 취하면 평균 도함수는 E[b], 이차 모멘트 도함수는 E[Xbᵀ+bXᵀ+2D]다. 초기 점질량에서는 평균을 뺄 때 앞의 두 항이 상쇄되어 공분산 도함수가 2D가 된다. 유한 폭 밀도에서는 공분산 교차항이 남는다. 한 스텝의 잡음 공분산은 2D Δt이다. 원문의 단순 스텝과 보정 스텝이 모든 점에서 같은 드리프트를 갖는 필요충분조건은 div D=0이다. 예컨대 D=diag(1+y²,1+x²)는 위치에 따라 달라져도 이 조건을 만족한다.

(22)에서 b=1, x₁=−1이면 첫 대각 원소는 −1이다. (24)의 실수 제곱근은 b xᵢ⁷≥0인 영역에서만 가능하다. 해당 점의 분산은 2b xᵢ⁷이고 이동 보정은 7b xᵢ⁶이다. 양의 점에서 시작해도 비퇴화 가우스 한 스텝은 음의 좌표를 낼 수 있다. 부호가 바뀌는 곳을 통과하려면 별도의 경계 규칙이나 계수 변경이 필요하다.

(34)–(37)에서는 A=−∇v, D=(v−1)I이므로 보정 드리프트는 0이다. 그러나 유계 영역에서 질량 보존 경계는 n·(Au−D∇u)=0이다. 만약 영 노이만 조건을 ∂ₙu=0으로만 해석하면 −u∂ₙv가 남는다. 원문의 오른쪽 면 x₁=1/2에서 ∂ₙv=sin(1)/2≠0이다. 이 경우 정확한 무유속 보정은 ∂ₙ((v−1)u)=0이다. 경계에서 입자를 반사시키는 모델은 이 조건을 따로 포함해야 한다. 원문이 사용한 소프트웨어가 어느 경계 해석을 썼는지는 결론에 넣지 않는다.
