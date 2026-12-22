# 납과 칼슘의 체내 경쟁 흡수와 평형 분기

`pharmacokinetic-lead-absorption-calcium-comp-41598019506547` · 납과 칼슘의 체내 경쟁 흡수와 평형 분기

[원논문](https://doi.org/10.1038/s41598-019-50654-7) · [PMC XML](https://pmc-oa-opendata.s3.amazonaws.com/PMC6775169.1/PMC6775169.1.xml) · Model, five compartment balances and selectivity ξ, Results Figs. 4–7 · NIH iCite 인용 94회

## 원질문과 정량 범위

We use traditional phase space methods, parameter sensitivity analysis and bifurcation theory to study the transitions in the system's behavior in response to various physiological parameters.

양의 섭취량과 양의 전달률에서 전신의 물질수지와 선택성에 따른 평형 개수 변화를 구하고, 원래의 다섯 구획 동역학에서 각 평형의 안정성 및 매개변수 민감도까지 점검한다.

- N(x)=1/(1+exp(−b(x−θ)))
- ξ=1−B exp(−s BPb)
- ϕ=exp(−k KPb)

## 형식증명 (Lean 4)

선택성이 증가한다는 보정 정리와 감소 서술의 반례, 조성 평형식의 필요충분조건, 접힘을 판별하는 이차식의 완전제곱형을 증명했다. 고정 총량 단면에서는 중간값 정리로 서로 다른 세 해를 구성했다.

## 수치·기호 검증 (SymPy)

조성식에 역대입하고 도함수와 꼭짓점, 신장 배설 계수의 방향을 검산했다. 네 지점에서 잔차 부호가 교대로 바뀐다.

## 원문 대조 및 별도 수학 논증

원문의 ξ 설명 첫 문장의 ‘감소’는 뒤 문장 및 수식과 모순된다. B,s가 양수면 증가한다. 신장의 ϕ는 감소한다. 신장 유입 칼슘 항의 인수 표기에는 T가 남지만 우변은 S를 쓴다.

모든 내부 전달은 다섯 구획의 수지를 합하면 정확히 소거된다. 양의 정상상태에서는 유입과 배설의 조성비가 같아 신장의 납 대 칼슘 비가 p:c다. 신장에서 돌아오는 양과 배설량의 조성이 같으므로 신장 수지를 다시 쓰면 혈액의 비도 p:c다. 조직과 뼈도 유출입 균형에 의해 같은 비를 갖는다. 혈액·신장 총량을 S,K, r=p/(p+c)라 두면 A_SK N(S)=(A_KS+A_KE ϕ(rK))N(K)와 A_ES N(p+c)(1−N_{a,τ}((1−r)S))=A_KE ϕ(rK)N(K)를 동시에 만족해야 한다.

선택적 구획의 총량 U는 A_BS N(U)=A_SB N(S)로 결정된다. 역함수에 넣는 값이 N(0)과 1 사이여야 유한한 양의 U가 있다. 이때 납 비율 z와 a=sU에 대해 B=G(z)=exp(az)p(1−z)/(p+(c−p)z)다. 0<B<1이면 G(0)=1, G(1)=0이며 양 끝은 해가 아니다. B=1에는 z=0이 추가되고 B=0에는 z=1만 남는다.

G′의 부호는 a h(z)−c의 부호이며 h=(1−z)(p+(c−p)z)다. c≤2p면 h가 감소해 내부 극솟값과 극댓값이 연달아 생기지 않는다. c>2p면 h의 최댓값은 c²/(4(c−p))다. p<c/a<max h에서만 두 번 꺾인다. 극소와 극대 사이의 B에 세 해, 두 극값과 같은 B에 두 해, 나머지에 한 해다(0<B<1). 꼭짓점에서 접하면 부호 전환이 없다. p=1,c=10,a=5,B=0.8이면 세 해는 각각 (0,1/5), (1/5,3/5), (3/5,1)에 위치한다. 이 단면 계산에 전신 안정성은 포함되지 않는다.

## 문제 분해 (로드맵)

각 섭취량에서 전신 평형의 존재와 개수, 전체 야코비안의 안정성 및 나이·신장 민감도에 대한 원문 분기곡선은 미해결이다.

원문 XML SHA-256 `54f8101868e912ab88abea44da62d3df347c682448b32e984b556e755921d259`
