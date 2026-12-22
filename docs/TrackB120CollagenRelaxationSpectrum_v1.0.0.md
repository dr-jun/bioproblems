# 종양 주위 콜라겐의 압축과 체액 이동

`compressive-remodeling-alters-fluid-4159801950268z` · 종양 주위 콜라겐의 압축과 체액 이동

[원논문](https://doi.org/10.1038/s41598-019-50268-z) · [PMC XML](https://pmc-oa-opendata.s3.amazonaws.com/PMC6868165.1/PMC6868165.1.xml) · Eqs. (1)–(6), relaxation spectrum, Yeoh model and fluid transport · Europe PMC 인용 51회

## 원질문과 정량 범위

The relationship between interstitial fluid pressurization and ECM remodeling in vascularized tumors is well characterized, while earlier biomechanical changes occurring during avascular tumor growth within the peri-tumoral ECM remain poorly understood.

양의 완화시간과 비음수 스펙트럼에서 계단 압축 뒤의 응력 감소, 관측 시점과 계수 식별, 초기 종양의 조직 변형 해석을 검토한다.

- σ(t)=σe+∫H(τ)exp(−t/τ)d ln τ
- W=c₁(Ic−3)+c₂(Ic−3)²+c₃(Ic−3)³

## 형식증명 (Lean 4)

두 완화 성분의 시간별 감소와 모멘트 차이의 항등식, 단일 완화시간과 두 완화시간이 구별되는 조건 및 두 관측만으로 실패하는 예를 증명했다.

## 수치·기호 검증 (SymPy)

변형 에너지의 미분, 양의 완화시간으로 구성되는 두 스펙트럼의 차이, 최대 네 시차까지 구별되지 않는 유리수 예를 검산했다.

## 원문 대조 및 별도 수학 논증

초기값과 한 시점의 응력이 같아도 다음 시점의 응력은 다를 수 있다. 완화 모형의 일반 식별 한계이며 원문에서 계산한 특정 적합이 틀렸다는 뜻은 아니다.

평형 응력을 빼고 양의 초기 초과응력으로 나누자. 비음수 유한 완화 스펙트럼과 고정 간격 Δ>0에서 정규화 응력은 mᵢ=E[Xⁱ], X=exp(−Δ/τ)다. m₂−m₁²는 분산이며 0일 때에만 거의 모든 완화시간이 같다. X=1/2인 단일 성분과 1/4,3/4인 같은 가중치의 두 성분은 처음 두 시점에서 같지만 세 번째 값은 1/4와 5/16이다.

일반적으로 j=0,…,n+1에 대해 Xⱼ=(j+1)/(n+3)을 놓고 이항계수를 짝수와 홀수로 나눠 각각 2ⁿ으로 나누면 두 확률분포가 된다. n차 이하 다항식의 n+1차 유한차분이 0이므로 m₀부터 mₙ까지 일치하고 다음 값은 다르다. 모든 Xⱼ가 0과 1 사이여서 τⱼ=−Δ/log Xⱼ가 양수다. 점질량을 포함하는 완화 스펙트럼에서의 결과다. 제한된 유한요소 계수나 실험 영상까지 포함한 역문제에는 별도 정보가 더 있다.

## 문제 분해 (로드맵)

압축과 실제 세포 주위 액체 이동 및 비가역적 섬유 재배열의 인과 기여를 분리하는 연성 모형은 남는다.

원문 XML SHA-256 `989c90c890c62c8d948ffa4b092c43da3a8932784644d402fb096b443d653fa6`
