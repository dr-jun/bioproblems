# 이중항체의 결합과 해리 속도

`kinetic-ternary-binary-binding-modes-86220222149053` · 이중항체의 결합과 해리 속도

[원논문](https://doi.org/10.1080/19420862.2022.2149053) · [PMC XML](https://pmc-oa-opendata.s3.amazonaws.com/PMC9724730.1/PMC9724730.1.xml) · Data analysis, mono- and bi-exponential fits, Figs. 3–5 · NIH iCite 인용 17회

## 원질문과 정량 범위

How association and dissociation processes work cooperatively, and how they influence the avidity of the ternary complex, is still poorly understood.

두 결합 부위의 결합·해리 및 삼중 복합체의 유효 결합력, 해리 속도가 같거나 진폭이 0인 경계와 농도 효과까지 비교한다.

- y=Aₛexp(−kₛt)+A𝒻exp(−k𝒻t)
- Kd=koff/kon
- t½=log(2)/koff

## 형식증명 (Lean 4)

두 해리 속도 사이의 유효 속도, 곡률 항등식, 단일 속도로 퇴화하는 조건과 성분 진폭 복원식을 증명했다.

## 수치·기호 검증 (SymPy)

표의 결합·해리율에서 이원 및 삼원 결합상수와 반감기 식을 대조하고 신호 적분, 분리 행렬식과 순간 해리율을 검산했다.

## 원문 대조 및 별도 수학 논증

표의 이원 결합 속도로 계산한 FIX와 FX의 해리상수 비는 약 99.2다. 양의 두 진폭과 서로 다른 해리율이 있으면 유효 해리율은 시간에 따라 작아진다.

어느 시점의 두 잔존 신호를 a,b, 해리율을 r<s로 쓰면 −y′/y=(ar+bs)/(a+b)다. 도함수는 −ab(r−s)²/(a+b)²이다. 진폭 하나가 0이거나 r=s이면 단일 지수로 퇴화한다. 신호가 0일 때 비율은 정의되지 않는다. 두 속도를 아는 경우 y와 −y′에서 진폭을 역산할 수 있다. 양의 두 진폭에서 속도까지 모르면 일정 간격의 네 관측으로 지수 두 개의 합과 곱을 선형 복원할 수 있다. 계수행렬의 행렬식은 부호를 제외하고 ab(exp(−rΔ)−exp(−sΔ))²이다.

표의 이원 결합상수는 각 koff/kon으로 환산했다. 논의의 결합 5배와 안정성 20배는 대략적인 표현이며 표의 중심값에서 각각 약 3.65배와 27.21배다. 저속 성분 0.0373 s⁻¹의 단순 반감기는 약 18.58초다. 집계 방식이 제시되지 않은 차이를 오식으로 단정하지 않았다.

## 문제 분해 (로드맵)

농도별 진폭이 정해지는 기전과 두 결합 경로의 협동성 전체를 확정하려면 결합 단계의 독립적인 정보가 필요하다.

원문 XML SHA-256 `ebde741cc175937009c5bf00f2ea0e679f9da66ea4598d929b65d02edfca3e4d`
