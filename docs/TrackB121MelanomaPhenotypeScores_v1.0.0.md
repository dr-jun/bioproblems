# 흑색종의 증식형과 침윤형 전환 점수

`dynamical-modelling-proliferative-inva-20230109523355` · 흑색종의 증식형과 침윤형 전환 점수

[원논문](https://doi.org/10.1101/2023.01.09.523355) · [PMC XML](https://www.ebi.ac.uk/europepmc/webservices/rest/PMC10312429/fullTextXML) · Preprint Methods, shifted Hill functions, RACIPE parameter ranges and z-scores · NIH iCite 인용 4회

## 원질문과 정량 범위

Diverse mechanisms have been individually reported to shape extensive intra- and inter-tumoral phenotypic heterogeneity, such as IFNγ signaling and proliferative to invasive transition, but how their crosstalk impacts tumor progression remains largely elusive.

양의 생성·분해율과 문턱을 갖는 모형에서 활성과 억제, 조절 배율의 정규화, 표준화 유전자 점수와 표현형 전환을 검토한다.

- Hs=(Kⁿ+λBⁿ)/(Kⁿ+Bⁿ)
- dA/dt=G−kA
- Zi=(Xi−Xm)/Xstd

## 형식증명 (Lean 4)

이동 힐 함수에서 조절 부호와 문턱의 역할, 활성 인자를 배율로 나눈 식의 변환, 표준점수의 양의 단위 변환 불변성을 증명했다.

## 수치·기호 검증 (SymPy)

힐 함수의 도함수와 기저값, 문턱, 입력과 문턱의 공통 배율, 외부 조절이 없는 평형 및 점수 불변성을 검산했다.

## 원문 대조 및 별도 수학 논증

활성 항은 최대 배율로 나눈 값이다. 분모를 빼면 생성률의 척도가 변한다. 표준화 점수에는 유전자별 양의 단위 변환 정보가 남지 않는다.

PMC에 보관된 사전 공개본의 Methods가 분석 대상이다. a=Kⁿ>0, x=Bⁿ≥0이면 H=(a+λx)/(a+x)다. 두 입력의 함수 차이에 양의 두 분모를 곱하면 a(λ−1)(y−x)가 된다. λ=1이면 모든 곳에서 1이고 λ>1이면 증가, λ<1이면 감소한다. 양의 문턱 B=K에서는 (1+λ)/2이다. 정규화한 H/λ는 입력과 문턱 항을 교환하고 배율을 역수로 둔 식이다. λ=0에서 이 정규화는 정의되지 않는다.

평균과 표준편차도 함께 바꾸고 표준편차가 양수일 때 (X−m)/s는 X를 aX+b로 바꾸어도 a>0에서 보존된다. 상수 유전자는 표준화가 불가능하다. 침윤 점수와 증식 점수의 차이가 같아도 개별 발현량이 유일하지 않다. 원문에서 서로 다른 유전자 집합으로 산출한 점수는 구별해야 한다.

## 문제 분해 (로드맵)

전체 조절망에서 공존 평형과 그 안정성, 세포주별 전환 및 실측 신호와의 인과 관계는 남는다.

원문 XML SHA-256 `e201323607fda19e4f934265732b418e3ec56adaa90526558600e7e926df675e`
