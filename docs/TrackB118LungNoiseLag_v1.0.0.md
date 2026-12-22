# 폐암 돌연변이 시계열의 잡음과 상관행렬

`degboe-discrete-time-evolution-gene-jjbi2022104197` · 폐암 돌연변이 시계열의 잡음과 상관행렬

[원논문](https://doi.org/10.1016/j.jbi.2022.104197) · [PMC XML](https://pmc-oa-opendata.s3.amazonaws.com/PMC9809132.1/PMC9809132.1.xml) · DEGBOE Eqs. (1)–(10), H=0.5, 0.7, 0.9 and lung cancer mutation series · Europe PMC 인용 3회

## 원질문과 정량 범위

However, understanding the stochastic process by which mutations arise across the genome is an important open problem of this nature in biology due to modeling discrete variate time-series is the most challenging, and, as yet, least well-developed of all areas of research in time-series.

허스트 지수 0<H<1의 증분 공분산과 시간 색인, 공분산 전파와 베이즈 갱신, 실제 폐암 변이 자료의 확률 모형을 점검한다.

- ρ(k)=(abs(k+1)^(2H)−2 abs(k)^(2H)+abs(k−1)^(2H))/2
- Cx=ΘCuΘᵀ

## 형식증명 (Lean 4)

백색잡음의 시차 0과 양의 시차를 구분하고 식 (7)의 대각 반례와 두 시점 이차형식의 비음성, 올바른 베이즈 갱신식과 자료를 두 번 반영한 반례를 증명했다.

## 수치·기호 검증 (SymPy)

세 허스트 지수에서 대칭성, 시차 0 및 네 증분의 합 분산, 백색잡음의 공분산 전파와 사후확률을 검산했다.

## 원문 대조 및 별도 수학 논증

식 (5)의 마지막 항은 시차 k−1로 읽어야 한다. 식 (7)은 ρ(1)부터 시작해 H=0.5에서 단위행렬이 영행렬이 된다. 식 (10) 우변의 사전분포도 같은 관측에 이미 조건화돼 있다.

식 (5) 다음 문장에 주어진 차분식을 기준으로 Rᵢⱼ=ρ(i−j)로 보정한다. ρ(0)=1이며 H=1/2면 모든 정수 비영 시차에서 0이다. 정규화된 증분을 더한 분산은 이차차분이 소거되어 n^(2H)이다. 원문대로 모든 시차를 한 칸 옮기면 백색잡음에서 합 분산이 0이 된다. 분산이 양수인 혁신 과정을 충족하지 못한다.

관측 전 밀도 π와 우도 L에서 사후밀도는 Lπ를 적분으로 정규화한다. 두 상태의 사전확률 1/4,3/4와 관측 우도 2/3,1/3을 쓰면 첫 상태 사후확률은 2/5이다. 이 값을 다시 사전으로 쓰면 4/7이다. 과거 자료에 조건화한 예측분포를 사용할 수 있으나 같은 새 관측의 중복 사용은 정당화되지 않는다.

## 문제 분해 (로드맵)

전체 시변 모형의 추정 가능성, 실제 폐암 자료의 변이 순서 및 변분 추론의 불확실성 평가는 남는다.

원문 XML SHA-256 `45b854d7869e459401e4bf0b5800fbbb6873171651c3a4cfd8b347bf130cc04e`
