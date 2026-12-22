# 대장 약물 용출 모형에서 영상 변동과 유속의 차이

`luminal-fluid-motion-inside-eutics13101545` · 대장 약물 용출 모형에서 영상 변동과 유속의 차이

[원논문](https://doi.org/10.3390/pharmaceutics13101545) · [PMC XML](https://pmc-oa-opendata.s3.amazonaws.com/PMC8538555.1/PMC8538555.1.xml) · MRI Eqs. (1)–(2), Table 2, 100 frames · Europe PMC 인용 6회

## 원질문과 정량 범위

Knowledge of luminal flow inside the human colon remains elusive, despite its importance for the design of new colon-targeted drug delivery systems and physiologically relevant in silico models of dissolution mechanics within the colon.

양의 평균 신호와 시간 간격에서 영상 변동계수와 유속의 관계, 두 파동 속도·두 부피·두 점도의 차이 및 실제 장내 운동을 구분한다.

- CoV=100 STDEVR/MIR
- ux=Δx/Δt

## 형식증명 (Lean 4)

영상 이득과 바탕 신호의 서로 다른 효과, 변위 방향 반전, 표 2에서 부피 효과의 부호가 바뀌는 조건을 증명했다.

## 수치·기호 검증 (SymPy)

여덟 값을 유리수로 대조하고 파동 속도·점도·부피별 짝 비교 및 순서가 반대인 100프레임의 평균과 분산을 검산했다.

## 원문 대조 및 별도 수학 논증

빠른 파동의 변동계수는 네 조건 모두 크다. 부피를 늘리면 빠른 저점도 조건만 37.29%에서 37.42%로 증가하며 나머지는 감소한다. 부피의 일률적 감소 효과를 가정할 수 없다.

평균과 표준편차가 모두 이득 g>0배가 되면 CoV는 보존된다. 표준편차가 양수일 때 일정한 양의 배경을 더하면 평균만 증가해 CoV는 줄어든다. 평균이 0이면 정의되지 않는다. 영상을 시간 역순으로 두면 복셀별 평균과 표준편차는 바뀌지 않는다. 그러나 태그의 시작과 끝을 바꾸면 같은 양의 시간 간격에서 식 (2)의 속도는 부호가 반대다. 따라서 CoV로 속도의 방향을 복원할 수 없다.

표 2의 속도 변화에 따른 네 증가량은 각각 5.13, 7.19, 5.83, 6.30%포인트다. 각 속도와 용량을 고정한 네 비교 모두 점도가 높은 경우 CoV가 작다. 이는 표의 기술통계 비교이며 유의성이나 사람에서 동일한 효과를 증명하지 않는다.

## 문제 분해 (로드맵)

실제 상행결장 안의 공간별 순수송, 약물 용출과의 정량적 연결, 관측 오차의 추정은 남는다.

원문 XML SHA-256 `195e64894d8cec746e179559a1e4660c405c56307309b41240049b8529a596c0`
