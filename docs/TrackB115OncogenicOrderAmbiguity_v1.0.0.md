# 암 돌연변이 두 개의 발생 순서 추론

`defining-order-timing-mutations-during-fgene201500309` · 암 돌연변이 두 개의 발생 순서 추론

[원논문](https://doi.org/10.3389/fgene.2015.00309) · [PMC XML](https://pmc-oa-opendata.s3.amazonaws.com/PMC4602157.1/PMC4602157.1.xml) · TO-DAG algorithm, steps 2–5 and Fig. S10 · NIH iCite 인용 9회

## 원질문과 정량 범위

However, the order in which mutations occur is an open question and the inference of the temporal ordering at the gene level could potentially impact on patient treatment.

횡단면 공동확률, 방향 가중치, 선행조건별 확률과 대기시간에서 순서를 식별할 수 있는지 검토한다. 확률 0과 동률을 포함한다.

- w(i,j)=pij/[pi(pi+pj)]
- p(j given i)=pij/pi
- λ=p(i given j)

## 형식증명 (Lean 4)

공동확률이 양수일 때 방향 선택과 주변 빈도의 역순이 동치임을 증명했다. 동일한 관측의 다른 순서와 결합·조건부 확률 혼동에 대한 반례 및 보정식을 제시했다.

## 수치·기호 검증 (SymPy)

네 범주 질량, 양방향 가중치 차, 신뢰구간 다항식, 지수 대기시간의 정규화·평균·무기억성을 검산했다.

## 원문 대조 및 별도 수학 논증

TO-DAG의 두 사건 방향은 드문 쪽에서 흔한 쪽으로 정해진다. 4단계에서 공동확률을 조건부 확률로 쓰면 선행 사건 확률로 나눈 값과 달라진다.

주변 확률 p,q와 공동확률 j가 양수일 때 가중치 차의 부호는 q−p의 부호다. p=q이면 동률, j=0이면 연결 없음, 해당 주변 확률이 0이면 조건부 확률이 정의되지 않는다. p=1/2, q=3/8, j=1/4이면 두 사건 모두 발생한 1/4을 어느 순서로 나누든 관측 표가 같다. 첫 사건을 조건으로 한 둘째 사건 확률은 1/2이다.

3단계에서 분산 p(1−p)/n을 사용한다면 관측비 y의 점수 부등식은 (y−p)²≤z²p(1−p)/n이다. 본문의 (y−p)²≤z는 n에 의존하지 않는다. 특히 p를 두 주변 확률의 합으로 정의하면 1을 넘을 수 있어 이항 모형 자체를 자동 적용할 수도 없다. 대기시간의 지수분포는 고정 경로와 고정률에서 무기억이다. 이것만으로 이력이 다른 전체 경로가 무기억이라는 결론은 나오지 않는다.

## 문제 분해 (로드맵)

실제 종양에서의 시간 순서와 대기시간은 횡단면 관측만으로 분리되지 않는다. 논문 코호트의 경로별 판정과 시간 자료의 일치 검증은 남는다.

원문 XML SHA-256 `a8d5f1e2c3eb4dd2799c832e0b46f04627b3a6924d9f138f9e06d49538370403`
