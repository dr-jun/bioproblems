# 대장암 진단 연령 곡선과 자가촉매 가설

`autocatalytic-tissue-polymerization-re-ancers12020460` · 대장암 진단 연령 곡선과 자가촉매 가설

[원논문](https://doi.org/10.3390/cancers12020460) · [PMC XML](https://pmc-oa-opendata.s3.amazonaws.com/PMC7072410.1/PMC7072410.1.xml) · Methods logistic function, Table 1 and Figs. 1–6 · Europe PMC 인용 5회

## 원질문과 정량 범위

We conjecture that colonic epithelium normally functions as a polymer of cells which dynamically maintains itself in a steady state through an autocatalytic polymerization mechanism.

최댓값 1인 진단 연령 곡선의 증가·감소와 특이점, 네 집단의 변곡점, 그 곡선으로 정상 상피의 자가촉매 중합 및 정상상태를 식별할 수 있는지 검토한다.

- y(t)=1/(1+α exp(−kt))

## 형식증명 (Lean 4)

원문 곡선의 미분식과 같은 곡선을 만드는 외부 시간 의존 모형을 증명했다. 중간점의 필요충분조건과 표 1의 68세 반례, α를 무제한 허용할 때의 상수·분모 0 예도 증명했다.

## 수치·기호 검증 (SymPy)

곡률의 부호 변화 및 네 집단의 중간점을 독립 계산하고 역대입했다. 표에 인쇄된 계수 기준으로 16.84, 33.27, 61.83, 73.75세다.

## 원문 대조 및 별도 수학 논증

표 1의 산발성 대장암 α=3335, k=0.11을 그대로 쓰면 변곡점은 68세가 아닌 약 73.75세다. 원자료 또는 미반올림 계수의 오류 여부는 확정할 수 없다.

α>0이면 0<y<1이며 y′=ky(1−y), y″=k²y(1−y)(1−2y)다. k≠0이면 유일한 변곡점은 log(α)/k다. 음의 k에서는 감소하고 k=0이면 상수다. 관측 연령을 t≥0으로 제한하면 음수인 변곡점은 구간 밖이다. α=0도 상수이고 α<0이면 실수축에 극점이 생길 수 있다.

k>0일 때 아직 진단받지 않은 사람에게만 작용하는 연령별 위험률 λ(t)=k/(1+α exp(−kt))를 미리 고정하자. y′=λ(t)(1−y)와 같은 초깃값이면 같은 곡선이다. 이 생성법에는 세포 사이 양의 되먹임이 없다. 원문도 적합도만으로 기전을 확정하지 않았다. 서로 다른 집단의 누적 연령 차이를 개인별 진행 기간으로 간주할 근거도 없다.

## 문제 분해 (로드맵)

진단 연령만으로 정상 상피가 실제로 자가촉매 중합을 통해 정상상태를 유지한다는 저자의 추측을 판정할 수 없다. 조직 내 세포 과정의 입증이 남는다.

원문 XML SHA-256 `5fde2ccd1100328fe4765183f2db7f408678f747fbd1663ff3d561f1ed9a8d89`
