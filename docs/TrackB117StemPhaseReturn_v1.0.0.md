# 줄기세포 유래 심근세포의 박동 동기화

`phase-resetting-human-stem-cell-nalpcbi1013935` · 줄기세포 유래 심근세포의 박동 동기화

[원논문](https://doi.org/10.1371/journal.pcbi.1013935) · [PMC XML](https://pmc-oa-opendata.s3.amazonaws.com/PMC12900431.1/PMC12900431.1.xml) · Eqs. 1–2 and Fig. 5A–B, piecewise linear phase response · NIH iCite 인용 1회

## 원질문과 정량 범위

Periodic stimulation of these patient-based models and the computational model of human iPSC-CM reveal similar bifurcation patterns and entrainment zones.

위상을 1로 나눈 나머지로 표현한 자극 사상의 잠김 구역, 경계에서의 불연속과 주기, 이온 전류 모형과의 대응을 검토한다.

- φ′=(φ+τ−g(φ)) mod 1
- g(φ)=1 for φ<φr, φ otherwise

## 형식증명 (Lean 4)

불연속점 미만에서는 원 위의 회전, 이상에서는 초기 위상과 무관한 재설정이 된다. 경계 등호를 포함한 한 박자 고정과 세 자극 주기를 증명했다.

## 수치·기호 검증 (SymPy)

유리 주기비 여섯 조합에서 한 바퀴 안의 최초 도달 시점과 재설정 구간을 만나지 않는 사례를 계산했다.

## 원문 대조 및 별도 수학 논증

그림 5A의 주기 표시는 절단 기준을 사용한다. 5보다 긴 주기와 진정한 비주기 운동은 한 표지만으로 구별할 수 없다.

r=φr, h=τ의 소수부라 놓자. 재설정 직후 위상은 h다. j≥1 중 jh의 소수부가 r 이상인 최초의 j가 있으면 그때까지 회전하다가 다음 자극에서 h로 돌아온다. 앞서 같은 점이 반복되면 첫 도달이 불가능하므로 그 j가 최소 주기다. r을 낮추면 이 첫 도달 시점은 늦어지지 않는다. h=1/4일 때 r=3/4이면 세 자극, r=1/4이면 한 자극이다.

h가 기약분수 a/b이면 b개 격자점의 최댓값은 (b−1)/b여서 r이 이보다 크면 재설정 직후의 궤적은 계속 회전한다. h가 무리수이고 r<1이면 회전의 조밀성으로 결국 재설정된다. r=1이면 재설정 구간이 비고 r=0이면 모든 위상에서 재설정된다. 이 결론은 해당 구간 선형 근사에 한정된다.

## 문제 분해 (로드맵)

환자별 전도 지연이 있는 식 (2)와 이온 전류 모형의 전체 잠김 영역 및 두 모형이 일치하는 정량 범위가 남는다.

원문 XML SHA-256 `1152cf70e2445a1085c0dcf5a99ce673336986edc12b07001999f88ab27d2162`
