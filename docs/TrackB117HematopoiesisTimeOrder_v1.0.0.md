# 평생 조혈 줄기세포의 계통별 변화 시점

`dynamics-hematopoiesis-over-lifespan-41592024024950` · 평생 조혈 줄기세포의 계통별 변화 시점

[원논문](https://doi.org/10.1038/s41592-024-02495-0) · [PMC XML](https://pmc-oa-opendata.s3.amazonaws.com/PMC11908799.1/PMC11908799.1.xml) · Methods, StatOT and lineage-marking gene heat maps, consistent and variable genes · NIH iCite 인용 37회

## 원질문과 정량 범위

However, how the properties of hematopoietic stem and progenitor cells change over the human lifespan remains unclear.

비용 평균을 정규화에 쓴 계통 할당과 유전자별 시간 점수의 가정, 연령별 계통 전환 및 조혈 전구세포의 변화 추론을 검토한다.

- ε=mean(C)
- Tg=Σt t cg,t

## 형식증명 (Lean 4)

두 연령 사이의 시간 점수가 구간에 속할 조건과 가중치 재분배 효과, 같은 평균 시점을 주는 서로 다른 분포를 증명했다. 비용과 정규화 계수의 동시 배율 변경도 확인했다.

## 수치·기호 검증 (SymPy)

가중 평균의 시간축 이동, 공통 배율 보존, 부호 있는 점수의 구간 이탈과 지수형 수송 가중치의 불변성을 검산했다.

## 원문 대조 및 별도 수학 논증

표지 유전자의 시간 점수를 평균 시점으로 해석하려면 가중치가 음이 아니고 합이 1이어야 한다. 정규화 방식이 충족하는지는 공개 식만으로 확정할 수 없다.

합이 1인 비음수 가중치에서는 가장 이른 시점과 늦은 시점 사이에 평균이 있다. 한 시점 a에서 b로 질량 z를 옮기면 차이는 z(b−a)다. 양 끝에 절반씩 있는 분포와 중간에만 있는 분포는 같은 값을 준다. 반대로 시점 0과 1에 −1, 2를 부여하면 합이 1이어도 값은 2다. 이는 허용 조건 검사용 예이며 논문 데이터에 음수 가중치가 실제 사용됐다는 주장은 아니다.

수송 비용 C의 평균을 ε로 선택하면 C와 ε가 같은 양의 배율로 변할 때 exp(−C/ε)가 보존된다. ε=0은 이 표현에서 제외한다. 이것만으로 각 연령에 할당한 계통별 종착 질량이나 성장률 가정을 식별할 수 없다.

## 문제 분해 (로드맵)

연령대별 원행렬의 가중치 정규화, 실제 조혈 계통 배분과 개인 내 시간 변화의 구분이 남는다.

원문 XML SHA-256 `ece35ab2b2686ed9b5ae9bd52baf09259e168872de9f4323b3a7f58dbb8ed66c`
