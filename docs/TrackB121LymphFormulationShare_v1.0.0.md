# 약물 제형에 따른 림프 흡수량과 상대 비율

`quantitative-structural-properties-dru-rmaceut4c01357` · 약물 제형에 따른 림프 흡수량과 상대 비율

[원논문](https://doi.org/10.1021/acs.molpharmaceut.4c01357) · [PMC XML](https://pmc-oa-opendata.s3.amazonaws.com/PMC12326358.1/PMC12326358.1.xml) · Eqs. (1)–(3), Tables 1–3, cannulated and intact animals · Europe PMC 인용 9회

## 원질문과 정량 범위

The effect of quantitative structural properties of drugs on the extent of lymphatic transport is not well understood.

투여량을 보정한 양의 기준 노출에서 절대 림프 흡수와 상대 비율의 변화 방향, 네 물질과 두 제형의 표 및 분자 구조의 영향을 구분한다.

- FAP=AUCent/AUCiv
- F=FAP+FAL (cannulated)
- F=AUCpo/AUCiv (intact)
- FRL=FAL/F

## 형식증명 (Lean 4)

절대 림프 흡수가 늘어도 상대 비율이 줄어드는 필요충분조건, 두 경계 및 개인 비율 평균과 전체 합의 비율이 다른 예를 증명했다.

## 수치·기호 검증 (SymPy)

네 물질과 두 제형의 표 2에서 흡수량과 상대 비율의 방향, 두 경로 합과 표시값 사이의 차이를 검산했다.

## 원문 대조 및 별도 수학 논증

네 물질 모두 유화 제형에서 절대 림프 흡수 평균은 크고 상대 림프 비율 평균은 작다. 이 두 방향은 산술적으로 양립한다. 개체별 비율 평균을 열 평균의 비로 검산하면 차이가 생긴다.

두 경로 기여를 림프 L과 문맥 P로 쓰면 총량이 양수일 때 L/(L+P)는 정의된다. 두 제형 a,b에서 상대 비율이 a에서 더 작을 필요충분조건은 LₐPᵦ<LᵦPₐ이다. 한 경로가 0일 때도 총량만 양수이면 적용된다. 두 경로가 모두 0이면 상대 비율은 정의되지 않는다.

표 2에서 유화 제형과 오일의 상대 림프 비율 평균 차이는 CBD −37, CBG −38, CBC −16, CBN −33%포인트다. 각 열 평균에서 계산한 비율도 같은 방향이지만 값은 다르다. 예컨대 (L,P)=(1,1),(1,7)의 개인 비율 평균은 5/16이고 합의 비는 1/5다. 이는 집단 요약의 차이이며 표의 유의성 표시나 식 (2)의 정상 동물 실험을 대체하지 않는다.

## 문제 분해 (로드맵)

네 물질의 구조 차이에서 독립적인 물성 효과를 추정하고 실제 흡수 변동을 설명하는 원자료 분석은 남는다.

원문 XML SHA-256 `9a9686e7990a03c670829e43f257687f075f1990ccb83ab4bf7f8888fd69be7b`
