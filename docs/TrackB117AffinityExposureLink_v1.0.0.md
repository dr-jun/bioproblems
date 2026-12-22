# 두 약물군의 결합 자유에너지와 상호작용 예측

`prediction-drug-drug-interactions-40268019002823` · 두 약물군의 결합 자유에너지와 상호작용 예측

[원논문](https://doi.org/10.1007/s40268-019-00282-3) · [PMC XML](https://pmc-oa-opendata.s3.amazonaws.com/PMC6738369.1/PMC6738369.1.xml) · Methods Eqs. 1–3, Table 2 and Sensitivity Analysis for Ki · NIH iCite 인용 18회

## 원질문과 정량 범위

However, much remains unknown concerning the interactions between these two drug classes.

양의 결합·해리율의 열역학 관계, 자유에너지 추정 오차가 억제 상수에 미치는 영향 및 생리 기반 노출량 예측의 식별 한계를 검토한다.

- ΔG°=−RT log(kf/kr)
- Ki=[E][I]/[EI]=kr/kf

## 형식증명 (Lean 4)

양의 결합·해리 속도에서 자유에너지와 억제 상수의 역변환, 오차의 지수 배율과 순서 보존, 같은 평형 상수가 다른 결합 시간을 허용함을 증명했다.

## 수치·기호 검증 (SymPy)

평형 점유율, 공통 배율 소거, 에너지 오차에 대한 억제 상수의 민감도를 검산했다.

## 원문 대조 및 별도 수학 논증

식 (2)와 (3)은 표준상태를 일관되게 적용하면 부호가 일치한다. 결합 점수와 측정된 표준 자유에너지 사이의 보정은 별개다.

단위 표준농도로 무차원화한 Ki는 exp(ΔG°/(RT))다. 오차 h는 억제 상수에 exp(h/(RT))를 곱한다. 동일 배율로 두 속도를 바꿔도 평형은 같고 완화 시간은 달라진다. 단순 가역 결합에서 자유 리간드가 일정할 때 완화율은 kf[I]+kr다. 따라서 평형 자유에너지만으로 시간에 따른 상호작용과 전신 노출을 결정할 수 없다.

## 문제 분해 (로드맵)

예측된 억제 상수와 실제 결합 자료의 일치 여부, 전체 약동학 모형에서 각 약물 조합의 노출 변화에 대한 외부 검증이 남는다.

원문 XML SHA-256 `7deee91202fc7d47ae71c69830aa727f5d23e7fbf4dcff396771e2e938b363d8`
