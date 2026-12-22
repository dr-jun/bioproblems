# 대장암과 기질세포 사이 대사 흐름의 식별

`elucidating-tumor-stromal-metabolic-ymben202111006` · 대장암과 기질세포 사이 대사 흐름의 식별

[원논문](https://doi.org/10.1016/j.ymben.2021.11.006) · [PMC XML](https://pmc-oa-opendata.s3.amazonaws.com/PMC8818109.1/PMC8818109.1.xml) · Eqs. (1)–(4), upFBA and gene deletion analysis · Europe PMC 인용 19회

## 원질문과 정량 범위

Tumor-stromal metabolic crosstalk in the tumor microenvironment promotes CRC development and progression, but exactly how stromal cells, in particular cancer-associated fibroblasts (CAFs), affect the metabolism of tumor cells remains unknown.

0시간과 24시간의 일곱 대사물질 비율과 초기 농도 범위, 고정 수송, 절댓값 합 최소화에서 유일한 대사 흐름과 유전자 결손 효과를 검토한다.

- Bij=cij(Si,24/Si,0−1)
- bj=(B₁ⱼ,…,B₇ⱼ,0,…,0)ᵀ
- min ‖v‖₁

## 형식증명 (Lean 4)

신호의 배율과 대사물질 변화량, 시간 단위 환산 및 절댓값 합을 최소화해도 같은 관측을 만족하는 최적 경로가 연속적으로 남는 예를 증명했다.

## 수치·기호 검증 (SymPy)

신호 단위의 불변성, 시간 환산, 관측행렬의 영공간과 최솟값 하한을 달성하는 서로 다른 세 흐름을 검산했다.

## 원문 대조 및 별도 수학 논증

식 (2)는 24시간 누적 농도 차이다. 시간당 흐름과 직접 비교하려면 24로 나누거나 흐름을 적분해야 한다. 세포 부피를 적은 μM³는 농도 단위의 세제곱이라서 μm³로 읽어야 한다.

초기 신호 S₀>0에서 c+B=cS₂₄/S₀이다. 두 신호에 같은 양의 수를 곱해도 B는 불변이나 c의 범위는 그대로 불확실성으로 남는다. 식 (1)의 엄격한 하한·상한은 변화율이 양수일 때 그대로, 음수일 때 순서를 바꿔 곱한다. 변화가 없으면 B=0이다. 농도 차이 24 mM은 24시간 동안 일정한 속도 1 mM/h에 해당한다. 1000 μm³는 10⁻¹² L이다. 구현이 내부에서 이미 단위 환산을 했는지는 이 수식만으로 확인되지 않는다.

두 반응이 하나의 합으로 관측되는 축약 예 x+y=1, z=2에서는 |x|+|y|+|z|≥3이고 0≤x≤1, y=1−x이면 모두 최적이다. 고정된 수송 z도 이 모호성을 해소하지 않는다. x=0으로 두면 y=1이 강제된다. 일반 망에서 각 반응 최솟값과 최댓값을 절댓값 합 최적 초평면 위에서 다시 구하면 두 값의 일치 여부가 그 반응의 식별 기준이다. 이 예는 논문에 사용된 실제 행렬의 영공간이라고 주장하지 않는다.

## 문제 분해 (로드맵)

실제 대장암 대사망의 최적해 전체에서 유지되는 반응 방향, 기질세포의 효과 및 개별 유전자 결손 결과는 남는다.

원문 XML SHA-256 `d279369959249b02bbdc5ee3ddcd8aa205521b0ff696901c56696e8e7458e5a4`
