# 방사선 뒤 폐 기능 단위의 생존과 섬유화

`agent-based-model-radiation-0ijms232213920` · 방사선 뒤 폐 기능 단위의 생존과 섬유화

[원논문](https://doi.org/10.3390/ijms232213920) · [PMC XML](https://pmc-oa-opendata.s3.amazonaws.com/PMC9693125.1/PMC9693125.1.xml) · Eqs. (1)–(6), type II epithelial cells and functional subunits · Europe PMC 인용 15회

## 원질문과 정량 범위

Unresolved inflammation stimulates mesenchymal cells' proliferation and extracellular matrix (ECM) secretion, which irreversibly stiffens the alveolar walls and leads to respiratory failure.

비음수 선량과 손상 계수, 양의 정수 세포 수에서 기능 단위 생존확률의 독립 가정과 가능한 범위, 기질 증가 반응과 폐 섬유화의 연결을 검토한다.

- S=exp(−αD−βD²)
- Psurv=1−(1−S)^N
- ΔECM=ΔECMmax/(1+exp(4γ(1−D/D₅₀)))

## 형식증명 (Lean 4)

기능 단위의 생존확률이 세포 수에 따라 증가하는 크기와 경계, 두 세포 사이 의존성을 허용한 생존 범위를 증명했다.

## 수치·기호 검증 (SymPy)

선형·이차 손상식의 선량 미분과 극한, 기질 축적의 두 반응곡선이 중점과 정규화된 기울기는 같아도 세 번째 미분에서 다른 점을 확인했다.

## 원문 대조 및 별도 수학 논증

식 (3)의 곱은 각 세포의 사멸이 독립일 때 성립한다. 생존확률이 각각 1/2인 세포 두 개만으로도 단위 생존확률은 1/2부터 1까지 가능하다. 독립 모형의 값은 3/4이다.

같은 세포 생존확률 p에서 독립 모형의 단위 생존확률은 1−(1−p)^N이다. 세포 하나를 더하면 p(1−p)^N만큼 증가한다. N≥1에서 p=0,1은 각각 0,1을 준다. 독립을 떼면 합집합의 확률은 p 이상 min(1,Np) 이하다. 단위 원의 같은 길이 p인 호를 모두 겹쳐 하한을, 시작점을 1/N 간격으로 두어 상한을 달성한다. 혼합으로 중간값도 가능하다.

식 (1),(2)의 최대 크기와 반응 중심을 일치시키고 무차원 선량 y를 쓰면 중심에서 두 값은 1/2, 기울기는 γ다. 그 지점의 3차 도함수는 각각 −8γ³과 −2πγ³이므로 γ>0이면 완전히 같은 곡선은 아니다.

## 문제 분해 (로드맵)

공간적으로 연관된 손상, 면역세포와 기질 재배열을 포함한 폐섬유화의 장기 예측은 남는다.

원문 XML SHA-256 `1e32811a73a1c56a64f4640c9d95fa2edd6fa862915915a18f47736539f45d26`
