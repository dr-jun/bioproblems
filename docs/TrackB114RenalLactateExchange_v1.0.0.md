# 신장암 젖산 이동 속도의 추정 한계

`modeling-hyperpolarized-lactate-signal-i101002nbm4467` · 신장암 젖산 이동 속도의 추정 한계

[원논문](https://doi.org/10.1002/nbm.4467) · [PMC XML](https://pmc-oa-opendata.s3.amazonaws.com/PMC8423093.1/PMC8423093.1.xml) · Methods, three-compartment matrix and cell-free model, Eqs. (1)–(7), Tables 2–3 · NIH iCite 인용 3회

## 원질문과 정량 범위

The dynamic HP MR data have enabled us to robustly characterize parameters that have been elusive to measure directly in intact living cells and murine tumors thus far.

비음수 흐름·이완·교환 계수에서 세포 안팎 신호의 분리 및 합산 관측, 역반응과 재유입을 포함해 추정 가능성과 실제 데이터의 강건성을 구분한다.

- P′=−(Rₚ+kPL+Fₚ)P+kLP I
- I′=kPL P−(Rᵢ+kLP+e)I+jE
- E′=eI−(Rₑ+j+Fₗ)E

## 형식증명 (Lean 4)

세 구획 총량과 두 속도의 비식별 대칭, 합산 신호에서 교환항이 사라지는 조건, 두 시점 분리 관측의 행렬식 조건, 무세포 흐름 부호의 반례와 보정식을 증명했다.

## 수치·기호 검증 (SymPy)

행렬 곱, 신호 합산, 관측에서 사라지는 방향, 교환 계수의 선형계와 유출 부호를 검산했다.

## 원문 대조 및 별도 수학 논증

무세포 식의 −(R₁−F)는 주행렬에서 양의 유출 F를 남긴 −(R₁+F)와 다르다. R₁=1, F=2이면 감소와 증가가 뒤바뀐다.

입력과 나머지 항을 알고 두 젖산 신호를 분리하면 교환량은 eI−jE다. 두 시점에 I₁E₂−I₂E₁≠0이면 유출·유입률이 유일하다. 행렬식이 0이면 두 식만으로 일반적인 유일성은 보장되지 않는다.

구획별 손실을 합치면 교환은 소거된다. 역반응이 없고 세포 내 이완률과 외부 총손실이 같으면 P와 I+E의 닫힌 식에 교환 속도가 나타나지 않는다. 이 경우 같은 입력과 같은 초기 합에 대해 양의 속도를 바꿔도 두 관측은 동일하다. 또한 P의 이완과 유출을 반대로 이동시켜도 음수가 되지 않는 범위에서는 전체 행렬이 보존된다. 별도 무세포 실험은 이 대칭을 깰 수 있다. 논문의 모수 적합 프로그램에서 어느 부호를 썼는지는 식만으로 확정할 수 없다.

## 문제 분해 (로드맵)

알려진 입력과 추가 보정을 포함한 실제 세포·조직·종양 시계열에서 모든 추정치가 얼마나 안정적인지는 남는다.

원문 XML SHA-256 `13e01e83c3752f3e407794722b734e1fb4a47bfac611b28fe435544f97095725`
