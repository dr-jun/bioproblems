# 암세포 위치의 방사선량을 필름 색으로 역산하는 조건

`method-embedding-radiochromic-film-i101002mp18004` · 암세포 위치의 방사선량을 필름 색으로 역산하는 조건

[원논문](https://doi.org/10.1002/mp.18004) · [PMC XML](https://pmc-oa-opendata.s3.amazonaws.com/PMC12340475.1/PMC12340475.1.xml) · Materials and methods, calibration equation and pixel-wise conversion · NIH iCite 인용 2회

## 원질문과 정량 범위

A central challenge in classical radiobiology experiments, where dishes are plated with cells and then irradiated, is that the radiation dose deposited to the cells is often subjected to systematic and random errors.

두 색 채널의 편차에서 선량을 역산하는 조건, 보정상수 식별성과 오차 전파, 실제 세포 위치의 오차량 검증을 다룬다.

- r−b=A/(C+dose)+B
- g−b=A/(C+dose)+B

## 형식증명 (Lean 4)

선량 역함수와 유한 신호 오차의 전파식, 세 등간격 기준점으로 보정상수를 구하는 비율 및 공통 색 편차의 상쇄를 증명했다.

## 수치·기호 검증 (SymPy)

역대입과 미분 민감도, 두 채널 차이 및 세 점 보정식을 독립 검산했다.

## 원문 대조 및 별도 수학 논증

각 채널에서 A가 0이거나 신호가 B에 도달하면 유일한 유한 선량 복원이 불가능하다. 인쇄된 두 보정식에 같은 기호가 쓰였지만 채널별 피팅을 구분해야 한다.

채널 차 y에 대해 d=A/(y−B)−C다. A≠0이고 C+d≠0이면 역대입이 성립한다. 잡음 h에 따른 선량 차는 −Ah/[(y−B)(y+h−B)]이며 |h|<|y−B|일 때 절댓값은 |Ah|/(|y−B|(|y−B|−|h|)) 이하다. 두 채널이 같은 청색 신호를 빼므로 독립 오차라는 보장은 없다.

기준 선량 0,1,2에서 연속 두 차의 비 R은 C>0이면 (C+2)/C>1이다. C=2/(R−1), A=(y₀−y₁)C(C+1), B=y₀−A/C로 유일하다. A=0이면 세 점이 모두 같고 R을 계산할 수 없다.

## 문제 분해 (로드맵)

실제 위치별 보정 계수와 신호 공분산, 세포·배지에 따른 절대선량 오차와 생존율의 독립 검증이 남는다.

원문 XML SHA-256 `fd5affcc66a901f195a13043b9205035699a243059bec3defdbc4a0df673a72b`
