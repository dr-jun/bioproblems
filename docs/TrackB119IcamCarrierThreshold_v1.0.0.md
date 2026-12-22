# 혈관 벽 약물 운반체가 떨어지지 않는 힘의 조건

`flow-dynamics-binding-detachment-233bir20090544` · 혈관 벽 약물 운반체가 떨어지지 않는 힘의 조건

[원논문](https://doi.org/10.3233/BIR-2009-0544) · [PMC XML](https://pmc-oa-opendata.s3.amazonaws.com/PMC2766098.1/PMC2766098.1.xml) · Parallel flow chamber Eq. (1), Eqs. (2)–(8), Figs. 5–6 · Europe PMC 인용 55회

## 원질문과 정량 범위

As a model to define elusive factors controlling the interplay between carrier motion in the bloodstream and its interactions with molecular targets in the endothelial wall, we used 1 mum beads coated with ICAM-1 monoclonal antibody (Ab) at 370, 1100 or 4100 Ab/microm2.

양의 반지름과 유량, 접촉 부분과 결합당 힘이 양수인 모형에서 지름과 표면밀도에 따른 탈착 경계와 실제 확률적 결합을 구분한다.

- τ=6μQ/(h³w) [인쇄식]
- Bbound=2aπδbρl/Cf
- FD=10a²πτ
- T=12a³πτ
- Fhf=FD+2T/(a√(1−(1−dδb/a)²))

## 형식증명 (Lean 4)

평판 유동의 벽면 미분과 식 (1)의 수치 반례, 식 (3)–(7)의 결합력 부등식과 임계 전단응력의 동치, 접촉각이 같을 때 반지름을 두 배로 늘린 효과를 증명했다.

## 수치·기호 검증 (SymPy)

포물선 속도장을 단면에서 적분해 유량을 복원하고 상하 벽의 속도, 힘의 차이, 크기와 접촉각에 대한 임계값의 도함수를 검산했다.

## 원문 대조 및 별도 수학 논증

유량 Q가 부피 유량이면 식 (1)의 h³는 전단응력에 길이의 역수를 한 번 더 준다. 평행 평판 근사에서는 h²가 맞다. 이 오식만으로 실험의 전단응력 설정값이 잘못됐다고 판단할 수는 없다.

유량 Q, 점도 μ, 너비 w, 간격 h가 양수인 넓은 평판에서 속도는 6Qy(h−y)/(wh³)이다. 양 끝 속도는 0이며 벽에서 미분한 뒤 점도를 곱하면 6μQ/(wh²)다. 원문의 직사각형 유로에는 측벽 보정도 있을 수 있다.

j=√(1−(1−dδb/a)²)라 하자. 비퇴화 접촉에서는 0<dδb/a<2이다. 결합당 힘 f와 보정계수 Cf를 양수로 두면 Bbound f≥Fhf는 정확히 τ≤δbρl f j/[a Cf(5j+12)]다. 경계는 힘의 평형이다. 접촉각을 고정하지 않으면 반지름 변경 시 j까지 바뀐다. j=0에서 원식은 정의되지 않고 한쪽 극한의 문턱은 0이다. 정수 개수로 바꾸면 필요한 결합은 ⌈Fhf/f⌉개 이상이다. 평균 결합 수만으로 이 꼬리 확률은 정해지지 않는다. 가령 항상 한 개와 0개·2개가 반반인 분포는 평균이 같아도 두 개를 요구하는 흐름에서 결과가 다르다.

## 문제 분해 (로드맵)

식 (8)의 확률적 접촉과 결합 수 분포, 구름 속도와 시간에 따른 탈착률의 동시 예측은 남는다.

원문 XML SHA-256 `c310792bf47957d27ae927654b949d21393c248f64135fbfb4b55760306e2525`
