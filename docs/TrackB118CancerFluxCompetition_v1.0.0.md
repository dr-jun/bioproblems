# 암세포의 포도당·글루타민 사용과 증식 이득

`metabolic-core-model-elucidates-nalpcbi1005758` · 암세포의 포도당·글루타민 사용과 증식 이득

[원논문](https://doi.org/10.1371/journal.pcbi.1005758) · [PMC XML](https://pmc-oa-opendata.s3.amazonaws.com/PMC5634631.1/PMC5634631.1.xml) · Methods, random objective optimization, Figs. 2–3 and glutamine perturbation · Europe PMC 인용 79회

## 원질문과 정량 범위

It is still unclear how these metabolic rearrangements, which may involve different molecular events in different cells, contribute to a selective advantage for cancer cell proliferation.

동일 제약에서 목적함수에 따라 선택되는 대사 흐름, 영양소 상한과 증식 목표의 차이 및 관측된 선택 이득의 해석을 검정한다.

- zⱼ=Σᵢ cᵢvᵢ
- Z=(X̄₁−X̄₂)/√(σ₁²/n+σ₂²/n)

## 형식증명 (Lean 4)

고정된 대사 제약에서 증식 가중치를 높이면 새 최적해의 증식량이 줄지 않음을 증명했다. 반면 제약을 풀 때 목적함수 최댓값이 커져도 증식량은 감소할 수 있다.

## 수치·기호 검증 (SymPy)

두 흐름의 선택이 역전되는 가중치, 선형 비교식과 표준화 검정의 공통 배율 불변성을 확인했다.

## 원문 대조 및 별도 수학 논증

여러 항의 합을 최적화한 결과에서 세포 증식 항만 증가했다고 추론할 수 없다. 단위와 가중치를 고정해야 두 조건을 비교할 수 있다.

증식량 x와 나머지 목적값 y에 대한 목적함수는 ax+y다. a<b에서 각 최적해가 (x,y),(u,v)면 최적성 부등식을 더하여 (b−a)(u−x)≥0을 얻는다. 각 가중치에서 해가 여러 개여도 성립한다. 두 후보가 u<x이면 가중치가 (v−y)/(x−u) 이상일 때 앞 후보가 적어도 동률이다.

영양소 상한만 풀면 이전 해가 여전히 가능해 최댓값은 감소하지 않는다. 그러나 가중치 2에서 (1,0)만 있던 집합에 (0,3)이 추가되면 목적값은 2에서 3이 되고 증식량은 1에서 0이 된다. 이는 논리적 함의의 반례이며 원문 대사망에서 이 수치가 실현된다는 뜻은 아니다.

## 문제 분해 (로드맵)

원문의 전체 대사망에서 각 영양소의 선택 이득, 무작위 가중치별 분포와 암세포 실험에서 관찰된 차이의 재현은 남는다.

원문 XML SHA-256 `2cf4e9154d371847c4312eacdfbaf084d44df801a43b908e50452715d469c74a`
