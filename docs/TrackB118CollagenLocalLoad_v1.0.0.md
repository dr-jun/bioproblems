# 종양 주위 콜라겐 섬유와 연결부의 국소 변형

`three-dimensional-computational-model-nalpone0111896` · 종양 주위 콜라겐 섬유와 연결부의 국소 변형

[원논문](https://doi.org/10.1371/journal.pone.0111896) · [PMC XML](https://pmc-oa-opendata.s3.amazonaws.com/PMC4227658.1/PMC4227658.1.xml) · Fiber network model, Eq. (1), imposed displacement and strain fields · Europe PMC 인용 53회

## 원질문과 정량 범위

While the mechanical properties of collagen at both the single fiber scale and the bulk gel scale are quite well studied, how the fiber network responds to local stress or deformation, both structurally and mechanically, is poorly understood.

섬유와 가교의 양의 강성, 국소 변위에서 최소 에너지와 유효 강성, 개별 구조의 식별 및 전체 망의 국소 응답을 검토한다.

- U=Σᵢ kfiber ΔLᵢ²/2+Σⱼ kcrosslinker ΔLⱼ²/2

## 형식증명 (Lean 4)

섬유 하나와 가교 하나가 직렬인 국소 경로에서 에너지를 완전제곱으로 분해하고 유일한 변위 분배와 힘 평형을 증명했다. 같은 유효 강성에 다른 국소 변형이 가능하다.

## 수치·기호 검증 (SymPy)

에너지의 일차·이차 미분, 고정 변위에서 최소 에너지와 가교가 매우 강하거나 약할 때의 극한을 검산했다.

## 원문 대조 및 별도 수학 논증

원문 식 (1)의 두 항은 각각 길이 변화의 제곱이다. 전체 강성 하나로 각 섬유나 가교가 받는 변형을 고유하게 역산할 수 없다.

한 축의 총 연장 d에서 섬유 연장 x와 가교 연장 d−x, 양의 강성 a,b를 놓는다. U=(ax²+b(d−x)²)/2의 최소점은 x=bd/(a+b), 유효 강성은 ab/(a+b)다. (2,2)와 (3,3/2)는 같은 유효 강성 1이지만 섬유 연장은 각각 d/2와 d/3다. 한 강성이 0이면 그쪽에 전부 배분되고, 둘 다 0이면 분배가 정해지지 않는다. 이는 논문 에너지에서 축 방향만 남긴 경로의 결과다.

## 문제 분해 (로드맵)

실제 3차원 연결망의 정렬, 굽힘과 비선형 기하 변화, 국소 힘에 따른 장거리 변위장은 미해결이다.

원문 XML SHA-256 `608f74feb4a45d8fdde285e1eb29a7c19e469e151dac96e5c7bc69066e4bab10`
