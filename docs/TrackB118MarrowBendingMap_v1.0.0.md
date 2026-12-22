# 뼈가 휘어질 때 골수 줄기세포 주변 혈관에 전달되는 변형

`computational-biomechanics-framework-m-2adhm202201830` · 뼈가 휘어질 때 골수 줄기세포 주변 혈관에 전달되는 변형

[원논문](https://doi.org/10.1002/adhm.202201830) · [PMC XML](https://pmc-oa-opendata.s3.amazonaws.com/PMC11469229.1/PMC11469229.1.xml) · Eqs. (1)–(8), Fig. 4a and vascular mechanics · Europe PMC 인용 5회

## 원질문과 정량 범위

Although it is long known that they are maintained by exercise-induced mechanical stimulation, the mechanopropagation from compact bone to deep bone marrow vasculature remains elusive of this fundamental mechanobiology field.

양의 길이·반지름과 원호 각도에서 뼈의 변형률과 중심 변위 관계, 직선 경계와 물성에 따른 골수 혈관 전달을 검토한다.

- ε=ΔL/L
- d=L/(2 tan((π−θ)/2))
- 1+ε=rθ/(r sin θ)

## 형식증명 (Lean 4)

원호에서 반지름의 소거, 변형률의 양수성, 중심 변위의 반각 표현과 길이 배율, 변형률 단조성에 필요한 도함수를 증명했다.

## 수치·기호 검증 (SymPy)

직선 한계와 처음 나타나는 항, 중심 변위와 변형률의 제곱근 관계 및 직각에서의 값을 검산했다.

## 원문 대조 및 별도 수학 논증

식 (8)은 θ=0에 바로 대입하면 0/0이다. 연속 연장값은 변형률 0이다. 반지름이 소거된 식만으로 실제 혈관 변위를 복원할 수 없다.

0<θ<π에서 ε=θ/sinθ−1이고 d/L=tan(θ/2)/2다. ε의 도함수 분자는 sinθ−θ cosθ다. 0에서 0이고 도함수가 θ sinθ>0이므로 ε는 엄격히 증가한다. θ가 π에 다가가면 무한대로 발산하므로 유한한 양의 ε에 대응하는 각도는 유일하다. 각도 0의 극한은 별도로 취한다.

작은 각에서 ε는 θ²/6, d/L은 θ/4와 점근적으로 같다. 따라서 (d/L)²/ε는 3/8로 간다. 원문의 길이가 현 길이 L=2r sinθ라면 중심 높이는 r(1−cosθ)와 같다. 이 기하 관계만으로 재료 응력이나 세포 반응까지 판정할 수는 없다.

## 문제 분해 (로드맵)

혈관 종류와 물성별 3차원 경계값 문제, 골수 줄기세포 주변의 국소 변형에 이르는 전달량은 미해결이다.

원문 XML SHA-256 `8b6e8fbffd3d747b6e09a6b470f633e4770081e832b1021bdba837c853440517`
