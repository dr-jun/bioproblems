# 간 조직의 탄성과 압력이 전이암의 증식에 미치는 영향

`impact-tumor-parenchyma-biomechanics-41598020787807` · 간 조직의 탄성과 압력이 전이암의 증식에 미치는 영향

[원논문](https://doi.org/10.1038/s41598-020-78780-7) · [PMC XML](https://pmc-oa-opendata.s3.amazonaws.com/PMC7813881.1/PMC7813881.1.xml) · Biphasic material Eqs. (7)–(11), mechanosensing Eq. (13) · Europe PMC 인용 30회

## 원질문과 정량 범위

While the biomechanical properties of the liver parenchyma (normal liver tissue) are known to affect tumor cell behavior in primary and metastatic tumors, the role of these properties in driving or inhibiting metastatic inception remains poorly understood, as are the longer-term multicellular dynamics.

등방성 탄성계수 환산과 완화 범위, 산소 의존 증식률에 압력 경계 0과 1이 주는 효과 및 장기 전이 성립을 확인한다.

- T̃=λ tr(E)I+2μE
- G∞=E∞/[2(1−ν)] [인쇄식]
- r₀₁=r̄₀₁ min(1,max((p₂−p)/(p₂−p₁),0))

## 형식증명 (Lean 4)

일축 인장과 가로 방향 무응력에서 탄성계수를 소거해 전단계수를 유도했다. 잘못된 계수와 적분 상한의 반례, 한 항 완화 범위, 세 압력 구간의 증식 배율을 증명했다.

## 수치·기호 검증 (SymPy)

가로 응력 소거, 포아송비 1/4의 두 전단계수, 초기·장기 강성과 시간 미분, 두 압력 경계 안팎을 검산했다.

## 원문 대조 및 별도 수학 논증

식 (10)의 1−ν는 등방 선형탄성인 식 (7)과 충돌한다. 분모가 2(1+ν)여야 한다. 식 (8)의 첫 적분 상한 a도 관측시각 t와 일치하도록 명시해야 한다.

축변형 ε≠0, 가로변형 −νε라 두고 식 (7)의 축 응력에서 가로 응력을 빼면 Eε=2G(1+ν)ε이다. 예컨대 E=1, ν=1/4이면 인쇄값은 2/3이고 보정값은 2/5이다. 식 (8)의 전단 항은 같은 물리 시간으로 쓰면 ∫₀ᵗ2G(t−s)ė(s)ds이다. 상한 a가 t와 다르면 상수 G=ė=1만으로도 2a와 2t가 달라진다. 기호 a의 다른 시간 변환을 가정할 근거는 확인되지 않았다. 두 지적 모두 식에 한정된다.

식 (9)의 rᵢ≥0, Σrᵢ<1, τᵢ>0이면 시간에 따른 각 지수항이 1에서 0으로 감소하므로 완화계수는 R∞/(1−Σrᵢ)에서 R∞로 단조 감소한다. 식 (13)은 논문의 p₁=0, p₂=1에서 p≤0이면 원래 속도, 0<p<1이면 그 (1−p)배, p≥1이면 0이다. 산소 의존 기저값이 0이면 낮은 압력에서도 정지한다. 이 국소 법칙은 조직 탄성계수가 압력장을 통해 전이를 결정하는 장기 문제의 한 부분이다.

## 문제 분해 (로드맵)

압력과 산소장이 시간에 따라 바뀌는 다세포 모형에서 전이 정착과 장기 성장률을 결정하는 일은 남는다.

원문 XML SHA-256 `42a14b48be9a7428797462de6ebbf751ce53a8e08a2dce891a2d505f9ef8ec9f`
