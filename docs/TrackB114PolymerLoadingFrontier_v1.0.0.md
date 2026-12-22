# 고분자 운반체의 약물 포집률과 최적 배합

`molecular-interactions-nanocarrier-des-acsjpcb5c06860` · 고분자 운반체의 약물 포집률과 최적 배합

[원논문](https://doi.org/10.1021/acs.jpcb.5c06860) · [PMC XML](https://pmc-oa-opendata.s3.amazonaws.com/PMC12814515.1/PMC12814515.1.xml) · Eqs. (1)–(6), Table 5, Discussion and Conclusions · Europe PMC 인용 1회

## 원질문과 정량 범위

Polyethylene glycol (PEG)-based nanocarriers represent a promising strategy for delivering hydrophobic natural products like Hindsiilactone A (HINA), yet the molecular mechanisms governing polymer-drug interactions and optimal formulation parameters remain poorly understood.

표 5의 50–2000개 전 조건에 대해 내부·표면·외부, 포집률·적재량·크기와 사슬 수 비율을 구분하고 제시한 최적 배합 및 분자 기전을 점검한다.

- Rg=√(Σmᵢ‖rᵢ−rcm‖²/Σmᵢ)
- EE=100 Nencapsulated/Ntotal

## 형식증명 (Lean 4)

포집률 비교의 교차곱 조건, 200개 사슬의 배합 범위, 고적재 반례와 표면 비율·크기 중앙값 보정을 증명했다.

## 수치·기호 검증 (SymPy)

표 5의 21행 전부에서 개수 보존과 크기 목록을 검산했다. 각 행의 포집률과 실제 중앙값을 비교해 한쪽을 개선하면 다른 쪽이 나빠지는 조합을 추렸다.

## 원문 대조 및 별도 수학 논증

표 5의 1100개 조건은 내부 960개로 87.27%다. 1000개 조건의 표면 346개는 34.6%다. 200개 조건의 크기 중앙값은 9.03 nm다.

표 5에서 내부 포집률은 1100개 조건이 가장 높다. 내부 포집률은 높고 크기 중앙값은 작을수록 좋다고 명시한 두 기준에서 어느 다른 행도 우월하지 않은 분자 수는 100, 200, 700, 1100개다. 이 비교는 절대 탑재량이나 입자 수를 별도로 최적화하지 않는다.

200개 조건의 크기 세 값은 6.14, 9.03, 9.99 nm다. 산술평균은 약 8.39 nm로 표의 중앙값 열과 맞는다. 21행의 해당 열은 표시된 크기의 평균과 0.01 nm 미만 차이다. 식 (5) 원문 MathML에는 제곱근이 있다. PEG 200사슬과 HINA 200–400분자를 개수로 비교하면 1:1에서 1:2다. 논의의 4:1에서 2:1은 같은 개수비로 성립하지 않는다. 질량비 등 다른 정의는 별도 확인이 필요하다.

## 문제 분해 (로드맵)

관측한 조합 밖의 최적 배합과 분자 상호작용이 포집에 미친 인과 효과는 남는다. 표의 반례는 전체 원질문의 반증으로 세지 않았다.

원문 XML SHA-256 `5be704ee75d2c68d1ed02b4ffc9243d4911917d69d859c3723893996eeb7334c`
