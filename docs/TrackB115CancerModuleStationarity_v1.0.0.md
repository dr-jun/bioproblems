# 암 유전자 집합을 고르는 반복식의 한계

`identification-mutated-core-cancer-modules-6175205097s2s4` · 암 유전자 집합을 고르는 반복식의 한계

[원논문](https://doi.org/10.1186/1752-0509-7-s2-s4) · [PMC XML](https://pmc-oa-opendata.s3.amazonaws.com/PMC3851989.1/PMC3851989.1.xml) · Methods, Eqs. (1)–(3), β=1 and β=2, cutoff 0.1 · NIH iCite 인용 28회

## 원질문과 정량 범위

With the huge volume of data from the large-scale cancer genomics projects, an open challenge is to distinguish driver mutations, pathways, and gene sets (or core modules) that contribute to cancer formation and progression from random passengers which accumulate in somatic cells but do not contribute to tumorigenesis.

비음수 점수와 대칭 가중치에서 제약 보존과 반복 극한의 국소 최대성, 실제 암 유발 유전자 집합 판별을 대조한다.

- F=xᵀWx+λcᵀx
- Σxᵢ^β=1
- xᵢ⁺=xᵢ[(2(Wx)ᵢ+λcᵢ)/(2xᵀWx+λcᵀx)]^(1/β)

## 형식증명 (Lean 4)

두 유전자 반복식의 내부 수렴과 경계 정지, 네 유전자 양의 초기점에서 국소 최대가 아닌 고정점, 제곱합 제약의 실패와 보정 정규화를 증명했다.

## 수치·기호 검증 (SymPy)

정규화 잔차, 경계의 목적함수 미분, 양의 고정점 주변 증가량, 지수 2일 때 제곱합을 검산했다.

## 원문 대조 및 별도 수학 논증

식 (3)은 양의 초기점에서도 최대점이 아닌 곳에 멈출 수 있다. 지수 2에서는 원래 제곱합 1이 한 번에 5/7로 바뀌는 예가 있다.

β=1에서 네 꼭짓점의 가중치 1인 서로 분리된 두 변, 균일한 양의 꼭짓점 점수와 λ=1을 둔다. x=(1/4,1/4,1/4,1/4)는 식 (3)의 고정점이다. 앞 두 원소에 t를 더하고 뒤 두 원소에서 빼면 0<t<1/4에서 목적함수가 4t² 증가한다. 이 예는 반복의 수렴 자체와 최대점 도달을 구분한다.

두 꼭짓점과 변 하나로 제한하면 내부에서 중심과의 거리는 매 단계 1/(1+4x(1−x))배가 된다. 중심을 향하므로 분모가 최초 값보다 작아지지 않아 기하급수적으로 수렴한다. 경계는 그대로 고정된다. β=2, W=0, 동일 양의 점수, x=(3/5,4/5)에서는 제곱합이 5/7이다. 분모를 Σxᵢ^β gᵢ로 놓으면 gᵢ가 비음수이고 분모가 양수인 한 제약이 보존된다. 이 보정은 수렴 보장이 아니다.

## 문제 분해 (로드맵)

실제 변이와 발현 자료에서 우연한 동반 변이와 암 유발 집합을 구별하는 전체 통계적 검증은 남는다.

원문 XML SHA-256 `944967db18c2d69a0cd9bc842aa57e5620ddf78f0ef84b0fe37b3627164061bd`
