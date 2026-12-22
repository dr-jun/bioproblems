# 조직 조영제 농도로 동맥 입력을 역산할 때의 식별 한계

`model-constrained-monte-carlo-03191555516012` · 조직 조영제 농도로 동맥 입력을 역산할 때의 식별 한계

[원논문](https://doi.org/10.1088/0031-9155/55/16/012) · [PMC XML](https://pmc-oa-opendata.s3.amazonaws.com/PMC3533373.1/PMC3533373.1.xml) · Eq. (1), MCBE tail normalization and Eqs. (2)–(3) · Europe PMC 인용 24회

## 원질문과 정량 범위

Despite significant effort expended on methods of directly measuring patient-specific AIFs in modalities as diverse as dynamic contrast-enhanced magnetic resonance imaging (DCE-MRI), dynamic positron emission tomography (PET), and perfusion computed tomography (CT), fundamental and technical difficulties have made consistent and…

정확한 연속 관측에서 조직별 양의 속도와 혈장 분율을 갖는 약동학식의 공통 척도 및 모양 식별과 실제 표본의 잡음·지연을 구분한다.

- Ct(t)=Ktrans Cp(t)∗exp(−kep t)+vp Cp(t)
- MAD=median abs(Cmeas−Cfit)

## 형식증명 (Lean 4)

입력과 두 계수의 척도 불변성, 말단 평균의 보정 조건, 전달함수 인수분해와 공통 인수 식별, 서로 다른 입력 모양이 같은 관측을 만드는 예를 증명했다.

## 수치·기호 검증 (SymPy)

세 조직의 비에서 극점·영점을 복원하고 공통 전달함수의 모호성을 검산했다. 제곱오차가 줄어도 절대오차 중앙값은 늘 수 있다.

## 원문 대조 및 별도 수학 논증

입력의 말단 평균을 알면 척도만 고정된다. 논문에서 95%라고 설명한 5·95백분위수 사이는 명목 중앙 90%이다. 중앙 95%의 양끝은 2.5와 97.5다.

식 (1)에서 Cp를 a>0배, K와 v를 1/a배로 바꾸면 합성곱과 혈장 항이 모두 그대로다. 말단 열 점의 평균 m이 양수이면 외부 평균 y에 맞는 척도는 y/m이다. m=0이면 y>0에 맞출 수 없다.

무잡음 영 초기조건에서 라플라스 변환이 존재하고 공통 입력이 0이 아니라고 하자. 전달함수는 Hᵢ=vᵢ(s+zᵢ)/(s+kᵢ), zᵢ=kᵢ+Kᵢ/vᵢ이다. 세 조직 이상이고 모든 양의 kᵢ,zᵢ가 쌍마다 다르면 조직 i와 j의 출력비의 영점은 −zᵢ,−kⱼ이고 극점은 −kᵢ,−zⱼ이다. 두 개의 다른 j에 대해 교집합을 취하면 각각 −zᵢ와 −kᵢ만 남는다. 최고차항 비는 vᵢ/vⱼ이고 Kᵢ=vᵢ(zᵢ−kᵢ)라서 공통 척도 이외에는 유일하다.

반대로 모든 조직에서 k=1이고 입력이 exp(−2t), K=v인 경우와 입력이 exp(−3t), K=2v인 경우의 출력은 모두 v exp(−t)이다. 각 입력을 각자의 양의 말단 평균으로 나누고 각 v와 K를 같은 평균만큼 곱해도 출력은 보존되고 두 모양은 다르다. 따라서 평균 하나로 일반적인 모양 식별을 보장할 수 없다. 백분위수 보정은 순위 간격에 한정되며 표본 재추출 50회의 실제 신뢰수준을 보장하지 않는다.

## 문제 분해 (로드맵)

유한 시간 자료, 순환 지연, 잡음과 미지의 환자별 입력에서 실제 알고리즘의 오차와 수렴을 보이는 과제가 남는다.

원문 XML SHA-256 `bfd48b8d2829cf7936e1601d295c0795f54ba2708ebeb781c22548e2fad324bc`
