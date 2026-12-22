# 두 약물의 동시 측정과 수송체 억제 예측

`prediction-clinical-transporter-mediated-dru-01002psp412505` · 두 약물의 동시 측정과 수송체 억제 예측

[원논문](https://doi.org/10.1002/psp4.12505) · [PMC XML](https://pmc-oa-opendata.s3.amazonaws.com/PMC7179958.1/PMC7179958.1.xml) · Study Highlights, Tables 1 and 3, Eqs. (2)–(4) · Europe PMC 인용 1회

## 원질문과 정량 범위

The use of structural identifiability supporting experimental design combined with robust micro-rate constant parameter estimates and a semimechanistic PBPK model gave more informed predictions of transporter-mediated DDIs.

기질 단독·동시 측정의 모형별 식별성, 적합도와 수송체 기여율, 정적 예측 경계 및 생리 기반 모형 예측의 차이를 검토한다.

- R=1+fu Iin,max/KI
- Iin,max=Cmax+Fa Fg Ka Dose/(QH Rb)
- FT=CLup/(CLup+Pdif)

## 형식증명 (Lean 4)

정적 경고 경계를 곱셈 부등식으로 바꾸고 수송체 기여율이 정하는 비율과 공통 배율 비식별성을 증명했다. 표 3의 노출량 비와 최고 농도 시각의 표기 모순도 확인했다.

## 수치·기호 검증 (SymPy)

표 1에서 단독·동시 측정의 각 후보군 안에서만 베이즈 정보 기준(BIC) 가중치를 계산하고 표 3의 평균 노출량과 최고 농도 비를 검산했다.

## 원문 대조 및 별도 수학 논증

표 3의 평균 0.97시간은 병기된 0.82–0.95시간 범위를 벗어난다. 평균을 포함하는 구간이라면 상한은 적어도 0.97이어야 한다. 올바른 원자료 값은 알 수 없다.

q=QH Rb, g=Fa Fg Ka라 두면 R≥1.1은 10 fu(Cmax q+g Dose)≥KI q와 동치다. 표의 정적 1.06–1.07과 생리 기반 약동학 모형의 평균 곡선하면적 비 119/49≈2.43은 경계의 반대편에 있다. 평균의 비는 개인별 비의 평균과 다를 수 있다. 임상 관측으로 해석하지 않는다.

수송체 기여율 F만 있으면 F/(1−F)=CLup/Pdif까지 복원된다. 양쪽을 동시에 배율 변경하면 F가 보존된다. 표 1에서는 같은 관측 집합 안에서 ΔBIC를 계산할 때 경쟁적 미시 모형의 정규화 가중치가 두 경우 모두 0.999보다 크다. 서로 다른 수의 관측치를 사용한 두 절대 BIC의 직접 비교로 동시 측정의 우월성을 주장할 수 없다. 이 계산은 표에 보고된 구조적 식별성 판정 자체의 재현과 구별된다.

## 문제 분해 (로드맵)

모든 미시 속도상수의 개별 식별성, 개인별 노출 예측과 실제 상호작용에 대한 우월성은 미해결이다.

원문 XML SHA-256 `e7f250e2ebb97248da0f64d1f65d65ebad7a5452f1057987cdccc4bd520a00f1`
