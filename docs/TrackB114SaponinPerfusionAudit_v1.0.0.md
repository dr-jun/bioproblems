# 해삼 사포닌 두 물질의 장 투과성과 흡수

`absorption-transport-sea-cucumber-3390md14060114` · 해삼 사포닌 두 물질의 장 투과성과 흡수

[원논문](https://doi.org/10.3390/md14060114) · [PMC XML](https://pmc-oa-opendata.s3.amazonaws.com/PMC4926073.1/PMC4926073.1.xml) · Eqs. (1)–(2), Tables 6 & 8, Figs. 5–8, Discussion · Europe PMC 인용 14회

## 원질문과 정량 범위

The results demonstrated our conjecture and provides fundamental information on the relationship between the chemical structure of these sea cucumber saponins and their absorption characteristics, and we believe that our findings build a foundation for the further metabolism study of sea cucumber saponins and contribute to the further…

양의 면적·농도·유량, 부피 보정한 농도비, 동일 용량 20 mg/kg에서 두 물질의 투과·노출 차이를 판정하고 검출한계와 당사슬 구조 설명을 구분한다.

- Papp=Q′/(AC₀)
- Peff=−Q log(Cout/Cin)/(2πrl)

## 형식증명 (Lean 4)

투과율의 검출 상한을 유량 조건으로 바꾸고, 동일 유량과 표면적에서 보정 농도비가 작을수록 유효 투과율이 큼을 양방향으로 증명했다. 표 6의 반올림 범위와 본문 59%의 불일치를 보였다.

## 수치·기호 검증 (SymPy)

유량 단위와 농도비 역산, 표 8 양방향 투과율의 비, 표 6의 노출 비와 검출한계 비교를 유리수로 검산했다.

## 원문 대조 및 별도 수학 논증

표 6의 동일 용량 평균을 나누면 9.27/16.43으로 약 56.42%다. 보고한 59%는 이 두 평균의 반올림 오차로 설명되지 않는다.

두 분자의 투과 순위는 세포층과 관류에서 일치한다. 경구 미검출은 0으로 놓지 않았다.

식 (2)에서 보정한 출구 농도를 쓴다. 유량 0.2 mL/min은 1/300 cm³/s다. 농도비 1이면 투과율은 0이고, 1보다 크면 음수가 된다. 비가 0일 때 로그는 정의되지 않는다. 보고된 관류 평균의 비는 2500/267이다. 표 8에서는 같은 단위로 3.96과 0.83 미만을 비교했다. 두 물질의 시험 농도도 20과 18 μM로 다르다.

같은 용량을 전제로 표 6 평균을 각각 ±0.005까지 허용해도 경구/정맥 비는 58.5%에 못 미친다. 별도 적분 구간이나 개체별 비의 평균이 쓰였다면 그 수치와는 구분해야 한다. 꼬리정맥 투여 문장의 경구 표기와 표 6의 경로가 달라 표의 구분을 적용했다.

## 문제 분해 (로드맵)

경구 미검출 물질의 실제 노출량과 당사슬 분지의 독립적인 인과 효과는 공개된 요약값만으로 확정되지 않는다.

원문 XML SHA-256 `07915fef60c3c45850bf3e509d9d58cf613958dcaee104fce3c6fbda4ad64dea`
