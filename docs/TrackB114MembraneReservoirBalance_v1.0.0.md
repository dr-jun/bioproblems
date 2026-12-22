# 나노입자 흡착과 세포막 면적 회복

`nanoparticle-induced-lipid-membrane-6jbpj202510030` · 나노입자 흡착과 세포막 면적 회복

[원논문](https://doi.org/10.1016/j.bpj.2025.10.030) · [PMC XML](https://pmc-oa-opendata.s3.amazonaws.com/PMC13862823.1/PMC13862823.1.xml) · Eqs. (1)–(11), Surface adsorption isotherms and endocytosis · Europe PMC 인용 1회

## 원질문과 정량 범위

However, physical principles underlying particle-cell interactions are still poorly understood due to their large size contrast, hindering the model development.

두 영역 면적 보존과 제한된 입자수에서 흡착 평형, 피복·이탈과 두 단계 막 장력 회복을 다룬다. 일정 면적 단계와 변동 단계를 구분한다.

- SA/(1+αA)+SB/(1+αB)=S₀
- log(βσ/(1−σ))=−ΔE/(kBT)+log x
- α′=−(α−αᵢ)/τ

## 형식증명 (Lean 4)

결합 에너지를 고정하면 입자 소진과 표면 포화 사이에서 평형이 존재하고 단조성으로 유일하다. 가변 면적의 추가항과 일정 면적에서 90% 회복 조건을 증명했다.

## 수치·기호 검증 (SymPy)

입자 보존을 넣은 잔차의 기울기·경계, 총면적 고정 시 정확해와 초깃값, 면적 변동 보정과 회복 잔차를 검산했다.

## 원문 대조 및 별도 수학 논증

식 (11)은 총면적 고정 조건에서 식 (10)과 일치한다. 총면적이 변할 때는 기준 면적 변화율에 S₀S′/S가 더해진다.

식 (6)–(7)에서 n을 총 입자수, h를 포화 입자수, a를 입자 부피/용액 부피에 exp(−ΔE/kBT)를 곱한 값, b를 β라 두자. 모두 양수다. 허용 구간은 0<σ<min(1,n/h)다. 잔차 bσ−a(1−σ)(n−hσ)는 양 끝에서 음·양이고 구간 내 엄격히 증가한다. n=0은 로그식의 해가 없고 빈 표면은 극한으로 해석한다. ΔE가 σ에 의존하면 단조성 증명을 바로 쓸 수 없다.

A=1+αᵢ>0, 초기 기준 면적 r>0에서 S₀(t)=S/[A+(S/r−A)exp(−t/τ)]다. S₀와 S/A 간 차가 처음의 10%가 되는 시간은 τ log(1+9S/(Ar))이다. r=S/A이면 처음부터 평형이다. 장력 자체의 완화 시간 τ log 10과 구분된다.

## 문제 분해 (로드맵)

피복각과 점유율에 따른 자유에너지 최소화, 전단 이탈, 첫 단계의 시간과 입자 크기별 전체 흡수율은 남는다.

원문 XML SHA-256 `f7310dfc8d63683de2fcafd11ab26469ac02bca0531602c9cf6240ece6a212ad`
