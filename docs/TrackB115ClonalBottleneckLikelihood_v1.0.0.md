# 항암 치료 전후 조혈 클론의 병목 추정

`clonal-hematopoiesis-dynamics-evolutio-25082725334581` · 항암 치료 전후 조혈 클론의 병목 추정

[원논문](https://doi.org/10.1101/2025.08.27.25334581) · [PMC XML](https://pmc-oa-opendata.s3.amazonaws.com/PMC12424905.1/PMC12424905.1.xml) · Methods, Therapeutic bottleneck and evolutionary fitness likelihood calculation, Fig. S3 · NIH iCite 인용 3회

## 원질문과 정량 범위

In patients with solid tumors, CH is associated with higher mortality and may evolve to therapy-related myeloid neoplasms; however, the mechanisms by which cancer treatments promote CH dynamics remain largely unknown.

독립 변이의 전후 대립유전자 빈도와 정수 개수 제약에서 병목 추정치의 정확성, 불확실성 및 선택과 표본 변동의 구별을 검토한다.

- P(m given n,N)=binom(N,m)(n/N)^m(1−n/N)^(N−m)
- N_eff=κ/(2ΣKL)

## 형식증명 (Lean 4)

정수 표본에서 인접 우도비가 1보다 작음을 보이고 귀납법으로 최대점을 증명했다. 연속 근사의 범위, 역정보량과 표준화 단위도 대조했다.

## 수치·기호 검증 (SymPy)

정확한 이항 우도비, 로그우도 근사의 도함수와 곡률, 로그 급수의 유리수 상하한을 검산했다.

## 원문 대조 및 별도 수학 논증

변이 빈도가 1/2에서 3/4로 바뀌는 경우 정수 이항 우도는 N=4에서 최대다. 논문의 발산 기반 값은 3과 4 사이의 연속 근사다.

초기·최종 빈도를 모두 정확한 정수 개수의 비로 고정하면 허용 N은 4k, k≥1이다. 우도는 binom(4k,3k)/2^(4k)이다. 다음 항과의 비는 분모에서 분자를 빼면 8(k+1)(22k³+60k²+44k+9)>0이므로 1보다 작다. 따라서 k=1이 유일한 최대다.

변이 한 개의 KL 발산은 (3/4)log 3−log 2다. z=(u−1)/(u+1)에 대해 log u의 홀수 급수에서 9차까지 더하면 나머지는 0과 2z¹¹/(11(1−z²)) 사이이므로 1/8<KL<1/6이다. 본문의 κ/(2ΣKL)는 스털링 근사 로그우도 (κ/2)log N−NΣKL의 정상점이다. 곡률의 역수로 얻는 근사 분산은 2N²/κ이며 κ/N²와 다르다. ΣKL=0이면 유한한 내부 정상점도 없다. 표준화된 빈도 차의 구간을 구하려면 빈도 차와 오차 폭을 같은 표준오차로 나눈 뒤 양의 시간 간격으로 나눠야 한다.

## 문제 분해 (로드맵)

여러 변이의 의존성과 측정 깊이의 영향을 반영해 치료에 따른 선택과 중립 표본 변화를 환자별로 구분하는 문제는 남는다.

원문 XML SHA-256 `178565f62bce3dfad85d5a29cb01a0a067d9163731aaa03201751352cf8debb9`
