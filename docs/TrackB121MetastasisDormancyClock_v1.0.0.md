# 자연살해세포와 폐 전이의 성장 지연 구분

`perforin-dependent-direct-cytotoxicity-61476459813244` · 자연살해세포와 폐 전이의 성장 지연 구분

[원논문](https://doi.org/10.1186/1476-4598-13-244) · [PMC XML](https://pmc-oa-opendata.s3.amazonaws.com/PMC4239380.1/PMC4239380.1.xml) · Methods, PMC XML Equ1–Equ3 and matched full-text PDF · Europe PMC 인용 56회

## 원질문과 정량 범위

Despite a wide range of studies it remains unclear so far to what extent primary tumor growth together with formation of distant metastases and NK cell activity influence each other.

포화 세포수 b>1과 양의 성장률에서 초기값의 역산, 휴면 기간, 전이 정착률과 자연살해세포 효과의 식별을 검토한다.

- x(t)=b^(1−exp(−a(t+t₀)))
- β(x)=m x^α, α=0.663
- x(t)=b^(1−exp(−a(t+t₀−td−tld)))

## 형식증명 (Lean 4)

곰페르츠 성장식의 초기 크기 역산과 두 휴면 시간의 합이 같을 필요충분조건, 휴면 구간에 지연식을 그대로 쓸 때의 경계 위반을 증명했다.

## 수치·기호 검증 (SymPy)

로그 성장의 도함수와 포화 극한, 단일 세포의 시작값, 휴면 구분의 모호성, 정착률의 크기 탄력성을 검산했다.

## 원문 대조 및 별도 수학 논증

원문은 휴면 중 세포 수를 고정하고 이후에만 지연식을 사용한다. 재개 후 크기만으로 초기 휴면과 후기 휴면의 길이를 따로 정할 수 없다.

PMC XML의 Equ1–Equ3 그림과 동일 논문 PDF(https://pmc-oa-opendata.s3.amazonaws.com/PMC4239380.1/PMC4239380.1.pdf)의 Methods를 대조했다. 세포수로 환산한 포화 크기를 b>1이라 하고 B=log b로 두면 로그 크기는 B(1−exp(−a(t+t₀−td−tld)))이다. 1≤x₀<b이면 시작시각 보정은 t₀=−log(1−log(x₀)/B)/a이다. x₀=1이면 0이고 b는 유한한 시간에 도달하지 않는다.

재개 이후 양의 성장률과 포화 크기, 시간 보정을 고정하면 동일한 크기는 동일한 누적 휴면 시간과 동치다. 예컨대 (2,3)과 (4,1)은 구별되지 않는다. 시작 전으로 지연식을 연장하면 한 세포 미만도 나오므로 원문의 구간 구분이 필요하다. 전이 정착률 m x^0.663에 독립 생존확률을 곱한 단순 관측에서는 m과 생존확률의 곱만 보인다. 이 추가 가정은 실제 면역 상호작용의 증명이 아니다.

## 문제 분해 (로드맵)

자연살해세포의 제거 효과, 원발암 성장과 전이 정착을 직접 구분할 수 있는 시간별 측정 및 실제 모형의 결합 추정이 남는다.

원문 XML SHA-256 `41b069c12cf245349c463387d4a439fcc6198a398de80f05044d36f9aa1e3858`
