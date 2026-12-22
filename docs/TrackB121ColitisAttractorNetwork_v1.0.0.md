# 결장염 관련 대장암에서 증식 신호가 반복되는 조건

`network-modelling-reveals-mechanism-01038srep14739` · 결장염 관련 대장암에서 증식 신호가 반복되는 조건

[원논문](https://doi.org/10.1038/srep14739) · [PMC XML](https://pmc-oa-opendata.s3.amazonaws.com/PMC4597205.1/PMC4597205.1.xml) · Fig. 3b, Boolean model and Supplementary Tables S5–S7 · NIH iCite 인용 30회

## 원질문과 정량 범위

However, the detailed molecular mechanism underlying inflammation-associated tumourigenesis remains unknown because this process involves a complex interplay between immune microenvironments and epithelial cells.

종양 촉진 조건에서 21개 이진 변수의 동기 갱신, 모든 초기 상태의 주기·유역 크기·증식 분류 및 다른 갱신법과 면역 환경의 효과를 구분한다.

- AKT′=¬PTEN
- JAK′=¬SOCS
- SOCS′=STAT3
- STAT3′=JAK
- Proliferation′=CYCLIND1 ∧ ¬P21

## 형식증명 (Lean 4)

보충표 S5의 21개 갱신식, 주기 상태를 표현하는 여섯 이진 변수의 전이와 일대일 대응의 단사 방향, 고정점 배제, 음성 되먹임의 주기와 분류별 가중 합을 증명했다. 이 축약계의 주기 궤도는 12개다.

## 수치·기호 검증 (SymPy)

NumPy로 2,097,152개 초기 상태를 모두 추적하고 별도 여섯 변수 모형과 주기 상태 64개가 정확히 일치함을 검사했다. SymPy로 세 변수의 반전 관계와 초기 상태 비율을 확인했다.

## 원문 대조 및 별도 수학 논증

보충표 S5대로 동시에 갱신하면 주기 궤도는 12개다. S6의 28개와 다르다. 정지·제한 증식·계속 증식은 각각 6·4·2개다. 이 불일치는 축약계의 해당 표에 한정된다.

원문 그림 3b, 보충자료 11–12쪽 S5–S6를 대조했다. https://pmc-oa-opendata.s3.amazonaws.com/PMC4597205.1/srep14739-s1.pdf 에 실린 S5의 순서대로 비트를 붙이고 모든 우변을 이전 시각에서 읽었다. S5와 S6 중 어느 쪽이 저자의 의도인지 단정하지 않는다. 아래는 S5를 기준으로 보정한 S6이다.

축약의 완전성은 다음과 같다. CTL, IFNG, IL10은 여섯 단계 안에 고정되므로 순환 중에는 (f,f,¬f)다. 그러면 MAC=TNFR=JNK=f이다. h와 k를 연속한 두 시각의 P53이라 하자.

f=1이면 JUN=1, PTEN=0, AKT=1, GSK3B=0이다. MDM2′=P53, P53′=¬MDM2라서 (h,k)→(k,¬h)이며 네 상태가 한 주기다. f=0이면 P53(t+2)≤PTEN(t+1)≤P53(t)이다. 순환 중 두 칸씩 이동해 원위치로 돌아오므로 세 값은 모두 같다. 따라서 (h,k)→(k,h)이며 PTEN=k이다. 두 경우에서 나머지 지연변수를 역으로 대입하면 AKT=f∨¬h, GSK3B=¬f∧k, IKK=f∨¬k, NFKB=f∨¬h가 되고 나머지도 형식증명의 pack으로 결정된다. 특히 P21은 f=1일 때 ¬k, f=0일 때 k∧¬h다. 증식 출력은 각각 h와 ¬k∧¬h이다. 임의의 여섯 비트가 실제 전이를 만족함은 Lean에서 전부 검사했다.

독립된 JAK, SOCS, STAT3의 전이는 (j,o,s)→(¬o,s,j)다. 세 번 적용하면 전체 반전이므로 주기는 2 또는 6이다. 주기 2인 상태 두 개와 주기 6인 상태 여섯 개가 있다. 두 계를 합치면 주기는 최소공배수다. 64개 위상의 각 상태에 12/주기를 더한 합을 12로 나누면 정지 6개, 제한 증식 4개, 계속 증식 2개가 된다. 이로써 동기식 28개 주장은 S5 아래에서 반증된다.

인증서는 이 논증과 별도로 전이함수의 합성을 21번 제곱해 모든 초기 상태를 2²¹단계 뒤로 옮긴다. 전체 상태 수가 2²¹이므로 모두 순환 위에 있고 어느 순환으로 들어갔는지는 보존된다. 균등한 초기 상태를 세면 정지 120,960개(5.768%), 제한 증식 262,144개(12.5%), 계속 증식 1,714,048개(81.732%)다. 이 유역 크기는 인증서가 계산한 값이며 환자 비율이 아니다.

## 문제 분해 (로드맵)

다른 갱신 순서와 21개 변수로 줄이기 전의 전체 망, 면역 환경별 암 발생의 인과적 설명이 남는다.

원문 XML SHA-256 `9b3a3916a2248b06715d0e8b9133d1c33f489e648f7f837e5a7251b248c1d397`
