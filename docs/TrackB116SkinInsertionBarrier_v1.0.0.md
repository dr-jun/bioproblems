# 피부 지질막의 물 투과 장벽과 첨가제 효과

`skin-barrier-modulation-oleyl-csomega6c00967` · 피부 지질막의 물 투과 장벽과 첨가제 효과

[원논문](https://doi.org/10.1021/acsomega.6c00967) · [PMC XML](https://pmc-oa-opendata.s3.amazonaws.com/PMC13491466.1/PMC13491466.1.xml) · Area Compressibility Modulus, Widom particle insertion, Eqs. 1–3 and excess potential profiles · Europe PMC 인용 0회

## 원질문과 정량 범위

In the case of personal care and pharmaceutical formulations, penetration enhancers are often added to improve delivery of active ingredients, however the interaction of these ingredients with the skin and how they modulate skin barrier function is poorly understood.

면적 요동과 압축률, 물 삽입 에너지 분포와 국소 장벽, 사슬 질서도 및 첨가제별 장벽 변화와 피부 투과의 연결을 점검한다.

- KA=2kBT⟨AL⟩/(nL sAL²)
- μex=−kBT log⟨exp(−ψ/kBT)⟩
- SCD=(3 cos²θ−1)/2

## 형식증명 (Lean 4)

물 삽입 가중치가 증가하면 장벽이 감소하고 에너지를 일괄 이동하면 장벽이 같은 양만큼 바뀐다. 같은 평균 에너지의 두 분포가 다른 장벽을 만드는 예와 사슬 질서도의 범위를 증명했다.

## 수치·기호 검증 (SymPy)

가중치 혼합의 민감도와 산술·기하 평균 차이, 에너지 이동, 면적 요동의 배율 변화 및 질서도의 경계값을 검산했다.

## 원문 대조 및 별도 수학 논증

식 (2)에서는 지수 가중치를 평균한 다음 로그를 취한다. 평균 에너지만 넣으면 분포 효과를 잃는다. 확인한 기본식에서 부호 오류는 찾지 못했다.

t=kBT>0, W=평균 exp(−ψ/t)라 두면 장벽은 −t log W이다. 에너지 0인 균질 분포와 ±x를 같은 비율로 갖는 분포는 평균이 같지만 t=1, x>0에서 후자의 W는 1보다 크다. 원문의 장벽 감소 3 kJ/mol을 몰 단위로 다루면 고정 위치, 고정 온도에서 가중치의 비는 exp(3000/(RT))이다. 위치가 다른 두 최댓값이나 막 전체의 투과율을 이 식으로 대체할 수는 없다.

식 (1)은 양의 표준편차에서 다른 조건이 같을 때 면적 표준편차가 두 배면 압축 계수가 1/4이 된다. 분산이 0일 때 원식은 정의되지 않는다. 식 (3)은 cos²θ가 0과 1 사이여서 −1/2부터 1까지다.

## 문제 분해 (로드맵)

첨가제별 공간 프로파일과 실제 수분 투과의 연결, 희귀한 삽입 사건의 표본 오차와 막 조성별 차이의 독립 재현이 남는다.

원문 XML SHA-256 `97bbaa7c131b59e584c47258d4f77a8a675dcf2bf135981214c47a8211c3fb65`
