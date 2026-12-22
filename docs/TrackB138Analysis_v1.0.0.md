# Track B 수리 검증 · 138

등록 질문과 수학 명제 원문은 각 문제 JSON의 scope_audit에 고정했다. 아래 수학 논증 중 형식증명과 기호 인증서에 표시된 부분만 각 도구가 검사했다. 논문의 모형에 관한 결론이며 개별 임상 판단에 적용하지 않는다. 인용은 2026년 12월 22일 조회 기준이다.

<a id="VulvaCusp"></a>

## 전구세포 운명 지도의 분기 경계 · `quantifying-transitions-elegans-data-nalpcbi1009034`

[원논문](https://doi.org/10.1371/journal.pcbi.1009034) · [전문](https://pmc-oa-opendata.s3.amazonaws.com/PMC8195438.1/PMC8195438.1.xml) · [인용 24회](https://europepmc.org/article/MED/34061834) · [문제 분해 (로드맵)](../problems/quantifying-transitions-elegans-data-nalpcbi1009034.json)

PMC8195438 · Fig 2, Eqs 1–10, binary flip with cusp

발생 신호를 세 운명의 안정 상태와 연결하는 지형을 어떻게 구성하고 자료와 맞출 수 있는가?

VPC 세 운명, 두 신호, 시변 결합과 잡음, 학습·검증 자료를 아우르는 지형 구성법. x,y 전 평면, 중근과 y=0, 평활화와 매개변수 제한을 구분한다.

기존 모형 재검증과 평활화 오차 보정

접힘과 뾰족점이 겹치는 경계를 구했다. 계단 함수를 매끄럽게 바꾸면 평형의 수가 바뀌는 경계도 이동한다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/VulvaCusp.lean)　y 중근의 필요충분조건, x 중근의 매개화, 삼중근과 평활화된 식의 보정, 수직축 위치가 0이라는 주장의 반례.
- [수치·기호 검증 (SymPy)](../certificates/quantifying-transitions-elegans-data-nalpcbi1009034/verify.py)　두 다항식 판별식과 y축 충돌 예를 검산했다.
- 비공허성 사례　M=3, c=−4이면 y=5가 해다. a=−2, b=0에서 x=1은 뾰족점 모형의 평형이다.

**경계 조건.** 부록 [S1 식 48–53](https://pmc-oa-opendata.s3.amazonaws.com/PMC8195438.1/pcbi.1009034.s001.pdf)은 M>0과 분리 조건을 둔다. y=0과 M−√(−c)가 만나는 c=−M²는 제한을 풀 때 추가되는 경계다. 적합 범위의 반례로 쓰지 않았다. 접힘 두 근의 거리는 2√(−c)이고 a=b=0은 한 삼중근이다.

**평활화.** 각 y 근에서 w=χ(y)>0으로 나누면 a가 a+(1−w)/(2w)로 바뀐다. x 중근 조건은 보정된 a와 b가 −6x², 8x³인 것이다. 역으로 판별식이 0이면 보정된 a가 0일 때 x=0이고, 아니면 x=−3b/(4a보정)이다. 유한 기울기에서 w가 아무리 작아도 b≠0이면 x=0은 정확한 평형이 아니다. 아래쪽 가지에서도 w<1이면 b=0, −(1−w)/(2w)<a<0에서 세 근이 하나로 줄어든다. 따라서 본문 식 2를 평활화 뒤에 그대로 쓰는 것은 근사다.

시간 의존 신호와 확률 잡음 아래의 모수 추정 및 세 운명 검증 자료에 대한 재현이 남는다.

<a id="DermalDCGate"></a>

## 피부 수지상세포 이동과 T세포 활성 · `mathematical-modelling-initiation-dend-07150ijbs33412`

[원논문](https://doi.org/10.7150/ijbs.33412) · [전문](https://pmc-oa-opendata.s3.amazonaws.com/PMC6643141.1/PMC6643141.1.xml) · [인용 9회](https://europepmc.org/article/MED/31337970) · [문제 분해 (로드맵)](../problems/mathematical-modelling-initiation-dend-07150ijbs33412.json)

PMC6643141 · Mathematical model and Model parameters, Eqs 1–5

피부와 림프절의 수지상세포, 활성 T세포 수는 시간에 따라 어떻게 변하는가?

피부·림프절 수지상세포와 T세포의 시간 변화. 초기 0, 항원 기준 전후, 두 포화·활성 등호와 손실률, 전 시간 해석 및 실험 대조가 대상이다.

출판 수식 감사 및 수지 보정

식 4의 마지막 두 조건이 같은 부등식이다. 림프절이 가득 찬 뒤 이탈량만큼 보내면 이동 손실 때문에 세포 수가 감소한다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/DermalDCGate.lean)　두 값이 가능한 지점과 정의되지 않은 지점, 손실 포함 유입량의 필요충분조건 및 상한에서의 변화율을 증명했다.
- [수치·기호 검증 (SymPy)](../certificates/mathematical-modelling-initiation-dend-07150ijbs33412/verify.py)　가중 총량 수지, 두 이동률, 포화 보정과 증가율이 선형인 구간의 로지스틱 해를 검산했다.
- 비공허성 사례　조직 밀도와 기준 밀도가 1이고 림프절 밀도 1, 상한 2, δ=1/2, K₁=1이면 식 4가 1과 1/2를 함께 허용한다.

**분기.** [식 4 원본](https://pmc-oa-opendata.s3.amazonaws.com/PMC6643141.1/ijbsv15p1396i021.jpg)의 두 조건은 모두 Y<Ymax이다. 식 5도 Y가 활성 기준과 같을 때 값이 비어 있다. K가 위의 두 값이면 ρ=1/4에서 Y′은 1/4와 −1/8로 갈린다. 수치 예는 식의 정의역 시험이며 논문에서 적합한 시계열은 아니다.

**보정안.** 항원 기준까지 K₀를 쓰고 그 후 자유 유량은 K₁X(X/X*)^(log₂3)으로 둔다. X*>0일 때 X=0에서도 연속적으로 0이다. 포화면에서는 이 값과 δY/(1−ρ) 중 작은 것을 유량으로 둔다. Y′=min(자유 변화율,0)이므로 충분한 공급이 있어야만 정지한다. ρ=1이면 유입이 없고 Y′=−δY이다. 활성 기준 등호는 도달 시각에 포함한다고 따로 정할 수 있다. 증가율 적분을 A, 수용량을 L이라 하면 T₀>0의 해는 L/(1+(L/T₀−1)exp(−A))이다. T₀=0은 영해다.

원 구현의 분기 선택과 실측 대응, 항원 도달 이후 재진입을 포함한 전체 시간 경로를 확인해야 한다.

<a id="QuartetDesign"></a>

## 발생 계통도에서 구분 가능한 네 잎의 비율 · `reconstructing-lineage-trees-phenotypi-250313925`

[원논문](https://arxiv.org/abs/2503.13925) · [전문](https://arxiv.org/src/2503.13925) · [인용 5회](https://api.openalex.org/works/https://doi.org/10.48550/arxiv.2503.13925) · [문제 분해 (로드맵)](../problems/reconstructing-lineage-trees-phenotypi-250313925.json)

2503.13925 · Partition counts preceding Fig quartet_prop and Empirical vs. Theoretical Results

분열·분화로 생긴 계통을 복원할 때 네 잎의 관계를 집단 정보만으로 얼마나 판별할 수 있는가?

전구세포 분열·분화와 계통 복원. 독립 균등 k≥2, 유한 비복원, 불균등 집단 및 실제 표현형에 따른 추론을 구별한다.

부록 이론 비율 재검증과 표본설계 확장

독립 균등 추출에서는 네 집단에서만 최대 45/64에 이른다. 집단 크기가 같아도 비복원 표본에서는 이 값이 달라진다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/QuartetDesign.lean)　다섯 분할의 합, 모든 정수 k≥2의 엄격한 최댓값과 비복원 수치 비교를 증명했다.
- [수치·기호 검증 (SymPy)](../certificates/reconstructing-lineage-trees-phenotypi-250313925/verify.py)　두 집단부터 여덟 집단까지 순서가 있는 표본을 전수 계수해 각 분할수와 대조했다.
- 비공허성 사례　네 집단에서 R=45/64이다.

해결 가능한 분할은 두 쌍 또는 한 쌍과 서로 다른 둘이다. 독립 균등이면 순서 있는 표본 수 k⁴ 중 각각 3k(k−1), 6k(k−1)(k−2)개다. k=2,3을 직접 비교하고 k≥5에서는 z=k−5로 두면 64k³(45/64−R)=45z³+291z²+495z+249>0이다.

유한 집단 크기가 nᵢ일 때 비복원 분자는 Σᵢ<ⱼ C(nᵢ,2)C(nⱼ,2)+Σᵢ C(nᵢ,2)Σⱼ<ₗ,ⱼₗ≠ᵢ nⱼnₗ이며 분모는 C(Σnᵢ,4)이다. 안쪽 두 지수는 모두 i를 제외한다. 여덟 잎을 둘씩 나누면 (6+48)/70이다. 각 집단에 잎이 하나면 네 잎을 모두 뽑아도 알려진 분할이 0이다. 이 비율은 학습한 거리의 예측 정확도와 구별한다.

불균등 집단과 표현형 측정 오차를 포함하는 실제 계통 복원 및 분화 기전이 남는다.

<a id="PathReversalCost"></a>

## 줄기세포 분화 경로의 확률과 비가역성 · `cellular-development-follows-path-250408096`

[원논문](https://arxiv.org/abs/2504.08096) · [전문](https://arxiv.org/src/2504.08096) · [인용 5회](https://api.openalex.org/works/https://doi.org/10.48550/arxiv.2504.08096) · [문제 분해 (로드맵)](../problems/cellular-development-follows-path-250408096.json)

2504.08096 · Computational Reconstruction of Action, Fig entropy_production, trajectory loss derivation

유도만능줄기세포의 분화 경로 확률과 시간 역전으로 어떤 발달 원리를 추론할 수 있는가?

모든 경로와 부분 역전, 불완전한 표본과 모형분포, 확률 0 및 실제 발달 과정에서의 원리 유효성을 구분한다.

프리프린트 손실함수 재검증과 등식의 적용 조건

역전 쌍을 모두 포함한 평균은 음수가 될 수 없다. 한쪽 경로만 관측하면 음수가 가능하며 표본 손실과 모형 엔트로피도 다르다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/PathReversalCost.lean)　양의 확률을 갖는 임의의 유한 경로 집합에서 역전 평균의 부호와 한 경로 반례, 두 결과의 교차 엔트로피 차이.
- [수치·기호 검증 (SymPy)](../certificates/cellular-development-follows-path-250408096/verify.py)　확률비의 쌍별 항등식과 두 경로에서의 손실비를 검산했다.
- 비공허성 사례　두 경로의 확률을 1/4과 3/4로 두면 모두 양수다.

구간을 한 번 뒤집고 다시 뒤집으면 원래 순서다. 두 확률 p,q의 합산 기여는 (p−q)(log p−log q)로 음이 아니며 같을 때만 0이다. 고정 경로는 0이다. 한쪽만 0이면 양의 확률에서 반대로 가는 항이 무한대이고 둘 다 0이면 합산에서 제외한다. 역전 대상이 표본 밖이면 표본 내 합을 전체 발산으로 읽을 수 없다.

모형 확률이 3/4, 1/4이고 두 경로가 한 번씩 관측되면 경험 손실에서 모형 엔트로피를 뺀 값은 log(3)/4이다. 논문의 표본 대체를 정확한 등식으로 쓸 때는 왼쪽을 경험분포와 모형의 교차 엔트로피로 바꿔야 한다. 관측 손실을 줄이는 것만으로 모든 경로의 작용이 동시에 최소화되지는 않는다.

 실제 세포 표본이 모형 분포를 대표하는지와 발달 원리의 생물학적 유효성은 미해결이다.

<a id="ProgenitorFlux"></a>

## 혈관 전구세포의 이동과 증식이 만드는 무늬 · `migration-proliferation-drive-emergenc-3934mbe2024295`

[원논문](https://doi.org/10.3934/mbe.2024295) · [전문](https://pmc-oa-opendata.s3.amazonaws.com/PMC11556463.1/PMC11556463.1.xml) · [인용 0회](https://europepmc.org/article/MED/39483091) · [문제 분해 (로드맵)](../problems/migration-proliferation-drive-emergenc-3934mbe2024295.json)

PMC11556463 · Eqs 1–9 and Fig 2, migration and contact inhibition

혈관 전구세포의 공간 무늬를 이동·증식·분화가 각각 얼마나 설명하는가?

50×50 격자, z=9, 세 종류 밀도와 이동·증식·분화, 특이·비특이 접착 및 공간적 분리의 상대 기여를 구분한다.

접촉 억제식의 조건부 보존성 감사

위치별 이동계수를 차분 밖에 두면 이동만으로 총량이 늘 수 있다. 이 효과를 실제 증식과 분리할 수 있다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/ProgenitorFlux.lean)　두 점의 총량 보존 필요충분조건과 대칭 계수의 보존·제곱합 소산, 분화 항 소거를 증명했다.
- [수치·기호 검증 (SymPy)](../certificates/migration-proliferation-drive-emergenc-3934mbe2024295/verify.py)　이웃 수가 8인 내부 격자에서 인접 두 점의 총량 변화와 보정된 쌍의 수지를 검산했다.
- 비공허성 사례　밀도 1과 0, 이동계수 7/9와 8/9인 쌍의 총 변화율은 1/9이다.

식 4와 5를 출발 격자점마다 J를 정하는 형태로 읽었다. J₀=1로 시간을 재면 내부의 인접한 두 점만 꽉 찬 경우 두 점은 각 −7×7/9, 공통 이웃 네 곳은 각 2×7/9, 나머지 여섯 곳은 각 8/9를 얻는다. 합은 2/3이다. 다른 세포가 없을 때 식 6도 같다. 항상 일정한 J를 쓰는 경우에는 이 반례가 적용되지 않는다.

양방향이 공유하는 계수 (Jᵢ+Jⱼ)/2를 쓰면 쌍별 합은 0이고 제곱합 절반의 변화는 −(Jᵢ+Jⱼ)(Xᵢ−Xⱼ)²/2이다. 계수가 음이 아니면 무늬 대비를 줄인다. 분화 항은 세 종류를 합치면 사라진다. 따라서 무유출 조건에서 질량 변화와 대비 변화를 별도로 대조할 수 있다.

실제 코드의 계수 배치와 경계 조건, 접착 및 분화 변화를 포함한 최종 무늬별 기여율은 남는다.

<a id="RegenerationDrift"></a>

## 반복 재생에서 줄기세포 계통 빈도의 변화 · `somatic-variant-tracking-reveals-oligoclonal-13619026003096`

[원논문](https://doi.org/10.1186/s13619-026-00309-6) · [전문](https://pmc-oa-opendata.s3.amazonaws.com/PMC13824067.1/PMC13824067.1.xml) · [인용 0회](https://europepmc.org/article/MED/43120178) · [문제 분해 (로드맵)](../problems/somatic-variant-tracking-reveals-oligoclonal-13619026003096.json)

PMC13824067 · Fig 4B–G, Fig 5, Wright–Fisher variance and statistical analysis

플라나리아가 반복 재생할 때 체세포 계통의 유전적 구성은 어떻게 달라지는가?

중립 표본추출, 모든 초기 빈도와 반복 횟수, 유효 크기와 실제 세포 수, 이형접합 표지, 꼬리와 인두 및 관측 자료의 적합을 구분한다.

관측 논문의 중립모형 재검증과 임의 횟수로의 확장

중립 재추출에서는 평균 빈도가 보존되고 다양성은 매회 1−1/N배가 된다. 작은 유효 크기는 변동을 키우지만 중립 고정 확률은 그대로다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/RegenerationDrift.lean)　조건부 이차 모멘트로부터 임의 횟수의 다양성·분산, 유효 크기 식별성과 이형접합 환산, 내부 빈도 하한을 증명했다.
- [수치·기호 검증 (SymPy)](../certificates/somatic-variant-tracking-reveals-oligoclonal-13619026003096/verify.py)　N=1,2,6,8,13에서 이항 가중치와 7단계 전이행렬을 직접 계산했다.
- 비공허성 사례　계통 빈도 1/2와 N=8에서 한 주기 분산은 1/32이다.

N은 정수인 등기여 모형에서 먼저 해석한다. 다음 빈도의 조건부 평균은 p이고 제곱평균은 p²+p(1−p)/N이다. 전기대값을 취하면 t회 후 E[pₜ(1−pₜ)]=(1−1/N)ᵗp₀(1−p₀), 분산은 초기 다양성에서 이 값을 뺀 양이다. N≥2이면 첫 회 이후 내부 상태의 다양성이 (N−1)/N² 이상이므로 내부에 남을 확률은 기하급수로 사라진다. 0과 1은 흡수 상태이고 평균이 일정하므로 1에 도달할 확률은 p₀이다. N=1에서는 첫 회에 결정된다.

이형접합 표지의 대립유전자 빈도 p/2는 분산이 1/4이다. 초기 빈도가 0 또는 1이면 분산만으로 N을 식별할 수 없다. 논문 그림 4의 유효 크기 추정값을 조직의 실제 줄기세포 수와 동일시하지 않았다.

관측 자료에서의 크기 추정과 신뢰구간, 꼬리와 인두의 재표집 차이 및 실제 기전은 남는다.
