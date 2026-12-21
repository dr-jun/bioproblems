# Track B 35차 수리 검증

이 문서는 원문 질문과 해석 논증을 잇는다. 원문 질문, 명제, 출처, 검토 범위와 파일 해시는 각 문제 JSON의 scope_audit에 보관했다. 형식증명에 적은 범위만 Lean으로 검사했다. 나머지 분석과 수치 예의 역할은 따로 명시했다. 모델상 결과로 임상 선택을 권하지 않는다. 인용은 2026년 12월 21일 NIH iCite와 OpenAlex 기준이다.

<a id="TumourTransportThreshold"></a>

## 영양분 수송이 종양 모양을 안정시키는 조건 · `cahn-hilliard-darcy-tumour-growth-150800437`

[원논문](https://arxiv.org/abs/1508.00437) · [전문](https://arxiv.org/src/1508.00437) · [인용 212회](https://openalex.org/W2594425100) · [문제 분해 (로드맵)](../problems/cahn-hilliard-darcy-tumour-growth-150800437.json)

arXiv 1508.00437, Linear Stability Analysis, shapeperturbation:ODE, K1computed, criticalA:specificchoice and signXY

주어진 구형 선형화에서 2·3차원 모드에 대한 임계식과 활성 수송에 따른 안정 영역의 이동을 검토한다. F₀ 생략과 유지, 0<q≤13 및 논문의 수치 조건을 구분한다.

3차원에서 화학주성 계수가 0.3일 때 활성 수송 효과가 원문과 반대로 나타난다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/TumourTransportThreshold.lean) 범위는 인쇄 임계값 잔차, 보정값, 베셀 비의 조건부 환원과 수송 효과 부호이다.
- [수치·기호 검증 (SymPy)](../certificates/cahn-hilliard-darcy-tumour-growth-150800437/verify.py) 범위는 두 차원별 중립식, 부호 반전과 세 반경에서의 베셀 비이다.

**반증 대상.** arXiv 판본의 활성 수송 절에서 논문이 그림에 쓴 F₀=0 근사를 그대로 사용한다. 저자는 3차원에서 χ=0.3이면 수송을 키울수록 안정 성장 범위가 커진다고 했다. 이 방향은 논문 자체의 상대 변형 방정식과 반대다.

**중립 조건의 복원.** C=Λ=σ∞=1로 두고 w=1+2λ, m=l+d−2, l≥1로 쓴다. shapeperturbation:ODE의 F₁ 계수는 q^(−m−1)[lχ−(l+mD)P]다. K1computed의 F₁=−w q^(m+1) C_d Z를 대입해 성장률을 0으로 놓으면

A_c = A_surface + dw C_d [ ((1+dD/l)P−χ)/(Dq) + Z(χ−(1+mD/l)P) ].

A_surface는 2차원에서 βγ(l²−1)/q³, 3차원에서 3βγ(l+2)(l−1)/(2q³)다. 3차원 두 번째 괄호는 1+D+D/l이어야 한다. 인쇄된 1+D−D/l을 쓰면 정지점에서조차 성장률 잔차가 2w C₃ Z D P다. Y의 베셀 함수 차수 7/5도 바로 위 l+3/2에 l=2를 대입한 7/2와 불일치한다.

**논문 예의 전 구간.** D=1, l=2, P=1/10에서 수송에 의한 이동은 dw C_d(1/q−Z)((d+2)/20−χ)다. ν=d/2라 쓰면 [베셀 점화식](https://dlmf.nist.gov/10.29)에 의해 qZ=I_(ν−1) I_(ν+1)/I_ν²이다. [수정 베셀 방정식](https://dlmf.nist.gov/10.25)으로 T=I_ν²−I_(ν−1) I_(ν+1)의 도함수를 정리하면 (q²T)′=2q I_ν²이다. 원점 적분상수는 0이다. 양의 급수 계수로 I_ν(s)/s^ν가 엄격히 증가하므로 0<T<I_ν(q)²/(ν+1)이다. 따라서 ν/(ν+1)<qZ<1이다. C_d는 원문의 양의 분모식으로 0<q≤13에서 양수다.

2차원에서는 χ=1/5, 3차원에서는 χ=1/4가 정확한 경계다. 경계에서 수송 효과는 사라지고 그 아래에서는 안정 영역이 커지며 그 위에서는 작아진다. 특히 3차원 χ=3/10에서 실제 이동은 음수인데 인쇄식은 3qY>1이라 양수다. 이 부호 반전은 전 구간에서 성립한다. 유한 외곽의 정확한 F₀=−F₁/R^(2l+d−2)를 유지하면 성장률에 그 항과 바뀐 F₁이 들어간다. 위 임계값은 저자의 생략 조건에 한정하며 전체 경계의 비선형 안정성에 대한 주장이 아니다.

<a id="DoxorubicinOccupancy"></a>

## 독소루비신의 DNA 결합과 조직 간 농도 비교 · `multiscale-physiologically-based-pharm-s1109501824568`

[원논문](https://doi.org/10.1007/s11095-018-2456-8) · [전문](https://pmc-oa-opendata.s3.amazonaws.com/PMC6533104.1/PMC6533104.1.xml) · [인용 40회](https://icite.od.nih.gov/api/pubs?pmids=29987398) · [문제 분해 (로드맵)](../problems/multiscale-physiologically-based-pharm-s1109501824568.json)

PMC6533104, (3)–(9), (12), heart and tumour simulations

총 세포 내 농도에서 자유형과 DNA 결합형을 구하고 조직 간 차이와 독성의 관계를 검토한다. 혈중 유입과 조직 수송, 세포 독성은 별도 단계다.

총농도가 같아도 DNA 결합량이 달라질 수 있다. 정맥 귀환식에는 모든 조직의 기여가 필요하다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/DoxorubicinOccupancy.lean) 범위는 결합식의 엄격한 단조성, 점유율 부등식, 두 장기 유량 보정이다.
- [수치·기호 검증 (SymPy)](../certificates/multiscale-physiologically-based-pharm-s1109501824568/verify.py) 범위는 이차근과 기울기, 동일 총량의 두 분할과 정맥 귀환이다.

식 (7)의 T는 세포 내 총농도, x는 자유형, n은 DNA 결합 자리 농도, K>0은 해리 상수다. 평형 결합량은 nx/(K+x)이고 T=x+nx/(K+x)다. 우변은 0에서 출발해 무한대로 엄격히 증가한다. 음이 아닌 유일근은 [T−n−K+√((T−n−K)²+4KT)]/2이며 T=0에서도 유효하다. T>0에서 결합분율이 p 이상일 필요충분조건은 p(K+x+n)≤n이다. x가 커질 때 같은 조직의 분율은 감소한다. T=0에서 분율은 정의되지 않고 부등식의 교차곱만 성립한다.

총농도가 2이고 K=1일 때 n=2와 n=9/2이면 자유형은 각각 1, 1/2이다. 따라서 조직 총농도가 일치해도 결합량이나 자유형 노출이 일치하지 않는다. 식 (5)의 정맥 귀환 항은 여러 장기가 있으면 장기별 유량을 합해야 한다. 두 조직의 유량이 p,q이고 유출 농도가 b,c라면 하나만 읽었을 때 qc가 빠진다. p=q=b=c=1이면 그 차이는 1이다. 기호상 합의 생략일 수 있고 실제 계산 구현은 확인하지 않았다.

세포 독성과 심장 독성의 정량적 기전 및 조직별 약물 분포 재현은 남는다.

<a id="CsfDepotRecovery"></a>

## 피하 투여 약물의 흡수 손실과 생체이용률 · `pharmacokinetic-dynamic-modelling-csf-18617424682932`

[원논문](https://doi.org/10.1186/1742-4682-9-32) · [전문](https://pmc-oa-opendata.s3.amazonaws.com/PMC3507764.1/PMC3507764.1.xml) · [인용 28회](https://icite.od.nih.gov/api/pubs?pmids=22846180) · [문제 분해 (로드맵)](../problems/pharmacokinetic-dynamic-modelling-csf-18617424682932.json)

PMC3507764, (3)–(9), Fig. 3 and Discussion

유한 주입과 일시 주입의 흡수율, 용량별 손실 및 하류 약효와 치료 일정 최적화를 구분한다.

흡수량의 닫힌식을 구했다. 손실이 있을 때 같은 모양의 주입에서 생체이용률은 용량에 따라 증가한다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/CsfDepotRecovery.lean) 범위는 회수 함수 도함수, 주입 중 유량 항등식, 한계 회수율 증가이다.
- [수치·기호 검증 (SymPy)](../certificates/pharmacokinetic-dynamic-modelling-csf-18617424682932/verify.py) 범위는 두 극한, 볼록성, 손실이 없는 경계와 분할 예이다.

식 (4)–(6)의 피하 두 구획을 x,y로 두면 x′=u−kx−Vx/(K+x), y′=k(x−y)다. k,K>0, V≥0이다. 중앙으로 도달하는 양은 ∫ky이다. 일시 주입 D에서 시작하면 x가 적어도 지수적으로 감소하고 y도 0으로 간다. 따라서 중앙 도달량은 ∫kx이고

A(D)=D−(V/k) log(1+kD/(kK+V))

이다. 실제로 A′(x)x′=A′(x)u−kx다. 초기값 0이고 유한 시간에 끝나는 일반 주입에서도 ∫ky=∫A′(x)u이다. V>0이면 A′는 엄격히 증가한다. 따라서 일시 주입의 비율 A(D)/D는 D>0에서 엄격히 증가하며 0 쪽 극한은 kK/(kK+V), 무한대 극한은 1이다. V=0이면 항상 1이다.

같은 모양 u=Dg, g≥0, ∫g=1에서 누적 주입량이 양수인 시점부터 큰 D일수록 x가 엄격히 크다. 두 x의 차에 평균 기울기를 적용하면 양의 적분인자로 바로 확인된다. 따라서 ∫A′(x)g도 V>0에서 엄격히 증가한다. x(t)≤∫₀ᵗu이므로 이 비율은 A(D)/D 이하이다. 이 결론은 하류 혈중 농도나 임상 이득의 단조성을 보장하지 않는다.

약력학과 전체 투여 일정 최적화는 남는다.

<a id="CollectiveMigrationMemory"></a>

## 암세포의 군집 이동과 방향 기억 · `individual-based-model-collective-s4154001700063`

[원논문](https://doi.org/10.1038/s41540-017-0006-3) · [전문](https://pmc-oa-opendata.s3.amazonaws.com/PMC5460121.1/PMC5460121.1.xml) · [인용 23회](https://icite.od.nih.gov/api/pubs?pmids=28649432) · [문제 분해 (로드맵)](../problems/individual-based-model-collective-s4154001700063.json)

PMC5460121, (1)–(4b), confluent migration and treatment comparisons

쌍별 힘, 절단 거리와 방향 기억, 잡음의 영향을 포함한다. 평균 이동과 개별 속력 및 세포층의 빈틈 폐쇄를 구분한다.

두 세포가 압축됐을 때 처음에 빨라지는 경계를 계산했다. 세포 간 인력만으로도 가속하는 배치가 있다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/CollectiveMigrationMemory.lean) 범위는 힘의 최솟값, 유한 집단 힘 소거, 초기 가속과 진동 조건이다.
- [수치·기호 검증 (SymPy)](../certificates/individual-based-model-collective-s4154001700063/verify.py) 범위는 평형 기울기와 선형 특성식, 평균 기억의 해이다.

잡음이 없는 두 세포에서 처음의 방향 기억이 0이고 거리 r가 절단 반경 안에 있다고 하자. z=exp(−a(r−r_c)), F=2F₀(z²−z), r′=2(F+m), τm′=A₀F−m이다. 압축 상태 z>1에서 각 세포의 초기 속력 미분은 F[A₀/τ−4aF₀z(2z−1)]이다. 따라서 대괄호의 부호가 가속 여부를 정확히 정하고 등호에서는 순간 가속이 0이다. 기억이 없는 식 (3)도 인력 구간 0<z<1/2에서는 속력이 증가한다. 예로 a=r_c=F₀=1, σ=3, r=1+log 4라면 이 범위에 있다. 그러므로 모의실험에서 관찰된 감속을 모든 초기 배치로 일반화할 수 없다. 절단점은 힘이 0으로 불연속적으로 바뀌므로 미분식에서 제외한다.

r_c 주변 상대 운동의 선형식은 τλ²+(1+τh)λ+h(1+A₀)=0이며 h=4aF₀다. (1−τh)²<4A₀τh이면 감쇠 진동이다. 한편 임의의 유한 집단에서 충돌하지 않는 경로의 쌍별 힘은 반대칭이라 합이 0이다. 외력이 없으면 평균 기억은 초기값의 exp(−t/τ)배다. 잡음이 중심화되어 있으면 기댓값 차원에서 같은 결론이다. 평균 위치의 이동과 개별 속력의 평균은 다르다. 백색잡음 경로의 순간 속력은 여기에 사용하지 않았다.

다세포 확률 과정에서 이동 전선과 빈틈 폐쇄의 전체 분류는 남는다.

<a id="TumourFrontAsymptotics"></a>

## 종양 경계 속도가 차원에 따라 수렴하는 속도 · `understanding-boundary-propagation-speeds-tumo-191011502`

[원논문](https://arxiv.org/abs/1910.11502) · [전문](https://arxiv.org/src/1910.11502) · [인용 12회](https://openalex.org/W3168771904) · [문제 분해 (로드맵)](../problems/understanding-boundary-propagation-speeds-tumo-191011502.json)

arXiv 1910.11502, analytical solutions, three-zone ansatz, rel:2d3, rel:3d3, frel1, frel3

세 영역 해의 큰 R₁ 극한에서 차원 1·2·3별 속도 수렴률을 판정한다. 양의 외피, 퇴화 경계와 양의 가지가 없는 경우, 한계 속도와 첫 계수를 모두 확인한다.

경계 속도의 수렴이 1차원에서는 지수적이고 2·3차원에서는 대수적이다. 임계 경계에서는 첫 항이 사라진다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/TumourFrontAsymptotics.lean) 범위는 1차원 오차의 인수분해, 껍질과 속도 오차 극한의 합, 일반·임계 계수 부호이다.
- [수치·기호 검증 (SymPy)](../certificates/understanding-boundary-propagation-speeds-tumo-191011502/verify.py) 범위는 베셀 비와 접합 조건의 2차 전개, 두 차원에서 첫 비영 계수이다.

**원문과 증명 범위.** 속도 수렴률은 세 영역 자유경계 모형의 안쪽 반경 r=R₁에 대한 명제다. 원래의 점근 결과를 재검증하고, 원문에서 명시하지 않은 첫 오차 계수와 임계 경우를 보충한다. 압축성 세포밀도 모형의 수치 모사와 두 모형 사이의 극한 수렴은 이 명제와 구분한다.

**정확한 식.** q=√C_z>0, T=√(2C_p C_S)>0, k=d−1, ν=(k−1)/2, h=R₂로 두자. 식 frel1, frel3 및 1차원 경계 유속을 통일하면

- v(s)=[q I_(ν+1)(r/q)/I_ν(r/q)+∫₀ˢ(1+t/r)^k dt]/(1+s/r)^k.
- L(R)=q K_ν(R/q)/K_(ν+1)(R/q).
- q²+∫₀ʰ v(s)ds+L(r+h)v(h)=T²/2,  R′=v(h).

실제로 v=−C_S W′는 외피에서 v′=1−kv/(r+s)를 만족한다. 안쪽에서의 W는 C_p−C_z/C_S이고 바깥 감쇠해에서는 C_S W(R)=L(R)v(h)이다. 따라서 위 식은 두 접합식을 적분한 결과다. k=0일 때 I 비는 tanh(r/q)이고 K 비는 1이다.

**근의 존재.** 큰 r에서 v는 증가한다. k>0일 때 v/(r+s)는 초기 비와 1/(k+1)의 볼록결합이기 때문이다. v(0)→q>0이므로 가능한 h≥0은 유계다. [수정 베셀 함수의 큰 인수 전개](https://dlmf.nist.gov/10.40)에서 L→q, L′=O(r⁻²)이므로 접합식 좌변은 모든 가능한 h에서 충분히 큰 r에 대해 엄격히 증가한다. 극한은 (h+2q)²/2이다. T>2q이면 유일한 양의 근이 존재하고 T<2q이면 큰 r에서 해당 가지가 없다. T=2q이면 h=0에서의 좌변은 k>0일 때 2q²−kq³/r+O(r⁻²)이고 k=0일 때 q²(1+tanh(r/q))이므로 여전히 양의 근이 존재한다.

**수렴 차수.** 1차원에서는 (v(h)+q)²=T²−q² sech²(r/q)이다. 따라서 T−q−v(h)는 (2q²/T) exp(−2r/q)와 점근적으로 같다. k=1,2에서 같은 베셀 전개를 쓰면

- v(0)=q−kq²/(2r)+k(k−2)q³/(8r²)+O(r⁻³).
- L(R)=q−kq²/(2R)+k(k+2)q³/(8R²)+O(R⁻³).
- 유계 s에서 v(s)=s+q−k(s+q)²/(2r)+O(r⁻²).

접합식에 대입하면 h=T−2q+k(T³−2q³)/(6Tr)+O(r⁻²)이다. 이 근사식의 잔차가 O(r⁻²)이고 좌변 도함수가 T로 수렴하므로 평균값 정리로 실제 오차도 같은 차수다. T>2q에서

R′=T−q−k(T−2q)(2T²−2Tq−q²)/(6Tr)+O(r⁻²).

1/r의 계수는 엄격히 음수다. T=2q에서는 상쇄가 일어난다. 이때 한 차수 더 대입하면 h=kq²/(2r)+3k²q³/(16r²)+O(r⁻³), R′=q−k(3k+4)q³/(16r²)+O(r⁻³)이다. 양의 한계 속도에서 R과 r의 비는 1로 간다. 이로써 두 고차원에서 임계값을 포함한 대수적 수렴과 1차원의 지수적 수렴이 구분된다. 베셀 전개와 근 존재 논증은 위의 수학 논증에 의존한다.

<a id="RadiationCompartmentResonance"></a>

## 방사선 치료 뒤 종양 부피의 세 구획 계산 · `kinetic-modeling-tumor-regression-s1297601800967`

[원논문](https://doi.org/10.1186/s12976-018-0096-7) · [전문](https://pmc-oa-opendata.s3.amazonaws.com/PMC6307263.1/PMC6307263.1.xml) · [인용 1회](https://icite.od.nih.gov/api/pubs?pmids=30587218) · [문제 분해 (로드맵)](../problems/kinetic-modeling-tumor-regression-s1297601800967.json)

PMC6307263, (1)–(4) and CBCT volume comparison

일별 선형 방정식과 반복식의 일치 여부를 중복 지수와 무조사일까지 포함해 확인한다. 부피 자료의 개별 환자 예측은 구분한다.

사멸률의 부호와 죽은 세포 유입식의 계수를 수정하고 중복 지수에서도 유효한 해를 구했다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/RadiationCompartmentResonance.lean) 범위는 인쇄식 반례, 중복 지수의 도함수, 세 구획 총합 보존식이다.
- [수치·기호 검증 (SymPy)](../certificates/kinetic-modeling-tumor-regression-s1297601800967/verify.py) 범위는 세 지수가 다를 때와 일치할 때의 해, 이중근 극한이다.

식 (1)을 그대로 읽으면 A=δmᵤ−γᵤ, B=(1−δ)mᵤ, C=mᵥ−mₐ−γᵥ, j=mₐ+γᵥ, d=−γw이다. 식 (2) 아래 C는 mₐ를 더했고, 식 (2)–(3)의 사멸세포 유입에는 mₐ 대신 mᵥ를 썼다. 무조사일에 mᵥ=2, mₐ=1, (u,v,w)=(0,1,0)이면 원 방정식의 (v′,w′)=(1,1)과 인쇄식의 (3,2)가 다르다. 올바른 합의 미분은 mᵤu+mᵥv−γw w다.

E(a)=exp(at), L(a,b)=(E(a)−E(b))/(a−b), H(a,b,c)=(L(a,c)−L(b,c))/(a−b)로 두면 한 구간의 해는

- u=E(A)u₀
- v=E(C)v₀+Bu₀L(A,C)
- w=E(d)w₀+γᵤu₀L(A,d)+jv₀L(C,d)+jBu₀H(A,C,d).

L은 두 지수의 합성곱이고 H는 세 지수의 합성곱이다. 적분 순서를 바꿔도 같아 대칭이다. 같은 인수가 둘이면 L(a,a)=tE(a), H(a,a,c)=[tE(a)−L(a,c)]/(a−c)이고 셋이면 H(a,a,a)=t²E(a)/2다. 따라서 모든 일치 경우에서 연속이며 해를 이어 붙일 수 있다. 식 (5)의 인쇄식은 절대오차 평균의 제곱근이다. 단일 오차 4에서는 2로, 제곱평균제곱근 4와 다르다. 최소제곱을 의도했다면 절댓값 대신 제곱을 넣어야 한다.

환자별 재적합과 영상 예측의 정확도는 남는다.

<a id="HypoxiaRedoxCompatibility"></a>

## 난소암 저산소 모형에서 정상상태가 존재하는 조건 · `mathematical-cysteine-driven-metabolic-adapt-eering13030300`

[원논문](https://doi.org/10.3390/bioengineering13030300) · [전문](https://pmc-oa-opendata.s3.amazonaws.com/PMC13024212.1/PMC13024212.1.xml) · [인용 0회](https://icite.od.nih.gov/api/pubs?pmids=41899831) · [문제 분해 (로드맵)](../problems/mathematical-cysteine-driven-metabolic-adapt-eering13030300.json)

PMC13024212, (3)–(7), (11)–(12), §6.5–6.6 (18)–(19)

고정된 외부 공급과 모든 H∈[0,1]에서 정상해의 존재와 안정성 및 분기 여부를 분석한다. 양·영 공급과 기울기 일치, 수치적 연속 추적과 진짜 평형을 구분한다.

두 생성률이 일치할 때만 정상해가 있다. 영 고윳값만으로 정상해의 존재를 확인할 수 없다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/HypoxiaRedoxCompatibility.lean) 범위는 모든 저산소 수준 및 고립된 한 점에서의 일치 조건과 반례이다.
- [수치·기호 검증 (SymPy)](../certificates/mathematical-cysteine-driven-metabolic-adapt-eering13030300/verify.py) 범위는 다섯 변수 전체의 특성식과 평형 곡선이다.

**모든 고정 H에서의 조건.** kC,kR,kS,kA,d,KG,KS,kROS,VG,VS가 양수이고 외부 공급과 증폭 계수는 비음수라고 하자. 식 (3)의 소비 함수는 0에서 시작해 무한대로 증가하고 기울기는 kC 이상이다. 유일한 정상 기질 농도 c≥0이 존재하고 C(t)는 c로 지수 수렴한다. 고정 공급에서 c는 H에 무관하다. J=VG c/(KG+c), b=kROS, P=(1+αH)J, Q=(1+βH)b라 쓴다.

식 (4)와 (5)를 빼면 제거항이 완전히 소거된다. 평형 필요충분조건은 P=Q이다. 성립하면 G>0을 자유롭게 택해 R=Q/(kR G), S=VS c/[kS(KS+c)], A=[kA,O G(1−H)+kA,S S]/kA,d로 놓는다. 야코비 행렬은 블록 삼각이며 고윳값은 기질 방정식의 음의 기울기, 0, −kR(G+R), −kS, −kA,d이다. 영 고윳값 하나만으로 평형의 존재가 따라오지는 않는다.

- J=b와 α=β가 동시에 성립할 때만 모든 H에서 평형족이 있다.
- αJ=βb이고 J≠b이면 해가 없다. 기울기가 다르면 H=(b−J)/(αJ−βb)만 가능하며 0과 1을 포함한 구간 안인지 확인한다. 공급이 0이면 J=0<Q다.
- 예로 유입 2, 모든 소비 모수와 b가 1이면 c=1이다. H=0에서 J=1/2, Q=1로 어떤 G,R도 평형이 아니다. 이는 방정식상의 반례이며 논문의 실제 적합값을 대입한 결과는 아니다.

**궤적.** G−R=(P−Q)t+상수+지수적으로 줄어드는 항이다. 각 변수의 증가율은 위로 유계이고 영점에서 비음수다. P>Q이면 G가 무한히 커지며 R′≤Q−MR가 임의의 큰 M에 대해 결국 성립해 R→0이다. P<Q이면 반대다. P=Q이면 G−R→δ이고 R′=Q−kR R(R+G−R)이다. 충분히 큰 시간에 δ±ε로 양쪽에서 비교하면 양의 이차근으로 수렴한다. ε→0으로 보내면 선택된 R은 (√(δ²+4Q/kR)−δ)/2다. 따라서 정상해가 있는 곳에서는 횡방향 고윳값이 허수축을 건너지 않지만, 이 사실만으로 모든 H에서 정상상태를 추적했다고 판정할 수 없다.

원 논문의 실제 적합 모수와 조건별 공급량에서 정상해 추적 결과가 재현되는지는 남는다.

<a id="LiouvilleTreatmentRegularity"></a>

## 식도암 치료 모형에서 투약이 바뀔 때 해의 매끄러움 · `liouville-dynamical-control-framework-oesoph-1098rsos261866`

[원논문](https://doi.org/10.1098/rsos.261866) · [전문](https://pmc-oa-opendata.s3.amazonaws.com/PMC13714371.1/PMC13714371.1.xml) · [인용 0회](https://icite.od.nih.gov/api/pubs?pmids=42953350) · [문제 분해 (로드맵)](../problems/liouville-dynamical-control-framework-oesoph-1098rsos261866.json)

PMC13714371, (2.1)–(2.4), Theorem 2.1, Propositions 5–10, synthetic control experiments

본래 제어 공간과 비음수 초기값을 보존한다. 개별 궤적의 정칙성, 집단 수송의 경계, 추정과 제어 성능을 구분한다.

허용된 계단 제어에서는 기울기가 뛰며, 전 경계에 0을 요구하면 일부 허용 초기밀도와 충돌한다.

- [형식증명 (Lean 4)](../lean/BioProblems/Proofs/LiouvilleTreatmentRegularity.lean) 범위는 전환 구간의 미분, 기울기의 불연속, 경계 극한 모순 및 성장률 환산이다.
- [수치·기호 검증 (SymPy)](../certificates/liouville-dynamical-control-framework-oesoph-1098rsos261866/verify.py) 범위는 접합 해와 도함수의 차이, 단위 변환이다.

식 (2.3)의 허용 초기값에서 암세포를 0, 첫 제어를 0으로 두면 면역세포만 y′=j+u−dy로 남는다. j=d₁, d=d₄>0, u=ν₂u₂다. 허용 제어 u₂를 시간 구간 내부에서 0에서 D₂>0으로 한 번 올린다. 전환 시각을 원점으로 옮기고 그때의 값을 z라 하면 양쪽 해는 (j+u)/d+[z−(j+u)/d]exp(−dt)다. 왼쪽 초기 구간을 j/d에서 시작하면 전 구간 비음수다. 한쪽 기울기 차이가 ν₂D₂>0이므로 정리 2.1의 C¹ 주장은 거짓이다. 전환점에서 제어값 하나만 고쳐도 차이는 사라지지 않는다.

원래의 유계 가측 제어에서는 시간에 가측이고 상태에 국소 Lipschitz인 벡터장에 대한 적분 방정식을 쓴다. 암세포는 0과 초기값·수용량 중 큰 값 사이에 있고 면역세포는 y′≤d₁+ν₂D₂+d₂y이다. 유한 시간에 해가 유계이므로 거의 모든 곳의 미분이 유계인 유일한 절대연속 해를 얻는다. 연속 제어에서는 C¹까지 얻는다. 또한 (2.2)의 성장률은 변환한 수용량 M₁L과 함께 k̄₁/M₃가 된다. M₁=2, M₃=k̄₁=L=y₁=1에서 인쇄식의 성장항은 1, 실제는 1/2이다.

명제 5에도 경계 호환성이 필요하다. 유계 직사각형에서 초기 균일밀도 1/|Ω|는 H¹이지만 경계값이 양수다. 양의 시간에 전 경계에서 0이고 시간에 대해 H¹ 연속이면 연속인 경계 추적 사상의 결과도 시간에 연속이다. 경계 평균의 우극한 0이 초기 양의 값과 모순이다. 특성선이 경계에 도달하지 않는 내부 지지의 매끄러운 밀도라면 유한 시간 동안 흐름의 역상과 야코비 행렬식으로 밀도를 운반해 이 충돌을 피할 수 있다. 일반적인 유출입 경계와 논문 수치 예의 최적성은 별도다.

일반 경계에서의 밀도 추정과 합성 자료에 대한 치료 전역 최적성은 남는다.
