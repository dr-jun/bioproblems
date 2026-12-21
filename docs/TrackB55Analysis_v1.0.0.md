# Track B 55 | 원문 대조와 수학 논증

등록 당시의 질문, 수학 명제, 필수 분기를 각 레코드에 보존했다. 분석은 인용된 판본의 수학 모형 범위에 한정한다. 형식증명과 인증서가 맡은 범위는 별도로 기재했다.

## 금 나노입자의 크기·전하와 피부 투과 저항 · size-surface-charge-gold-01038srep45292

**부분 해결**  [원문](https://doi.org/10.1038/srep45292) · PMC5368607, Eqs 1–5, Figs 6–7 and Table 2

**등록 범위** Neutral 2–5 nm and both charged 3 nm coated particles, diffusion and free-energy profiles, resistance, transport and mechanistic claims in the simulated membrane.

3 nm 중성 입자의 투과율은 표의 ± 범위 안에서 음전하 입자보다 3×10¹⁴배, 양전하 입자보다 7×10¹⁴배 이상입니다. 투과율만으로 확산과 자유에너지의 기여를 분리할 수 없습니다.

Let g=ΔG/(RT), and assume a positive finite force covariance integral and positive finite integrated resistance. At every depth the local resistance e^g/D is unchanged by g→g+z and D→D exp(z) for any bounded smooth z vanishing at the outside reference. Conversely equality of local resistances forces exactly this change. Even the entire resistance profile therefore has a functional ambiguity. The first variation of log P is the average of δlog D−δg with weights proportional to resistance, by differentiation under a bounded perturbation. This locates the dominant barriers without identifying either component from P alone. In particular a negative interior ΔG by itself cannot settle the ordering.

In cm/s the neutral intervals are [0.792,1.040], [0.487,0.703], [0.128,0.240], [0.082,0.206]. The upper endpoints for 3 nm anionic and cationic particles are 1.233×10⁻¹⁵ and 6.417×10⁻¹⁶ respectively. Comparing the lower neutral bound to those endpoints proves the quoted ratios. These are simulation estimates on a lipid bilayer.

**오식·해석 감사** 표 중심값은 크기에 따라 감소하지만 4 nm와 5 nm 범위가 겹칩니다. ± 범위를 독립적인 수치 구간으로만 해석했습니다.

**형식증명 (Lean 4)** 자유에너지와 확산의 정확한 보상 변환, 저항의 순서와 표 2의 구간 비교.

**수치·기호 검증 (SymPy)** 중성 4종과 하전 2종의 구간 경계, 지수함수 소거.

**남은 필수 분기** 힘의 원시 시계열과 위치별 자유에너지로부터 미시적 이동 기전을 독립적으로 검증하는 일.

## 조혈줄기세포의 나이와 발암 돌연변이 선택 · generalized-theory-age-dependent-7554elife39950

**부분 해결**  [원문](https://doi.org/10.7554/eLife.39950) · PMC6488293, Fig 2A, Methods, author response and Supplementary file 1, Model Matlab Code steps 1–5

**등록 범위** Time-varying and constant division, mutation, niche competition and fitness rules, finite weekly pools, and age-dependent cancer patterns including early/late selection.

논문 부록의 표본추출식을 풀어 틈새 용량과 실제 생존 수의 차이를 정량화했습니다. 분열 뒤의 적합도 갱신과 나이에 따른 선택을 분리했습니다.

The author response gives the power law and the supplementary MATLAB listing, steps 1–5, implements it on newly divided cells only. An undivided cell retains the previous fitness, so substituting the current age coefficient for every cell would give a different process. Conditional on parent division, its two new driver increments have generating function (1−u+uz)² for mutation probability u. Conditional on the resulting nonempty pool and positive weights, independent retention gives the multivariate generating function ∏ᵢ(1−pᵢ+pᵢ z_{kᵢ}). Differentiation gives the mean in the displayed equation, variance Σpᵢ(1−pᵢ) for the total, and expected class k abundance Σ_{i:kᵢ=k}pᵢ. The nominal capacity is attained in expectation iff no raw probability exceeds one. The sample (4,1,1) has generating function z(2+z)²/9 and a 1/9 probability of three retained cells. This is an algebraic witness to the sampling rule, not a fit to the paper's baseline.

The initial age draw includes 1. At age 1 with threshold 3 the comparator is false, yet the code selects all age-1 entries after resetting successes to 1. Saving the mask age≥threshold before reset is exact, and the two implementations coincide for every age other than 1. Subsequent weekly increments after reset exclude this initialization collision.

**오식·해석 감사** 첫 주에 세포 나이 1과 분열 표시 1을 혼용하면 추첨을 통과하지 않은 세포도 분열합니다. 갱신 전에 분열 조건을 따로 저장해야 합니다.

**형식증명 (Lean 4)** 임의 유한 집단의 상한 절단에 의한 기댓값 손실, 초과 사건, 첫 주 분열 판정의 반례와 보정.

**수치·기호 검증 (SymPy)** 생존 세포 수의 확률생성함수, 돌연변이 후 적합도와 딸세포의 분포.

**남은 필수 분기** 보정 전후 전체 일생에 걸친 세포 집단의 변화와 암 발생 연령곡선, 선택 전환의 필요성.

## 모낭 줄기세포의 기계 자극과 휴지기 판별 · piezo1-mediated-calcium-signaling-6sciadvadt2771

**부분 해결**  [원문](https://doi.org/10.1126/sciadv.adt2771) · PMC12118625, Eqs 1–6 and binary phase score in Materials and Methods

**등록 범위** Hertz stiffness, calcium normalization and drift, simulated and measured YAP and F-actin landscape, mechanochemical feedback and quiescence.

논문의 모낭 주기 점수가 두 중심의 수직이등분선으로 결정됨을 증명했습니다. 조건별 최대값으로 정규화하면 동일한 세포의 판정도 뒤집힐 수 있습니다.

With Euclidean distance the score has the same sign as 2c·(t−a)+‖a‖²−‖t‖², since both distances are nonnegative. This settles the entire continuous square including all 21² simulated sites, the equal-distance boundary and the coincident-center degeneracy (all scores zero). With centers t=(0,0),a=(1,1), a raw point (0.4,0.4) lies on opposite sides for group maxima (1,1) and (0.5,0.5). This shows a possible normalization artifact without asserting it occurred in the measured data.

Equation 6 subtracts β(t−1) from each normalized ratio. With fixed sampling times and a full-rank intercept/slope design, adding any affine drift u+vt adds exactly v to the least-squares slope, so the corrected trace changes only by u+v. Subtraction of the lowest-decile mean cancels this constant. The conclusion requires defined background-corrected ratios. In the spherical contact fit, holding force, indentation and radius fixed, E(ν)/E(0.5)=(1−ν²)/0.75 is in [1,91/75] over ν∈[0.3,0.5].

**오식·해석 감사** 점수의 거리 부호는 본문과 일치합니다. 집단별 좌표 변환과 기계적 상태의 실제 변화를 구분해야 합니다.

**형식증명 (Lean 4)** 휴지기와 성장기 점수를 가르는 직선, 정규화에 의한 부호 역전, 신호 보정과 탄성계수 구간.

**수치·기호 검증 (SymPy)** 점수 경계와 441개 좌표, 신호 추세와 푸아송비 민감도.

**남은 필수 분기** PIEZO1에서 칼슘 신호와 전사 반응을 거쳐 휴지기로 이어지는 인과관계의 정량 재구성.

## 보르네올 농도와 피부 투과 효과의 역전 · concentrations-transdermal-permeation-90ijms17081349

**부분 해결**  [원문](https://doi.org/10.3390/ijms17081349) · PMC5000745, Table 1, Eqs 1–5, Figs 7–10

**등록 범위** All concentrations and sampled fluxes, serial sampling, permeability and enhancement ratios, lipid disruption and molecular pull hypotheses.

측정된 농도 중 0.09~0.54%는 투과를 억제하고 0.73·1.02%는 촉진했습니다. 연속성을 가정하면 그 사이에 적어도 한 교차점이 있습니다.

Equation 1 uses fresh replacement after sampling. With area 0.785, chamber volume 10 and sample volume 1, each new concentration is (0.785Qₙ−Σ_{i<n}Cᵢ)/10. This triangular inversion is unique. Differences obey 0.785ΔQ=10Cₙ−9Cₙ₋₁. Under a common positive donor concentration C₀, ER>1 iff J exceeds the reference 0.9571. The row at 0.09% gives 0.8737, directly falsifying the decimal in the conclusion. The fluxes and ER entries are compatible with their individual display precision. Adjacent values at 0.54 and 0.73 give the conditional linear crossing 0.54+0.19(0.9571−0.7005)/(1.6125−0.7005), between 0.593 and 0.594 percent. Continuous piecewise linear curves through the same samples can place a crossing anywhere in that open interval between sampled concentrations or can have multiple crossings. Thus this interpolation is not a measured threshold.

**오식·해석 감사** 결론의 0.054% 초과 촉진 문구는 0.09% 실측으로 반박됩니다. 표본 내에서는 기준을 0.54% 초과로 고치면 정확합니다.

**형식증명 (Lean 4)** 여섯 농도의 기준 대비 부호, 결론 문구의 반례, 표본 농도 복원과 선형 보간.

**수치·기호 검증 (SymPy)** 표 1의 반올림 구간, 여덟 시점 표본의 역변환, 교차점 유리수 범위.

**남은 필수 분기** 연속 농도의 유일한 전환점과 지질 교란·분자 끌림이 각각 기여하는 정도.

## 모낭 약물 전달 입자 크기와 적재율의 동시 최적화 · optimization-characterization-follicul-41598023473026

**부분 해결**  [원문](https://doi.org/10.1038/s41598-023-47302-6) · PMC10654571, Eqs 1–5, Tables 1–3, F14 optimization and follicular targeting

**등록 범위** All six coded formulation factors, size target near 300 nm, loading, measured stability and skin penetration.

논문의 반올림된 회귀식에서 입자 크기를 300 nm로 고정할 때 예측 적재율의 전역 최댓값은 약 1.4661%입니다.

Use independent coded coordinates A,…,F∈[−1,1] and exactly the rounded printed coefficients of Eqs 1 and 2. Substitute A=1−2a, B=2b−1, C=1−2c, D=d, E=2e−1, F=1−2f. The formal support inequality uses nonnegative coordinates, 1+d and products with complements. Equivalently, multiaffine interpolation expresses the slack as an average over vertices with independent weights (1±X)/2. Exactly two vertices have zero slack and they differ only in D. Therefore equality requires A=C=F=1, B=E=−1. On that edge set D=1−2t. Then P=225223148+46700304t and L=1644097+36260t. All targets between the endpoint sizes are achieved uniquely at the upper bound. For 300 nm, t=(10⁸log₁₀300−225223148)/46700304≈0.48156 is interior (10²⁴<300¹⁰<10²⁵). The result is a model optimum for this equality constraint. F14 is an experimental choice with its own desirability function.

With equal loaded and carrier masses the printed fraction is 1/2, while percent is 50. Even using the corrected 100x/(x+y), each input drug is at most 1.36 mg and Brij 35 plus Span 60 alone sum to 300 mg in Table 2, implying less than 0.454 percent per drug if all quoted carrier mass enters the denominator. Table 3 reports 1.40 and 1.48 percent. A different recovered mass basis would need explicit data.

**오식·해석 감사** 식 5의 백분율 환산에 100이 빠졌습니다. 이를 보정해도 표 2의 질량과 표 3의 적재율이 동일한 분모로는 양립하지 않습니다.

**형식증명 (Lean 4)** 인쇄된 두 다항식의 연속 6차원 영역 전체에서 지지 부등식과 최적점 달성, 백분율 및 질량 불일치.

**수치·기호 검증 (SymPy)** 모든 64개 꼭짓점, 등호를 이루는 모서리와 F14의 식 대입.

**남은 필수 분기** 실제 조성 제약과 원래 복수 목적 선호도, 안정성 및 각질층·모낭 투과 성능.

## 초고속 방사선 조사에서 산소 소진의 문턱 · oxygen-depletion-cellular-antioxidants-antiox14040406

**부분 해결**  [원문](https://doi.org/10.3390/antiox14040406) · PMC12024430, reactions 1–7, Eq 8 and Figs 3–6

**등록 범위** Reported pulse counts, time-dependent yields and units, antioxidant competing reactions and differential response of tumor and healthy tissues.

식 8의 단위 환산을 확인하고 수율을 고정했을 때와 시간·입자 수에 따라 바뀔 때의 소진 조건을 분리했습니다.

At radius 0.1 μm and length 1 μm the cylinder volume is π×10⁻¹⁷ L. Each proton deposits 10 LET units of 100 eV. Using 6.02214076×10²³ particles/mol yields a multiplier between 0.000528 and 0.000529 for mM, consistent with Eq 8. With the rounded coefficient and LET=0.3, complete consumption of 0.030 mM requires N G(N,t)≥10000/53. A nonpositive yield cannot meet this condition. If one extrapolates the 13.6 μM value at N=20 at fixed yield, the first integer is 45. The paper's sampled threshold N=50 is compatible with this bracketing. The linear extrapolation must be capped by available oxygen.

The 2×10⁹ M⁻¹s⁻¹ value is for reaction 2, giving a pseudo-first-order rate of 60000 s⁻¹ at 30 μM. A mean waiting time at most 2 ns requires a rate at least 5×10⁸ s⁻¹. Reaction 1 would require its own scavenger and rate. Independently, the isolated competition of reactions 5 and 7 gives rates 325 and 2200 s⁻¹ at the paper's parameters and conditional ascorbate fraction 88/101. These two channels alone cannot represent the full simulated chemistry.

**오식·해석 감사** 30 μM 산소와 반응 2의 속도상수로 계산한 시간은 약 16.7 μs입니다. 이 역수 논리로 반응 1이 2 ns 이내라는 문장을 뒷받침할 수 없습니다.

**형식증명 (Lean 4)** 양의 수율에 대한 소진 조건, 고정 수율의 정수 경계, 반응시간의 반례와 보정 조건.

**수치·기호 검증 (SymPy)** 원기둥 부피와 단위 환산, 시간척도와 경쟁 반응의 상대 속도.

**남은 필수 분기** 전체 반응망의 수율 변화, 선량률 의존성과 종양·정상 조직 간 반응 차이.

## 줄기세포 운명 분기와 두 딸세포의 비대칭 확률 · generative-first-cell-fate-bifurcation-01242dev204717

**부분 해결**  [원문](https://doi.org/10.1242/dev.204717) · PMC12327801, Eqs 1–3, Figs 3–4, synthetic embryos and fusion

**등록 범위** Time-dependent joint TE/ICM marker allocations for all five stages, both divisions, fitted synthetic embryos, predicted class counts and observed lineage statistics.

공개 자료의 478개 계통에서 32세포기 이중양성 세포의 기대값은 약 4.406개입니다. 딸세포가 조건부 독립이면 식 1의 비대칭 분열 확률은 43.52%입니다.

For the printed marginal p=0.32 let q=P(both daughters cytoplasmic). Equal marginals force asymmetric probability 2(p−q) with 0≤q≤p, so 64% is the upper endpoint. Independent draws as specified in the simulation instead give 2p(1−p)=0.4352. The general joint probability for two binary markers with marginals a,b lies in [max(0,a+b−1),min(a,b)] by nonnegativity of all four cells. The fused model selects a particular coupling.

For the exact count law take states u=(Y,C,S) and transition Pᵢ(u,v) as the product of the three fitted conditional probabilities. Use variables zᵢ indexed by stage and (C,S). Define F₄(u)=z₄(C,S) and Fᵢ(u)=zᵢ(C,S)[Σᵥ Pᵢ(u,v) Fᵢ₊₁(v)]^dᵢ with d=(2,1,2,1). Independence conditional on the mother gives this recursion by multiplying generating functions for daughters. The full joint count law across all stages is the coefficient array of F₀(1,0,0)^8. At all variables one it is one. The total degrees at each stage are 8,16,16,32,32. Differentiation, or equivalently E[(ΣX)²]=d E[X²]+d(d−1)E[X]² for identically distributed independent offspring, gives the first and second moments without simulating embryos. All unreachable parent rows have zero mass; a uniform fill there leaves the result invariant.

For the linked [public data and code snapshot](https://github.com/MariaAvdeeva/MouseEmbryoSimulator/tree/f39aab325dde984aa56a287bdf09795822d15b57), 192 SOX2 and 286 CDX2 branches give P(Y₁=1)=326/478 in the fused fit. The estimated final SOX2 conditional probabilities ordered as in Eq 2 are 18/34, 3/119, 28/29, 10/10. These do not all round to the printed entries. The resulting final means (C+S−, C−S+, C−S−, C+S+) are 19.46587, 5.65729, 2.47082, 4.40602 with standard deviations 3.43726, 2.69573, 1.64542, 2.05753. The public notebook's saved 3000-embryo means are 19.462, 5.653, 2.488667, 4.396333 versus the article's 19.7, 6, 2.2, 4.2. For final double positives the most probable Y history is 11100, with probability 0.328978. The modal first-induction times are 2 for C and 4 for S, with respective probabilities 0.611199 and 0.549700. These are exact finite sums before rounding. They distinguish a reproducible result for the available dataset from a reproduction of the published numbers.

**오식·해석 감사** 본문의 64%는 독립 표본추출과 양립하지 않습니다. 이 값은 두 딸세포 모두 세포질 YAP를 갖는 경우를 금지한 결합에서만 나옵니다.

**형식증명 (Lean 4)** 딸세포의 비대칭 확률 상한과 반례, 일반 결합분포의 정확한 범위.

**수치·기호 검증 (SymPy)** 공개 데이터에서 재구성한 전이 빈도에 대해 다섯 단계의 네 집단 평균·분산과 이중양성 계통 사후확률을 정확히 계산했습니다.

**남은 필수 분기** 논문 식 2와 공개 자료 전이 빈도의 차이, 원 출판 분석에 쓰인 입력과 모든 보고값의 일치 여부.

### Public data reconstruction for the last entry

Use the two public all_extracted.csv files from data/Yap_Sox2 and data/Yap_Cdx2 as Sox2.csv and Cdx2.csv. SHA-256 values are ae63e9ebfbf1728dfb396a64103bae718bafacc3afc70f32050b58e92c360df1 and 7c1f1f54dbadb016c82fe491f789135e7e13a2399f34ebebdc17949fe92c3084. The following independent count reconstruction uses the released thresholds, including the saved CDX2 threshold. The certificate accepts the resulting aggregate counts as inputs.

```python
import pandas as pd, numpy as np
import itertools as it
from fractions import Fraction as R
def extract(name):
 s=pd.read_csv(name+'.csv')
 x=s['Smooth_Total_'+name]
 grp=x[s.Gen>=2].groupby(s['stack'])
 s['v']=(x-x.groupby([s['stack'],s.Time]).transform('min'))/s['stack'].map(grp.max()-grp.min())
 g=s.groupby(['stack','Time'])['Smooth_Yap']
 s['z']=(s.Smooth_Yap-g.transform('mean'))/g.transform('std',ddof=0)
 cutoff=s[s.Gen==3].groupby(['stack','Branch']).Time.max().groupby('stack').min()+2
 d=s[s.Time<=s['stack'].map(cutoff)].copy()
 grp=d.groupby(['stack','SmallBranch']).Time
 d['w']=np.floor((d.SmallBranch.str.count('_')+(d.Time-grp.transform('min'))/(1+grp.transform('max')-grp.transform('min')))/.05)*.05
 d['stage']=2*(d.Gen-2)+(d.w%1>=.5).astype(int)
 d['elapsed']=d.Time-np.where(d.Gen==2,d.Gen16_time.rsub(d.Time),d.Gen32_time.rsub(d.Time))
 groups=['stack','Branch']
 keep=d[d.Gen==3].groupby(['stack','SmallBranch']).Branch.min().reset_index().set_index(groups).index
 d=d.set_index(groups)
 d=d.loc[d.index.isin(keep)].reset_index()
 a=d[(d.Gen.isin([2,3]))&(d.elapsed>=8)]
 yap=a.groupby(groups+['stage']).z.mean().unstack()
 print(name,'groups',len(keep),yap.shape,yap.isna().sum().to_list())
 Y=(yap>[-.586417661470855,-.8169255065580239,-.6071130370039592,-.5796090356007886]).astype(int)
 if name=='Sox2':
  h=d.groupby(groups+['w']).v.mean().unstack()
  def col(t):return h.loc[:,abs(h.columns-t)<.01].iloc[:,0]
  tg=pd.concat([col(t)-col(1.05) for t in [1.95,2.50,2.95]],axis=1)>.08
 else:
  tg=a.groupby(groups+['stage','w']).v.mean().groupby(groups+['stage']).last().unstack().iloc[:,1:]>.08847666576902619
 print(name,tg.sum().tolist(),Y.sum().tolist())
 return [([1]+list(map(int,y)),[0,0]+list(map(int,t))) for y,t in zip(Y.values,tg.reindex(Y.index).values)]
s=extract('Sox2');c=extract('Cdx2')
def p(i,h,j,g=None):
 arr=s+c if not g else (s if g=='S' else c)
 b=[y[i+1] if not g else x[i+1] for y,x in arr if y[i]==h and (not g or x[i]==j)]
 return R(int(sum(b)),len(b)) if b else R(1,2)
print('Y1',p(0,1,0),float(p(0,1,0)),'SOX2', [p(3,y,x,'S') for x,y in it.product(range(2),repeat=2)])
def dist(i,state):
 y,x,z=state
 q=(p(i,y,0),p(i,y,x,'C'),p(i,y,z,'S'))
 return {r:np.prod([v if a else 1-v for v,a in zip(q,r)]) for r in it.product(range(2),repeat=3)}
st=(1,0,0)
from functools import lru_cache
@lru_cache(None)
def moments(t,i,u,key):
 if i==t:
  x=int(u[1:]==key)
  return x,x
 n=[2,1,2,1][i];a=b=0
 for v,q in dist(i,u).items():
  if q:
   m,f=moments(t,i+1,v,key)
   a+=m*q;b+=f*q
 return n*a,n*b+n*(n-1)*a*a
for t in range(5):
 r=[]
 for key in [(1,0),(0,1),(0,0),(1,1)]:
  m,v=moments(t,0,st,key)
  r.append((round(float(8*m),5),round(float(8*(v-m*m))**.5,5)))
 print(t,r)
def counts(i,g):
 if not g:return [[sum(y[i]==h and y[i+1]==j for y,x in s+c) for j in [0,1]] for h in [0,1]]
 return [[sum(y[i]==h and x[i]==u and x[i+1]==j for y,x in (s if g=='S' else c)) for j in [0,1]] for h,u in it.product(range(2),repeat=2)]
tables=[[counts(i,g) for i in range(4)] for g in [None,'C','S']]
print(tables)
from collections import defaultdict
from math import prod
states=list(it.product(range(2),repeat=3))
P=[{u:dist(i,u) for u in states} for i in range(4)]
m=defaultdict(R);n=defaultdict(R);h=defaultdict(R)
for trail in it.product(states,repeat=4):
 if trail[-1][1:]!=(1,1):continue
 path=(st,)+trail
 mass=prod(P[i][path[i]][path[i+1]] for i in range(4))
 m[tuple(u[0] for u in path)]+=mass
 for g,out in [(1,n),(2,h)]:out[next(i for i,u in enumerate(path) if u[g])]+=mass
for f in (m,n,h):
 print([(str(k),round(float(v/sum(f.values())),6)) for k,v in sorted(f.items(),key=lambda kv:-kv[1])][:3])

```
