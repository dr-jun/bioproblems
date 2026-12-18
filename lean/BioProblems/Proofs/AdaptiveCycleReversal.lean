import BioProblems.Statements.AdaptiveCycleReversal

namespace BioProblems.Proofs.AdaptiveCycleReversal
open BioProblems.Statements.AdaptiveCycleReversal
open Metric Set Filter Topology
noncomputable section

/- The inputs are uniform interval bounds on derivatives, not assertions
   about stability or even about existence of the periodic point. -/
variable {c p u v : State} {r d : ℝ} {F : State → State}

theorem solution_secant {f : State → ℝ} {rule : ℝ → ℝ → Prop}
    (h : Row f c r rule) (hu : u ∈ closedBall c r) (hv : v ∈ closedBall c r) :
    ∃ a b : ℝ, rule a b ∧ f v - f u = a*(v.1-u.1)+b*(v.2-u.2) := by
  let g := fun t => f (path u v t)
  have hd : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ g t := by
    intro t ht
    obtain ⟨_, _, _, hder⟩ := h u hu v hv t ht
    exact hder.differentiableAt
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope g zero_lt_one
    (continuousOn_of_forall_continuousAt fun x hx => (hd x hx).continuousAt)
    (fun x hx => (hd x (Ioo_subset_Icc_self hx)).differentiableWithinAt)
  obtain ⟨a,b,hb,ha⟩ := h u hu v hv t (Ioo_subset_Icc_self ht)
  refine ⟨a,b,hb,?_⟩
  have eq : a*(v.1-u.1)+b*(v.2-u.2) = (g 1-g 0)/(1-0) := ha.deriv.symm.trans he
  simpa [g,path] using eq.symm

theorem solution_row_bound {f : State → ℝ} (h : Row f c r Small)
    (hu : u ∈ closedBall c r) (hv : v ∈ closedBall c r) :
    dist (f v) (f u) ≤ (49/50) * dist v u := by
  obtain ⟨a,b,hab,he⟩ := solution_secant h hu hv
  have hx : |v.1-u.1| ≤ dist v u := by
    rw [Prod.dist_eq,Real.dist_eq]; exact le_max_left _ _
  have hy : |v.2-u.2| ≤ dist v u := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]; exact le_max_right _ _
  rw [Real.dist_eq,he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  calc
    _ ≤ |a| * dist v u + |b| * dist v u :=
      add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
    _ ≤ _ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hab dist_nonneg

theorem solution_lip (h : Trap F c r) (hv : v ∈ closedBall c r) (hu : u ∈ closedBall c r) :
    dist (F v) (F u) ≤ 49/50 * dist v u := by
  rw [Prod.dist_eq]
  exact max_le (solution_row_bound h.2.1 hu hv) (solution_row_bound h.2.2 hu hv)

theorem solution_image (hr : 0 < r) (h : Trap F c r) (hu : u ∈ closedBall c r) :
    dist (F u) c ≤ 981/1000*r := by
  have hi := solution_lip h hu (mem_closedBall_self hr.le)
  linarith [dist_triangle (F u) (F c) c, h.1, mem_closedBall.mp hu]

theorem solution_fixed (hr : 0 < r) (h : Trap F c r) :
    ∃ a : State, dist a c ≤ 981/1000*r ∧ F a = a := by
  have hm : MapsTo F (closedBall c r) (closedBall c r) := by
    intro u hu
    exact mem_closedBall.mpr (by linarith [solution_image hr h hu])
  let K : NNReal := ⟨49/50, by norm_num⟩
  have ht : ContractingWith K (hm.restrict F _ _) := by
    refine ⟨NNReal.coe_lt_one.mp (by change (49/50 : ℝ) < 1; norm_num), LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    exact solution_lip h x.2 y.2
  obtain ⟨a,ha,fa,_⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hm ht (mem_closedBall_self hr.le) (edist_ne_top _ _)
  exact ⟨a, by simpa only [fa.eq] using solution_image hr h ha, fa.eq⟩

theorem solution_attraction (hr : 0 < r) (h : Trap F c r)
    (hp : dist p c ≤ 981/1000*r) (hfp : F p = p) : Attracts F p := by
  have inb : p ∈ closedBall c r := mem_closedBall.mpr (by linarith)
  have bound (y : State) (hy : dist y p < r/100) (n : ℕ) :
      F^[n] y ∈ closedBall c r ∧ dist (F^[n] y) p ≤ (49/50)^n * dist y p := by
    induction n with
    | zero =>
      refine ⟨mem_closedBall.mpr ?_, by simp⟩
      simp only [Function.iterate_zero_apply]
      linarith [dist_triangle y p c]
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      refine ⟨mem_closedBall.mpr (by linarith [solution_image hr h ih.1]), ?_⟩
      have hh := solution_lip h ih.1 inb
      rw [hfp] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left ih.2 (by norm_num))
  constructor
  · rintro ⟨ε,he,hes⟩
    obtain ⟨y,hy,n,hn⟩ := hes (min ε (r/100)) (by positivity)
    obtain ⟨hy1,hy2⟩ := lt_min_iff.mp hy
    have hle : (49/50:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact hn.not_ge (((bound y hy2 n).2.trans
      (mul_le_of_le_one_left dist_nonneg hle)).trans hy1.le)
  · refine ⟨r/100, by positivity, ?_⟩
    intro y hy
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => (bound y hy n).2) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 49/50 by norm_num) (by norm_num)).mul_const (dist y p)

theorem solution_expansion (h : Expands F c r d)
    (hu : u ∈ closedBall c r) (hv : v ∈ closedBall c r)
    {t : ℝ} (ht : 0 ≤ t) (hx : t ≤ v.1-u.1) (hy : d*t ≤ u.2-v.2) :
    51/50*t ≤ (F v).1-(F u).1 ∧ d*(51/50*t) ≤ (F u).2-(F v).2 := by
  obtain ⟨a,b,⟨ha,hb,hab⟩,e⟩ := solution_secant h.1 hu hv
  obtain ⟨m,n,⟨hm,hn,hmn⟩,f⟩ := solution_secant h.2 hu hv
  constructor
  · rw [e]
    linarith only [mul_le_mul_of_nonneg_right hab ht, mul_le_mul_of_nonneg_left hx ha,
      mul_le_mul_of_nonneg_left hy (neg_nonneg.mpr hb)]
  · linarith only [f, mul_le_mul_of_nonneg_right hmn ht,
      mul_le_mul_of_nonneg_left hx (neg_nonneg.mpr hm), mul_le_mul_of_nonneg_left hy hn]

theorem solution_escape (hr : 0 < r) (hd : 0 < d) (hd' : d ≤ 1)
    (h : Expands F c r d) (hp : dist p c ≤ 981/1000*r) (hfp : F p = p) :
    Unstable F p := by
  have inb : p ∈ closedBall c r := mem_closedBall.mpr (by linarith)
  refine ⟨r/100, by positivity, ?_⟩
  intro δ hδ
  let t := δ/2
  have ht : 0 < t := by unfold t; positivity
  let y : State := (p.1+t,p.2-d*t)
  refine ⟨y, ?_, ?_⟩
  · rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff]
    change |p.1+t-p.1| < δ ∧ |p.2-d*t-p.2| < δ
    have ht' : t < δ := by unfold t; linarith
    constructor <;> rw [abs_lt] <;> constructor <;>
      linarith [mul_le_mul_of_nonneg_right hd' ht.le, mul_pos hd ht]
  by_contra! hn
  have iter (n : ℕ) : (51/50)^n*t ≤ (F^[n] y).1-p.1 ∧
      d*((51/50)^n*t) ≤ p.2-(F^[n] y).2 := by
    induction n with
    | zero => simp [y]
    | succ n ih =>
      have hi : F^[n] y ∈ closedBall c r :=
        mem_closedBall.mpr (by linarith [hn n, dist_triangle (F^[n] y) p c])
      have hh := solution_expansion h inb hi (by positivity) ih.1 ih.2
      rw [hfp] at hh
      rw [Function.iterate_succ_apply', pow_succ',mul_assoc]
      exact hh
  obtain ⟨n,hN⟩ := pow_unbounded_of_one_lt (r/100/t) (show (1:ℝ) < 51/50 by norm_num)
  have hmax := hn n
  rw [Prod.dist_eq,Real.dist_eq] at hmax
  exact ((div_lt_iff₀ ht).mp hN).not_ge ((iter n).1.trans
    ((le_abs_self _).trans ((le_max_left _ _).trans hmax)))

theorem solution_preconditioner (x : State) : pre F x = x ↔ F x = x := by
  constructor
  · intro h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    simp only [pre] at hx hy
    apply Prod.ext <;> linarith
  · intro h
    simp [pre,h]

theorem solution_average_fields (x y : ℝ) :
    avgA (x,y) =
      (x*(7/6 - 61/216*x - 193/540*y), y*(4/3 - 107/300*x - 7/18*y)) ∧
    avgB (x,y) =
      (x*(19/220 - 538/24475*x - 6363/244750*y),
       y*(1/5 - 1877/39160*x - 581/7832*y)) := by
  simp only [avgA,avgB,phase,Prod.ext_iff,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,Prod.fst_add,Prod.snd_add]
  constructor <;> constructor <;> ring

theorem solution_average_determinants :
    eqA.1*eqA.2*((61/216)*(7/18)-(193/540)*(107/300)) = -23717/463212 ∧
    eqB.1*eqB.2*((538/24475)*(581/7832)-(6363/244750)*(1877/39160)) =
      410816601/509658776000 := by
  norm_num [eqA,eqB]

/-- A: an unstable averaged coexistence state and an attracting cycle.
    M is the time map in the scaled coordinates specified by the certificate. -/
theorem solution_case_A (P M : State → State) (z q : State) (hr : 0 < r)
    (hp : Trap P z r) (hq : M q = q) (hm : Expands M q r 1) :
    Unstable M q ∧ ∃ x : State, dist x z < r ∧ P x = x ∧ Attracts P x := by
  obtain ⟨x,hx,he⟩ := solution_fixed hr hp
  refine ⟨solution_escape hr zero_lt_one le_rfl hm ?_ hq, x, by linarith, he,
    solution_attraction hr hp hx he⟩
  rw [dist_self]; positivity

/-- B: an attracting averaged coexistence state and an unstable cycle.
    Only the existence argument uses preconditioning. -/
theorem solution_case_B (P M : State → State) (z q : State) (hr : 0 < r)
    (hp : Trap (pre P) z r) (hex : Expands P z r (1/4))
    (hq : M q = q) (hm : Trap M q r) :
    Attracts M q ∧ ∃ x : State, dist x z < r ∧ P x = x ∧ Unstable P x := by
  obtain ⟨x,hx,he⟩ := solution_fixed hr hp
  have he' := (solution_preconditioner x).mp he
  refine ⟨solution_attraction hr hm ?_ hq, x, by linarith, he',
    solution_escape hr (by norm_num) (by norm_num) hex hx he'⟩
  rw [dist_self]; positivity

/- The stronger global hypothesis for the stable mean, as stated in
   Conjecture 1 of Vilela's thesis (pp. 62–63). -/
def entropy (q x : ℝ) : ℝ := x-q-q*(Real.log x-Real.log q)

def energy (z : State) : ℝ := 5*entropy eqB.1 z.1 + 2*entropy eqB.2 z.2

def loss (z : State) : ℝ :=
  let a := z.1 - eqB.1
  let b := z.2 - eqB.2
  5*a*(538/24475*a + 6363/244750*b) + 2*b*(1877/39160*a + 581/7832*b)

theorem solution_entropy_bound {q x : ℝ} (hq : 0 < q) (hx : 0 < x) :
    (Real.sqrt x - Real.sqrt q)^2 ≤ entropy q x := by
  have hp := Real.sqrt_pos_of_pos hq
  have hi := Real.log_le_sub_one_of_pos (div_pos (Real.sqrt_pos_of_pos hx) hp)
  rw [Real.log_div (Real.sqrt_pos_of_pos hx).ne' hp.ne',Real.log_sqrt hx.le,
    Real.log_sqrt hq.le, le_sub_iff_add_le, le_div_iff₀ hp] at hi
  have hh := mul_le_mul_of_nonneg_right hi hp.le
  rw [mul_assoc,Real.mul_self_sqrt hq.le] at hh
  unfold entropy
  nlinarith only [hh,Real.sq_sqrt hx.le,Real.sq_sqrt hq.le]

theorem solution_loss (z : State) :
    ((z.1-eqB.1)^2 + (z.2-eqB.2)^2)/200 ≤ loss z := by
  unfold loss
  dsimp only
  linarith only [sq_nonneg (9*(z.1-eqB.1)+10*(z.2-eqB.2)),
    sq_nonneg (z.1-eqB.1),sq_nonneg (z.2-eqB.2)]

theorem solution_energy_nonneg (z : State) (hx : 0 < z.1) (hy : 0 < z.2) :
    0 ≤ energy z := by
  have h := solution_entropy_bound (q := eqB.1) (by norm_num [eqB]) hx
  have k := solution_entropy_bound (q := eqB.2) (by norm_num [eqB]) hy
  unfold energy
  linarith only [h,k,sq_nonneg (Real.sqrt z.1-Real.sqrt eqB.1),
    sq_nonneg (Real.sqrt z.2-Real.sqrt eqB.2)]

theorem solution_energy_small {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ z : State, 0 < z.1 → 0 < z.2 → energy z < η → dist z eqB < ε := by
  have hc (q : ℝ) : ContinuousAt (fun t : ℝ => t^2) (Real.sqrt q) := by fun_prop
  obtain ⟨a,ha,ha'⟩ := Metric.continuousAt_iff.mp (hc eqB.1) ε he
  obtain ⟨b,hb,hb'⟩ := Metric.continuousAt_iff.mp (hc eqB.2) ε he
  refine ⟨min (a^2) (b^2), by positivity, ?_⟩
  intro z hx hy hv
  have qx : 0 < eqB.1 := by norm_num [eqB]
  have qy : 0 < eqB.2 := by norm_num [eqB]
  have h := solution_entropy_bound qx hx
  have k := solution_entropy_bound qy hy
  have h1 := sq_nonneg (Real.sqrt z.1-Real.sqrt eqB.1)
  have h2 := sq_nonneg (Real.sqrt z.2-Real.sqrt eqB.2)
  unfold energy at hv
  obtain ⟨h3,h4⟩ := lt_min_iff.mp hv
  have h5 : dist (Real.sqrt z.1) (Real.sqrt eqB.1) < a := by
    rw [Real.dist_eq, ← abs_of_pos ha, ← sq_lt_sq]
    linarith only [h,k,h1,h2,h3]
  have h6 : dist (Real.sqrt z.2) (Real.sqrt eqB.2) < b := by
    rw [Real.dist_eq, ← abs_of_pos hb, ← sq_lt_sq]
    linarith only [h,k,h1,h2,h4]
  rw [Prod.dist_eq,max_lt_iff]
  constructor
  · simpa only [Real.sq_sqrt hx.le,Real.sq_sqrt qx.le] using ha' h5
  · simpa only [Real.sq_sqrt hy.le,Real.sq_sqrt qy.le] using hb' h6

theorem solution_energy_initial {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : State, dist z eqB < δ → energy z < η := by
  have hc : ContinuousAt energy eqB := by
    have hx : eqB.1 ≠ 0 := by norm_num [eqB]
    have hy : eqB.2 ≠ 0 := by norm_num [eqB]
    unfold energy entropy
    fun_prop (disch := assumption)
  obtain ⟨δ,hd,h⟩ := Metric.continuousAt_iff.mp hc η hη
  refine ⟨δ,hd,?_⟩
  intro z hz
  have hu := h hz
  have eq : energy eqB = 0 := by simp [energy,entropy]
  rw [Real.dist_eq,eq,sub_zero] at hu
  exact lt_of_le_of_lt (le_abs_self _) hu

def OrbitB (z : ℝ → State) : Prop := ∀ t : ℝ, 0 ≤ t →
  0 < (z t).1 ∧ 0 < (z t).2 ∧
  HasDerivAt (fun s => (z s).1) (avgB (z t)).1 t ∧
  HasDerivAt (fun s => (z s).2) (avgB (z t)).2 t

theorem solution_positive_stationary : OrbitB (fun _ => eqB) := by
  intro t _
  obtain ⟨_,_,_,hx,hy,he⟩ := nonvacuous
  refine ⟨hx,hy,?_,?_⟩
  · rw [he.1]
    exact hasDerivAt_const t eqB.1
  · rw [he.1]
    exact hasDerivAt_const t eqB.2

theorem solution_decay {z : ℝ → State} (h : OrbitB z) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => energy (z s)) (-loss (z t)) t := by
  obtain ⟨hx,hy,hx',hy'⟩ := h t ht
  have h1 := ((hx'.sub_const eqB.1).sub
    (((hx'.log hx.ne').sub_const (Real.log eqB.1)).const_mul eqB.1)).const_mul 5
  have h2 := ((hy'.sub_const eqB.2).sub
    (((hy'.log hy.ne').sub_const (Real.log eqB.2)).const_mul eqB.2)).const_mul 2
  convert! h1.add h2 using 1
  have he := (solution_average_fields (z t).1 (z t).2).2
  rw [Prod.mk.eta] at he
  rw [he]
  unfold loss eqB
  dsimp only
  field_simp
  ring

theorem solution_energy_falls {z : ℝ → State} (h : OrbitB z) :
    AntitoneOn (fun t => energy (z t)) (Ici (0:ℝ)) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (continuousOn_of_forall_continuousAt fun t ht => (solution_decay h ht).continuousAt)
    (fun t ht => (solution_decay h (interior_subset ht)).hasDerivWithinAt) ?_
  intro t _
  exact neg_nonpos.mpr (le_trans (by positivity) (solution_loss (z t)))

theorem solution_enters {z : ℝ → State} (h : OrbitB z) {δ : ℝ} (hd : 0 < δ) :
    ∃ t : ℝ, 0 ≤ t ∧ dist (z t) eqB < δ := by
  by_contra! hn
  let k := δ^2/200
  have hk : 0 < k := by unfold k; positivity
  have bound (t : ℝ) (ht : 0 ≤ t) : k ≤ loss (z t) := by
    have hmax := hn t ht
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,le_max_iff] at hmax
    refine le_trans ?_ (solution_loss _)
    unfold k
    rcases hmax with hx|hy
    · have hs := pow_le_pow_left₀ hd.le hx 2
      rw [sq_abs] at hs
      linarith [sq_nonneg ((z t).2-eqB.2)]
    · have hs := pow_le_pow_left₀ hd.le hy 2
      rw [sq_abs] at hs
      linarith [sq_nonneg ((z t).1-eqB.1)]
  have der (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt (fun s => energy (z s)+k*s) (-loss (z t)+k) t := by
    simpa only [mul_one,Pi.add_apply] using! (solution_decay h ht).add ((hasDerivAt_id' t).const_mul k)
  have mono : AntitoneOn (fun t => energy (z t)+k*t) (Ici (0:ℝ)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (continuousOn_of_forall_continuousAt fun t ht => (der t ht).continuousAt)
      (fun t ht => (der t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    linarith [bound t (interior_subset ht)]
  have ev (t : ℝ) (ht : 0 ≤ t) :=
    solution_energy_nonneg (z t) (h t ht).1 (h t ht).2.1
  let T := (energy (z 0)+1)/k
  have hT : 0 ≤ T := div_nonneg (by linarith [ev 0 le_rfl]) hk.le
  have eq : k*T = energy (z 0)+1 := by unfold T; field_simp
  have hh := mono (self_mem_Ici : (0:ℝ) ∈ Ici 0) (show T ∈ Ici 0 from hT) hT
  dsimp only at hh
  linarith [ev T hT]

theorem solution_global_mean_B :
    (∀ z : ℝ → State, OrbitB z → Tendsto z atTop (𝓝 eqB)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℝ → State, OrbitB z →
      dist (z 0) eqB < δ → ∀ t : ℝ, 0 ≤ t → dist (z t) eqB < ε) := by
  constructor
  · intro z h
    rw [Metric.tendsto_atTop]
    intro ε he
    obtain ⟨η,hη,hs⟩ := solution_energy_small he
    obtain ⟨δ,hd,hi⟩ := solution_energy_initial hη
    obtain ⟨T,hT,ht⟩ := solution_enters h hd
    refine ⟨T,?_⟩
    intro t ht'
    have ht0 := hT.trans ht'
    exact hs (z t) (h t ht0).1 (h t ht0).2.1
      (lt_of_le_of_lt (solution_energy_falls h hT ht0 ht') (hi _ ht))
  · intro ε he
    obtain ⟨η,hη,hs⟩ := solution_energy_small he
    obtain ⟨δ,hd,hi⟩ := solution_energy_initial hη
    refine ⟨δ,hd,?_⟩
    intro z h hz t ht
    exact hs (z t) (h t ht).1 (h t ht).2.1
      (lt_of_le_of_lt (solution_energy_falls h self_mem_Ici ht ht) (hi _ hz))

end
end BioProblems.Proofs.AdaptiveCycleReversal
