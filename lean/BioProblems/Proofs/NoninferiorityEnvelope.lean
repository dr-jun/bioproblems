import BioProblems.Statements.NoninferiorityEnvelope
open BioProblems.Statements.NoninferiorityEnvelope

namespace BioProblems.Proofs.NoninferiorityEnvelope

/- PMC4263690 · §§3.2–3.7 (2)–(9), especially §3.3 following (5) and §3.6 theorem · https://pmc.ncbi.nlm.nih.gov/articles/PMC4263690/ -/
theorem solution_scale_iff {Q : ℝ → ℝ} (hq : StrictAnti Q)
    (z d m : ℝ) {s t : ℝ} (hs : 0 < s) (ht : s < t) :
    ce Q z d m s ≤ ce Q z d m t ↔ m ≤ d := by
  unfold ce
  rw [hq.le_iff_ge, add_le_add_iff_left, div_le_div_iff₀ (hs.trans ht) hs]
  constructor
  · intro h
    by_contra! e
    nlinarith [mul_pos (sub_pos.mpr e) (sub_pos.mpr ht)]
  · intro h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ht.le)]

theorem solution_sharp {Q : ℝ → ℝ} (hq : StrictAnti Q)
    (z d m : ℝ) {l u : ℝ} (hl : 0 < l) (h : l ≤ u) :
    let b := if m ≤ d then u else l
    b ∈ Set.Icc l u ∧ ∀ s ∈ Set.Icc l u, ce Q z d m s ≤ ce Q z d m b := by
  dsimp
  split_ifs with hm
  · refine ⟨⟨h,le_rfl⟩,?_⟩
    rintro s ⟨hs,hu⟩
    rcases hu.eq_or_lt with rfl|he
    · exact le_rfl
    · exact (solution_scale_iff hq z d m (hl.trans_le hs) he).mpr hm
  · refine ⟨⟨le_rfl,h⟩,?_⟩
    rintro s ⟨hs,_⟩
    rcases hs.eq_or_lt with rfl|he
    · exact le_rfl
    · exact le_of_not_ge (mt (solution_scale_iff hq z d m hl he).mp hm)

theorem solution_mixture {a low hi actualLow actualHi w : ℝ} (hw : 7/200 ≤ w) (hw2 : w ≤ 9/250)
    (ha : 1/50 < a) (hb : a < 11/400)
    (h₁ : low ≤ 1/1000) (h₂ : hi ≤ 1/2)
    (h₃ : 0 ≤ actualLow) (h₄ : 4/5 ≤ actualHi) :
    (1-w)*low + w*hi < a ∧ a < (1-w)*actualLow + w*actualHi := by
  have hn : 0 ≤ w := by linarith
  have hp : 0 ≤ 1-w := by linarith
  constructor
  · linarith [mul_le_mul_of_nonneg_left h₁ hp, mul_le_mul_of_nonneg_left h₂ hn]
  · linarith [mul_nonneg hp h₃, mul_le_mul_of_nonneg_left h₄ hn]

theorem solution_arguments {m l s : ℝ} (h : m ∈ Set.Icc (198/1000 : ℝ) (199/1000))
    (g : l ∈ Set.Icc (1/100 : ℝ) (15/1000)) (hs : 0 < s) (e : s^2 = 7/8000) :
    37/10 ≤ 2+(1/10-l)/(1/20) ∧ 0 ≤ 2+(1/10-m)/(1/20) ∧
    2+(1/10-m)/s < -(5/4) := by
  have b : s < 3/100 := by nlinarith
  refine ⟨by linarith [g.2], by linarith [h.2],?_⟩
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ hs]
  linarith [h.1]

theorem solution_uniform {ι : Type} (crit : ι → ℝ) (err : ι → ℝ → ℝ)
    (a d : ℝ) (h : ∀ i x, err i x ≤ a ↔ crit i ≤ x) :
    (∀ i, err i d ≤ a) ↔ d ∈ upperBounds (Set.range crit) := by
  simp [upperBounds, h]

theorem solution_loss {ι : Type} (base crit : ι → ℝ) (loss : ℝ) :
    (∀ i, crit i ≤ base i - loss) ↔
    loss ∈ lowerBounds (Set.range (fun i => base i - crit i)) := by
  simp only [lowerBounds, Set.mem_ofPred_eq, Set.forall_mem_range]
  exact forall_congr' fun i => by constructor <;> intro h <;> linarith

theorem solution_mean_cut {ι : Type} [Fintype ι] (w : ι → ℝ) (err : ι → ℝ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (mass : ∃ i, 0 < w i)
    (hc : ∀ i, Continuous (err i)) (hd : ∀ i, StrictAnti (err i))
    {l u a : ℝ} (h : l ≤ u) (hl : a ≤ ∑ i, w i * err i l)
    (hu : ∑ i, w i * err i u ≤ a) :
    ∃! c : ℝ, (∑ i, w i * err i c) = a ∧
      ∀ x, (∑ i, w i * err i x) ≤ a ↔ c ≤ x := by
  let f := fun x => ∑ i, w i * err i x
  have hf : Continuous f := continuous_finsetSum _ fun i _ => continuous_const.mul (hc i)
  have hs : StrictAnti f := by
    intro x y hxy
    obtain ⟨j,hj⟩ := mass
    exact Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left ((hd i) hxy).le (hw i))
      ⟨j,Finset.mem_univ _,mul_lt_mul_of_pos_left (hd j hxy) hj⟩
  obtain ⟨c,_,he⟩ := intermediate_value_Icc' h hf.continuousOn
    (show a ∈ Set.Icc (f u) (f l) from ⟨hu,hl⟩)
  refine ⟨c,⟨he,?_⟩,?_⟩
  · intro x
    change f x ≤ a ↔ c ≤ x
    rw [← he, hs.le_iff_ge]
  · intro x hx
    exact hs.injective (hx.1.trans he.symm)

theorem solution_decision_average {ι : Type} [Fintype ι] (w e : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1)
    {a : ℝ} (h : ∀ i, e i ≤ a) :
    ∑ i, w i * e i ≤ a := by
  calc
    _ ≤ ∑ i, w i * a := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)
    _ = a := by rw [← Finset.sum_mul,mass,one_mul]

theorem solution_binary_support {ι : Type} [Fintype ι] (w x : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) {a b : ℝ} (ha : 0 ≤ a) :
    (∑ i ∈ Finset.univ.filter (fun i => b ≤ x i), w i) ≤ a ↔
    ∀ j, a < ∑ i ∈ Finset.univ.filter (fun i => x j ≤ x i), w i → x j < b := by
  constructor
  · intro h j hj
    by_contra! ht
    have sub : Finset.univ.filter (fun i => x j ≤ x i) ⊆
        Finset.univ.filter (fun i => b ≤ x i) := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, ht.trans (Finset.mem_filter.mp hi).2⟩
    exact (not_lt.mpr h) (hj.trans_le
      (Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => hw i)))
  · intro h
    let s := Finset.univ.filter (fun i => b ≤ x i)
    change ∑ i ∈ s, w i ≤ a
    by_cases hn : s.Nonempty
    · obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image s x hn
      have sub : s ⊆ Finset.univ.filter (fun i => x j ≤ x i) := by
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmin i hi⟩
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => hw i))
        (le_of_not_gt (fun he => (not_lt.mpr (Finset.mem_filter.mp hj).2) (h j he)))
    · simpa [Finset.not_nonempty_iff_eq_empty.mp hn] using ha

end BioProblems.Proofs.NoninferiorityEnvelope
