import BioProblems.Statements.NivolumabPairedCost
open BioProblems.Statements.NivolumabPairedCost

namespace BioProblems.Proofs.NivolumabPairedCost

/- PMC13815126 · Methods (Dosing definitions, Cost calculation), Tables 1–4 and supplementary vial comparison · https://pmc.ncbi.nlm.nih.gov/articles/PMC13815126/ -/
theorem solution_match : (80:ℝ)=80*1 ∧ (240:ℝ)=80*3 ∧ (360:ℝ)=80*(9/2) ∧ (480:ℝ)=80*6 := by
  norm_num

theorem solution_sign (p k w : ℝ) (hp : 0 < p) (hk : 0 < k) :
    (0 < paired p k w ↔ w < 80) ∧ (paired p k w = 0 ↔ w = 80) ∧
    (paired p k w < 0 ↔ 80 < w) := by
  have h : paired p k w = p*k*(80-w) := by unfold paired; ring
  rw [h]
  constructor
  · rw [mul_pos_iff_of_pos_left (mul_pos hp hk),sub_pos]
  constructor
  · rw [mul_eq_zero,or_iff_right (mul_pos hp hk).ne',sub_eq_zero,eq_comm]
  · rw [← mul_zero (p*k),mul_lt_mul_iff_right₀ (mul_pos hp hk),sub_neg]

theorem solution_majorities {ι : Type} [Fintype ι] (s t : Finset ι)
    (hs : Fintype.card ι < 2*s.card) (ht : Fintype.card ι < 2*t.card) :
    ∃ i ∈ s, i ∈ t := by
  classical
  by_contra h
  have hd : Disjoint s t := Finset.disjoint_left.mpr (fun {_} hi hj => h ⟨_,hi,hj⟩)
  have hb := Finset.card_le_univ (s ∪ t)
  rw [Finset.card_union_of_disjoint hd] at hb
  omega

theorem solution_paired_bound {ι : Type} [Fintype ι] (p m d : ℝ) (w k z : ι → ℝ)
    (hp : 0 < p) (hk : ∀ i, 1 ≤ k i) (hw : middle w m) (hm : m ≤ 5965/100)
    (hz : ∀ i, z i ≤ 11/10*w i) (hd : middle (fun i => paired p (k i) (z i)) d) :
    p * (2877/200) ≤ d := by
  obtain ⟨i,hi,hj⟩ := solution_majorities _ _ hw.1 hd.1
  have hw' := (Finset.mem_filter.mp hi).2
  have hu := (Finset.mem_filter.mp hj).2
  have hx : 2877/200 ≤ 80-z i := by linarith [hz i]
  have hy : 2877/200 ≤ k i*(80-z i) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (hk i)) (show 0 ≤ 80-z i by linarith)]
  change paired p (k i) (z i) ≤ d at hu
  unfold paired at hu
  linarith [mul_le_mul_of_nonneg_left hy hp.le]

theorem solution_order {ι : Type} [Fintype ι] (f g : ι → ℝ) (a b : ℝ)
    (hf : middle f a) (hg : middle g b) (h : ∀ i, f i ≤ g i) : a ≤ b := by
  obtain ⟨i,hi,hj⟩ := solution_majorities _ _ hf.2 hg.1
  exact le_trans (Finset.mem_filter.mp hi).2 ((h i).trans (Finset.mem_filter.mp hj).2)

theorem solution_vials (cost : ℝ → ℝ) (feasible : ℝ → ℝ → Prop)
    (enlarge : ∀ x y r, x ≤ y → feasible y r → feasible x r)
    (has : ∀ x, feasible x (cost x)) (op : ∀ x r, feasible x r → cost x ≤ r) :
    Monotone cost := by
  intro x y h
  exact op x _ (enlarge x y _ h (has y))

theorem solution_aggregates : (311443:ℝ)-251750≠89540 ∧ (89540:ℝ)-72394=17146 ∧
    (369000:ℝ)-277520=91480 ∧ (369000+3/10:ℝ)-(277520-3/10)=91480+6/10 ∧
    (0:ℝ)<63586 ∧ (0:ℝ)<86945 := by norm_num

theorem solution_relative (p k w : ℝ) (hp : 0 < p) (hk : 0 < k) (hw : 0 < w) :
    paired p k w / (p*(k*w)) = 80/w-1 := by
  unfold paired
  field_simp

theorem solution_relative_median {ι : Type} [Fintype ι] (w : ι → ℝ) (m : ℝ)
    (h : middle w m) (hm : 0 < m) (hw : ∀ i, 0 < w i) :
    middle (fun i => 80/w i - 1) (80/m-1) := by
  have key (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      80/x-1 ≤ 80/y-1 ↔ y ≤ x := by
    rw [sub_le_sub_iff_right,div_le_div_iff₀ hx hy]
    constructor <;> intro hh <;> linarith
  unfold middle
  simp only [key _ _ (hw _) hm,key _ _ hm (hw _)]
  exact ⟨h.2,h.1⟩

theorem solution_relative_rounding :
    (5955:ℝ)/100 < 5964/100 ∧ (5964:ℝ)/100 < 5965/100 ∧
    (3405:ℝ)/10000 < 80/(5964/100)-1 ∧ 80/(5964/100)-1 < (3415:ℝ)/10000 := by norm_num

end BioProblems.Proofs.NivolumabPairedCost
