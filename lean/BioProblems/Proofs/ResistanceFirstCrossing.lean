import BioProblems.Statements.ResistanceFirstCrossing

/- 10.1002/2211-5463.13129 • Eqs (7)–(12), Optimal dosage for containment
   First emergence during a fixed horizon vs the maximizer of (12) with positive integer times, dose box, spacing and terminal gap, linear PKPD and two clones. Test the general equivalence, distinguish Table 2 simulations. See the accompanying proof for the analytical steps. -/
namespace BioProblems.Proofs.ResistanceFirstCrossing
open BioProblems.Statements.ResistanceFirstCrossing
noncomputable section

open Set
theorem solution_only_time {T : ℕ} (h : 4 ≤ T) (k : T+4 ≤ 8) : T = 4 := by omega

theorem solution_ratio (x y g c u : ℝ) (hx : 0 < x) :
    (((g-(2+u)-c/100)*y+u*x)*x-y*((g-1-u-101*c/100)*x))/x^2 =
      (c-1)*(y/x)+u := by field_simp; ring

theorem solution_first_exists (f : ℝ → ℝ) {b : ℝ} (hb : 0 < b)
    (hc : Continuous f) (h0 : f 0 < 1) (he : 1 < f b) :
    ∃ t ∈ Ioo (0:ℝ) b, f t = 1 ∧ ∀ s ∈ Ico 0 t, f s < 1 := by
  have hn : (Icc 0 b ∩ f ⁻¹' Ici 1).Nonempty := ⟨b,⟨hb.le,le_rfl⟩,he.le⟩
  have hk : IsCompact (Icc 0 b ∩ f ⁻¹' Ici 1) := isCompact_Icc.inter_right (isClosed_Ici.preimage hc : IsClosed (f ⁻¹' Ici 1))
  obtain ⟨t, ⟨⟨ht,htb⟩,hlt⟩, hmin⟩ := hk.exists_isLeast hn
  change 1 ≤ f t at hlt
  have lt0 : 0 < t := ht.lt_of_ne (by rintro rfl; linarith)
  have pre : ∀ s ∈ Ico 0 t, f s < 1 := by
    intro s hs
    by_contra! h
    exact hs.2.not_ge (hmin ⟨⟨hs.1,hs.2.le.trans htb⟩,h⟩)
  have eq : f t = 1 := by
    by_contra h
    obtain ⟨s,hs,hs'⟩ := intermediate_value_Ioo lt0.le
      hc.continuousOn (show (1:ℝ) ∈ Ioo (f 0) (f t) from
      ⟨h0,lt_of_le_of_ne hlt (Ne.symm h)⟩)
    exact (pre s ⟨hs.1.le,hs.2⟩).ne hs'
  exact ⟨t,⟨lt0,htb.lt_of_ne (by intro h; rw [h] at eq; linarith)⟩,eq,pre⟩

/-- The compact last-equality problem has a maximizer. Every such dose has
    a strictly earlier first hit than the smaller feasible dose. -/
theorem solution_reversal (r : ℝ → ℝ → ℝ)
    (c : ∀ d ∈ Icc (8:ℝ) 10, Continuous (r d))
    (ct : ContinuousOn (fun d => r d 4) (Icc (8:ℝ) 10))
    (mono : ∀ t ∈ Ioc (0:ℝ) 4, StrictMonoOn (fun d => r d t) (Icc (8:ℝ) 10))
    (h0 : ∀ d ∈ Icc (8:ℝ) 10, r d 0 < 1)
    (peak : 1 < r 8 2) (low : r 8 4 < 1) (high : 1 < r 10 4) :
    (∃ d, maximizes r d 4) ∧
    ∃ t, first r 8 t ∧ ∀ d s, maximizes r d s → ∃ u, first r d u ∧ u < t := by
  have h8 : (8:ℝ) ∈ Icc (8:ℝ) 10 := by norm_num
  obtain ⟨d,hd,h⟩ := intermediate_value_Icc (by norm_num : (8:ℝ) ≤ 10) ct
    (show (1:ℝ) ∈ Icc (r 8 4) (r 10 4) from ⟨low.le,high.le⟩)
  have opt : maximizes r d 4 := ⟨hd,⟨⟨by norm_num,le_rfl⟩,h⟩,fun _ _ _ hs => hs.1.2⟩
  obtain ⟨t,ht,et,pre⟩ := solution_first_exists (r 8) (by norm_num : (0:ℝ) < 2)
    (c 8 h8) (h0 8 h8) peak
  have h4 : t ≤ 4 := by linarith [ht.2]
  refine ⟨⟨d,opt⟩,t,⟨⟨⟨ht.1.le,h4⟩,et⟩,pre⟩,?_⟩
  rintro e s ⟨he,hs,hmax⟩
  have se := le_antisymm hs.1.2 (hmax d hd 4 opt.2.1)
  have ed : 8 < e := he.1.lt_of_ne (by
    rintro rfl
    have heq := hs.2
    rw [se] at heq
    linarith)
  have hp : 1 < r e t := et ▸ (mono t ⟨ht.1,h4⟩ h8 he ed : r 8 t < r e t)
  obtain ⟨u,hu,eu,pu⟩ := solution_first_exists (r e) ht.1
    (c e he) (h0 e he) hp
  exact ⟨u,⟨⟨⟨hu.1.le,hu.2.le.trans h4⟩,eu⟩,pu⟩,hu.2⟩

theorem solution_hill (e k c : ℝ) (hk : 0 < k) (hc : 0 < c) :
    e/k*c-e*c/(k+c) = e*c^2/(k*(k+c)) ∧
    (1:ℝ)*c^2/(1+c^2)/c = c/(1+c^2) := by
  constructor <;> field_simp
  ring

theorem solution_hill_counter :
    (1:ℝ)/2^2/(1+(1/2)^2) ≠ 1/2 ∧
    Filter.Tendsto (fun c : ℝ => c/(1+c^2)) (nhds 0) (nhds 0) := by
  constructor
  · norm_num
  have h : Continuous (fun c : ℝ => c/(1+c^2)) := by
    exact continuous_id.div (continuous_const.add (continuous_id.pow 2)) (fun x => by dsimp; positivity)
  simpa using h.tendsto 0

end
end BioProblems.Proofs.ResistanceFirstCrossing
