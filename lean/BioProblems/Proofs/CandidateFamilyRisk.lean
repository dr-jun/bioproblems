import BioProblems.Statements.CandidateFamilyRisk
open BioProblems.Statements.CandidateFamilyRisk

namespace BioProblems.Proofs.CandidateFamilyRisk

/- PMC8142878 · Hypotheses (1a,b), (2), Control the Error Rate, Case 1 and Case 2, Discussion · https://pmc.ncbi.nlm.nih.gov/articles/PMC8142878/ -/
theorem solution_upper (a x y z : ℝ) (h : valid a x y z) :
    x+y+z ≤ min 1 (2*a) := by
  rcases h with ⟨⟨_,_,hz,hs⟩,hx,hy⟩
  exact le_min hs (by linarith)

theorem solution_sharp (a : ℝ) (ha : 0 ≤ a) (hu : a ≤ 1) :
    ∃ x y z, valid a x y z ∧ x+y+z = min 1 (2*a) := by
  by_cases h : 2*a ≤ 1
  · rw [min_eq_right h]
    refine ⟨a,a,0,?_⟩
    unfold valid law
    refine ⟨⟨⟨ha,ha,le_rfl,by linarith⟩,by linarith,by linarith⟩,by ring⟩
  · rw [min_eq_left (by linarith)]
    refine ⟨1-a,1-a,2*a-1,?_⟩
    unfold valid law
    refine ⟨⟨⟨by linarith,by linarith,by linarith,by linarith⟩,by linarith,by linarith⟩,by ring⟩

theorem solution_bonferroni (a b x y z : ℝ) (h : law x y z)
    (hx : x+z ≤ b) (hy : y+z ≤ a-b) :
    x+y+z ≤ a := by linarith [h.2.2.1]

theorem solution_selection (x y z f g : ℝ) (h : law x y z) (hf : f ≤ x+z)
    (hg : g ≤ y+z) (ht : f+g ≤ x+y+z) (a : ℝ) (hx : x+z ≤ a) (hy : y+z ≤ a) :
    f ≤ a ∧ g ≤ a ∧ f+g ≤ min 1 (2*a) :=
  ⟨hf.trans hx,hg.trans hy,ht.trans (solution_upper a x y z ⟨h,hx,hy⟩)⟩

theorem solution_dependent_counter :
    valid (1/40) 0 0 (1/40) ∧ (1/40 : ℝ) > (1/40 : ℝ)^2 ∧
    law (0.060-0.026) 0 0.026 ∧ (0.026 : ℝ) > 0.025 := by norm_num [valid,law]

theorem solution_intersection (a x y z : ℝ) (h : valid a x y z) :
    z ≤ a ∧ (z = (x+z)*(y+z) → z ≤ a^2) := by
  rcases h with ⟨⟨hx,hy,hz,_⟩,hu,hv⟩
  refine ⟨by linarith,fun he => ?_⟩
  calc
    z = (x+z)*(y+z) := he
    _ ≤ a*a := mul_le_mul hu hv (by linarith) (by linarith)
    _ = a^2 := (sq a).symm

theorem solution_exact_alloc (a b c : ℝ) (ha : a < 1)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hbu : b ≤ 1) (hcu : c ≤ 1) :
    (∀ x y z, law x y z → x+z ≤ b → y+z ≤ c → x+y+z ≤ a) ↔ b+c ≤ a := by
  constructor
  · intro h
    by_cases ht : b+c ≤ 1
    · have k := h b c 0 ⟨hb,hc,le_rfl, by linarith⟩ (by linarith) (by linarith)
      linarith
    · have k := h (1-c) (1-b) (b+c-1) ⟨by linarith,by linarith,by linarith,by linarith⟩
        (by linarith) (by linarith)
      linarith
  · intro he x y z hz hx hy
    linarith [hz.2.2.1]

theorem solution_miss (x y z : ℝ) (h : law x y z) :
    0 ≤ 1-(x+y+z) ∧ 1-(x+y+z) ≤ min (1-(x+z)) (1-(y+z)) ∧
    max 0 (1-(x+z)-(y+z)) ≤ 1-(x+y+z) := by
  rcases h with ⟨hx,hy,hz,hs⟩
  exact ⟨by linarith,le_min (by linarith) (by linarith),max_le (by linarith) (by linarith)⟩

end BioProblems.Proofs.CandidateFamilyRisk
