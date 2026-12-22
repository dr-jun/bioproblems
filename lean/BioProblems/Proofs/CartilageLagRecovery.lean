import BioProblems.Statements.CartilageLagRecovery
open BioProblems.Statements.CartilageLagRecovery

namespace BioProblems.Proofs.CartilageLagRecovery

/- PMC7412864 · Drug uptake and diffusion measurements, equations (1)–(4) in ugt1, ugt2, ugt4, ugt6 · https://pmc.ncbi.nlm.nih.gov/articles/PMC7412864/ -/
theorem solution_boundary (k l : ℝ) : signal k l l = 0 := by simp [signal]

theorem solution_identification {k l a b u v : ℝ} (hk : 0 < k) (hl : l < a)
    (hb : a < b) (hu : u=signal k l a) (hv : v=signal k l b) :
    u < v ∧ (v-u)/(b-a)=k ∧ (a*v-b*u)/(v-u)=l := by
  rw [signal, max_eq_left (sub_nonneg.mpr hl.le)] at hu
  rw [signal, max_eq_left (sub_nonneg.mpr (hl.trans hb).le)] at hv
  have h : u < v := by nlinarith
  refine ⟨h, (div_eq_iff (sub_pos.mpr hb).ne').mpr ?_,
    (div_eq_iff (sub_pos.mpr h).ne').mpr ?_⟩
  · rw [hu,hv]
    ring
  · rw [hu,hv]
    ring

theorem solution_one_point :
    signal 2 2 3 = signal 1 1 3 ∧ (1:ℝ)^2/(6*2) ≠ 1^2/(6*1) := by
  norm_num [signal]

theorem solution_scale {l s : ℝ} (hl : 0 < l) (hs : 0 < s) (h : ℝ) :
    (s*h)^2/(6*(s^2*l))=h^2/(6*l) := by field_simp

end BioProblems.Proofs.CartilageLagRecovery
