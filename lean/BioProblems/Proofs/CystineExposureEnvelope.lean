import BioProblems.Statements.CystineExposureEnvelope
open BioProblems.Statements.CystineExposureEnvelope

namespace BioProblems.Proofs.CystineExposureEnvelope

/- PMC8572678 · Response factor (ufd1), Fig. 3 and Table 2, tissue distribution · https://pmc.ncbi.nlm.nih.gov/articles/PMC8572678/ -/
theorem solution_calibration {a b u f c : ℝ} (ha : a ≠ 0) :
    a*c=u*f-b ↔ c=(u*f-b)/a := by rw [eq_div_iff ha,mul_comm c]

theorem solution_scale_symmetry {a b u f c : ℝ} (h : a*c=u*f-b)
    (l : ℝ) : (l*a)*c=u*(l*f)-l*b := by linear_combination l*h

theorem solution_interval {a u lo hi b c : ℝ} (ha : 0 < a) (hu : 0 < u) :
    (∃ f ∈ Set.Icc lo hi, a*c=u*f-b) ↔ c ∈ Set.Icc ((u*lo-b)/a) ((u*hi-b)/a) := by
  rw [Set.mem_Icc, div_le_iff₀ ha, le_div_iff₀ ha]
  constructor
  · rintro ⟨f,⟨hl,hh⟩,hf⟩
    constructor <;> nlinarith
  · rintro ⟨hl,hh⟩
    refine ⟨(a*c+b)/u,⟨(le_div_iff₀ hu).mpr ?_,(div_le_iff₀ hu).mpr ?_⟩,?_⟩
    · linarith
    · linarith
    · field_simp
      ring

theorem solution_auc_order {a b c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    a/c < b/d ↔ a*d < b*c := div_lt_div_iff₀ hc hd

theorem solution_mouse_order :
    (1808:ℝ)/11955 < 759/4089 ∧ (759:ℝ)/4089 < 2742/11955 ∧
    (2742:ℝ)/11955 < 6917/27002 ∧ (6917:ℝ)>2*1808 := by norm_num

theorem solution_area_not_profile (b h t : ℝ) :
    ((b-h)+2*(b+h)+(b-h))*t/2 = (b+2*b+b)*t/2 := by ring

end BioProblems.Proofs.CystineExposureEnvelope
