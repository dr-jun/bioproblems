import BioProblems.Statements.TumorDelayPositiveCone

open BioProblems.Statements.TumorDelayPositiveCone

namespace BioProblems.Proofs.TumorDelayPositiveCone

noncomputable section

open Real

theorem solution_escape : TargetEscape := by
  refine ⟨by unfold past; fun_prop, ?_, by norm_num [past, path], ?_, ?_⟩
  · intro s hs
    exact lt_min (by norm_num) (by linarith [hs.2])
  · intro t ht
    have hp : past (t-1) = 1 := min_eq_left (by linarith [ht.2])
    rw [hp]
    refine ⟨?_, ?_, ?_⟩
    · norm_num [rhsX]
      exact hasDerivAt_const _ _
    · norm_num [rhsY]
      exact hasDerivAt_const _ _
    · convert! ((Real.hasDerivAt_exp t).const_mul (3/4)).const_sub 1 using 1
      unfold rhsZ path
      ring
  · unfold path
    linarith [Real.add_one_lt_exp (by norm_num : (1:ℝ)/2 ≠ 0)]

theorem solution_threshold : TargetThreshold := by
  intro d P z₀ t hd
  refine ⟨by simp [firstStep], ?_, ?_⟩
  · have h := ((((hasDerivAt_id' t).const_mul d).exp).const_mul (z₀-P/d)).const_add (P/d)
    convert! h using 1
    unfold firstStep
    field_simp
    ring
  · rw [firstStep, exp_neg, ← mul_le_mul_iff_left₀ (exp_pos (d*t))]
    field_simp
    constructor <;> intro h <;> linarith

theorem solution_equilibria : TargetEquilibria := by
  intro a b c d ha hb hc hd
  refine ⟨by simp [steady, rhsY, hc.ne'], ?_, ?_⟩
  · simp [steady, rhsX, rhsY, rhsZ, mul_div_cancel₀ _ hb.ne']
  constructor
  · rintro ⟨x,y,z,hx,_,hz,h₁,h₂,h₃⟩
    unfold rhsZ at h₃
    have he := mul_right_cancel₀ hz.ne' (sub_eq_zero.mp h₃)
    subst y
    unfold rhsX at h₁
    unfold rhsY at h₂
    have hxd : x < d := by
      have hlt : d*z/(1+z) < d := (div_lt_iff₀ (by positivity : 0 < 1+z)).mpr (by linarith)
      linarith
    constructor <;> nlinarith
  · rintro ⟨hlo, hhi⟩
    let x := (b*d-c)/a
    have hx : 0 < x := by unfold x; exact div_pos (by linarith) ha
    have hdx : x < d := (div_lt_iff₀ ha).mpr (by linarith)
    have hden := sub_pos.mpr hdx
    refine ⟨x,d,x/(d-x),hx,hd,div_pos hx hden,?_,?_,by simp [rhsZ]⟩
    · have h : 0 < 1+x/(d-x) := by positivity
      unfold rhsX
      field_simp
      ring
    · unfold rhsY x
      field_simp
      ring

theorem solution_spectrum : TargetSpectrum := by
  intro a b d y z l E hz
  simp [pencil, Matrix.det_fin_three, printed]
  field_simp
  ring

theorem solution_spectral_witness :
    (pencil 2 2 1 1 1 0 1).det = 1/2 ∧ printed 2 2 1 1 1 0 1 = 1 := by
  rw [solution_spectrum _ _ _ _ _ _ _ (by norm_num)]
  norm_num [printed]

/-- The tumor-free characteristic factor keeps its delay. -/
theorem solution_tumor_free (a b d y l E : ℂ) :
    (pencil a b d y 0 l E).det = (l+1)*(l+b)*(l-d+y*E) := by
  simp [pencil, Matrix.det_fin_three]

/-- b=d=1, c=3, Δ=1. The listed λ=d−c/b=−2 is not a root. -/
theorem solution_tumor_free_witness :
    (pencil 2 1 1 3 0 (-2) (↑(Real.exp 2))).det ≠ 0 := by
  rw [solution_tumor_free]
  have h : (-2-1+3*Real.exp 2) ≠ 0 := by linarith [Real.add_one_lt_exp (by norm_num : (2:ℝ) ≠ 0)]
  have h' : (-2-1+3*(↑(Real.exp 2):ℂ)) ≠ 0 := by exact_mod_cast h
  exact mul_ne_zero (by norm_num) h'

/-- In (4.1) the derivative of the non-delayed cubic alone uses −b in
place of −d. This check is independent of the missing E² term. -/
theorem solution_cubic_derivative (b d l : ℝ) :
    HasDerivAt (fun u => u^3+(1+b-d)*u^2+(b-d-b*d)*u-b*d)
      (3*l^2+2*(1+b-d)*l+(b-d-b*d)) l ∧
    (3*l^2+2*(1+b-d)*l+(b-d-b*d) = 3*l^2+2*(1+b-d)*l+(b-b*d-b) ↔ b = d) := by
  constructor
  · convert! (((((hasDerivAt_id' l).pow 3).add
      (((hasDerivAt_id' l).pow 2).const_mul (1+b-d))).add
      ((hasDerivAt_id' l).const_mul (b-d-b*d))).sub_const (b*d)) using 1
    ring
  · constructor <;> intro h <;> linarith

theorem solution_bounds_witness :
    (max 0 (3-1*2) : ℝ) < 3 ∧ (3:ℝ) < 3*2 ∧
    ¬ ∃ x y z, 0 < x ∧ 0 < y ∧ 0 < z ∧ steady 1 3 3 2 x y z := by
  rw [(solution_equilibria 1 3 3 2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.2]
  norm_num

end

end BioProblems.Proofs.TumorDelayPositiveCone
