import BioProblems.Statements.LineageSwitchCurvature
open BioProblems.Statements.LineageSwitchCurvature

namespace BioProblems.Proofs.LineageSwitchCurvature

/- arXiv:2104.04227v1, Intro main theorem, Preliminary results system, At_most_bistability.tex theorem and curvature criterion · https://arxiv.org/abs/2104.04227 -/
open Set
theorem solution_curvature (F : ℝ → ℝ)
    (hp : ∀ x : ℝ, 0 < x → 0 < deriv F x)
    (hc : StrictConvexOn ℝ (Ioi (0 : ℝ)) (fun x => 1 / Real.sqrt (deriv F x))) :
    Arch F := by
  intro u x v hu hx hv du dv
  have h : 0 < v-u := by linarith
  have a : 0 < (v-x)/(v-u) := div_pos (by linarith) h
  have b : 0 < (x-u)/(v-u) := div_pos (by linarith) h
  have s : (v-x)/(v-u) + (x-u)/(v-u) = 1 := by field_simp; ring
  have z := hc.2 (show u ∈ Ioi (0 : ℝ) from hu)
    (show v ∈ Ioi (0 : ℝ) from by simp; linarith) (by linarith) a b s
  have e : (v-x)/(v-u) * u + (x-u)/(v-u) * v = x := by field_simp; ring
  simp only [smul_eq_mul, e, du, dv, Real.sqrt_one, div_one, mul_one, s] at z
  have p := hp x (by linarith)
  have q := (div_lt_iff₀ (Real.sqrt_pos.2 p)).mp z
  nlinarith [Real.sq_sqrt p.le]

lemma between (F : ℝ → ℝ) (h : Curve F) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (fa : F a = a) (fb : F b = b) :
    ∃ u ∈ Ioo a b, deriv F u = 1 := by
  obtain ⟨u,hu,e⟩ := exists_deriv_eq_slope F hab
    (h.1.mono (fun _ hx => le_trans ha hx.1))
    (h.2.1.mono (fun _ hx => lt_of_le_of_lt ha hx.1))
  exact ⟨u,hu,by rw [e,fa,fb,div_self (sub_ne_zero.mpr hab.ne')]⟩

theorem solution_middle_unstable (F : ℝ → ℝ) (h : Curve F) {a b c : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hbc : b < c)
    (fa : F a = a) (fb : F b = b) (fc : F c = c) : 1 < deriv F b := by
  obtain ⟨u,hu,e⟩ := between F h ha hab fa fb
  obtain ⟨v,hv,j⟩ := between F h (by linarith) hbc fb fc
  exact h.2.2 u b v (ha.trans_lt hu.1) hu.2 hv.1 e j

theorem solution_no_four (F : ℝ → ℝ) (h : Curve F) {a b c d : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (fa : F a = a) (fb : F b = b) (fc : F c = c) (fd : F d = d) : False := by
  obtain ⟨u,hu,e⟩ := between F h ha hab fa fb
  obtain ⟨v,hv,j⟩ := between F h (by linarith) hbc fb fc
  obtain ⟨w,hw,k⟩ := between F h (by linarith) hcd fc fd
  exact (h.2.2 u v w (ha.trans_lt hu.1) (hu.2.trans hv.1) (hv.2.trans hw.1) e k).ne' j

/-- Twice the corrected curvature numerator on composing two increasing maps
or two decreasing maps. Here p,q,r are the outer derivatives, s,t,u the inner. -/
theorem solution_chain (p q r s t u : ℝ) :
    3*(q*s^2+p*t)^2 - 2*(p*s)*(r*s^3+3*q*s*t+p*u) =
      (3*q^2-2*p*r)*s^4 + p^2*(3*t^2-2*s*u) := by ring

theorem solution_derivative_test :
    (1 : ℝ)*6 > (-2 : ℝ)^2 ∧ 3*(-2 : ℝ)^2 - 2*1*6 = 0 ∧
    ∀ p q r : ℝ, 0 < p → (0 ≤ (3*q^2-2*p*r)/(4*p^2) ↔ p*r ≤ 3/2*q^2) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro p q r hp
  rw [le_div_iff₀ (by positivity : 0 < 4*p^2)]
  constructor <;> intro h <;> linarith

end BioProblems.Proofs.LineageSwitchCurvature
