import BioProblems.Statements.IgGInverseClock
open BioProblems.Statements.IgGInverseClock

namespace BioProblems.Proofs.IgGInverseClock

/- PMC5355465, Eqs. (1)–(27), sections 2.2–3.3, Figs. 6 and 8 · https://pmc.ncbi.nlm.nih.gov/articles/PMC5355465/ -/
theorem solution_jacobian_defect (b c k v x : ℝ) (h : 0<k+x) :
    (-b-c+k*v/(k+x)^2)-(-b-c-v*x/(k+x)^2)=v/(k+x) := by
  field_simp
  ring

theorem solution_sign (c k v x : ℝ) (hk : 0<k) (hv : 0<v)
    (hx : 0≤x) (hc : v/k<c) : 0<c-k*v/(k+x)^2 := by
  have hl : 0<k+x := by linarith
  have hc' := (div_lt_iff₀ hk).mp hc
  have hp : 0<c := lt_trans (div_pos hv hk) hc
  rw [sub_pos,div_lt_iff₀ (by positivity)]
  nlinarith [mul_lt_mul_of_pos_left hc' hk, mul_nonneg hp.le (show 0≤2*k*x+x^2 by positivity)]

theorem solution_spectral_gap (a b f : ℝ) (ha : 0<a) (hb : 0<b) (hf : 0<f) :
    0<(a+b+f)^2-4*a*f ∧ poly a b f a < 0 := by
  unfold poly
  constructor
  · nlinarith [sq_nonneg (a+b-f),mul_pos hb hf]
  · nlinarith [mul_pos ha hb]

theorem solution_inverse (a b c v k x u : ℝ) (hk : 0<k+x) :
    poly a b (net c k v x) u=0 ↔ x*poly a b c u=v*(a-u)-k*poly a b c u := by
  unfold net poly
  rw [← mul_eq_zero_iff_left hk.ne']
  field_simp
  constructor <;> intro h <;> linarith

theorem solution_no_cancel (a b c : ℝ) (ha : 0<a) (hb : 0<b) :
    poly a b c a ≠ 0 := by unfold poly; nlinarith [mul_pos ha hb]

theorem solution_coefficients (a b c v k A B C V K : ℝ) (ha : 0<a) (hv : 0<v)
    (h1 : a+b+c=A+B+C) (h2 : a*c=A*C) (h3 : -k= -K)
    (h4 : v+k*(a+b+c)=V+K*(A+B+C)) (h5 : v*a-k*(a*c)=V*A-K*(A*C)) :
    a=A ∧ b=B ∧ c=C ∧ v=V ∧ k=K := by
  have hk : k=K := by linarith
  have hV : v=V := by rw [h1,hk] at h4; linarith
  rw [h2,hk,← hV] at h5
  have hA : a=A := mul_left_cancel₀ hv.ne' (by linarith : v*a=v*A)
  rw [← hA] at h2
  have hC := mul_left_cancel₀ ha.ne' h2
  exact ⟨hA,by linarith,hC,hV,hk⟩

theorem solution_root_counter :
    poly 1 1 1 1 ≠ 0 ∧ (1:ℝ)^2-3*1+2=0 ∧ (1:ℝ)^2-4*1+3=0 ∧ (3:ℝ)≠4 := by
  norm_num [poly]

end BioProblems.Proofs.IgGInverseClock
