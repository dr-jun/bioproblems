import BioProblems.Statements.InfantMaturation

namespace BioProblems.Proofs.InfantMaturation
open BioProblems.Statements.InfantMaturation

theorem solution_maturation (x y t : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 < t) :
    hill x t < hill y t ↔ x < y := by
  unfold hill
  rw [div_lt_div_iff₀ (by linarith : 0 < x+t) (by linarith : 0 < y+t)]
  constructor
  · intro h
    apply lt_of_mul_lt_mul_right _ ht.le
    nlinarith
  · intro h
    nlinarith [mul_lt_mul_of_pos_right h ht]

theorem solution_ambiguity (u g s G S r : ℝ) :
    renal u (g+r*S) (s-r*G) G S = renal u g s G S := by
  unfold renal
  ring

theorem solution_two_profiles (g s x y G S H T : ℝ)
    (hd : G*T ≠ H*S) (ha : g*G+s*S=x*G+y*S) (hb : g*H+s*T=x*H+y*T) :
    g=x ∧ s=y := by
  have h : G*T-H*S ≠ 0 := sub_ne_zero.mpr hd
  constructor
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (g-x)*(G*T-H*S)=0 by linear_combination T*ha-S*hb)).resolve_right h
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (s-y)*(G*T-H*S)=0 by linear_combination G*hb-H*ha)).resolve_right h

theorem solution_tail (n fail : ℕ) (h : fail ≤ n) :
    (9*n < 10*(n-fail) ↔ 10*fail < n) ∧
    (9*n ≤ 10*(n-fail) ↔ 10*fail ≤ n) := by omega

theorem solution_order_stat {n : ℕ} (f : ℕ → ℝ) (hf : Monotone f) (a : ℝ) :
    a ≤ f (n/10) ↔ ∀ i : ℕ, n/10 ≤ i → a ≤ f i := by
  exact ⟨fun h _ hi => h.trans (hf hi), fun h => h _ le_rfl⟩

theorem solution_ties : (90:ℕ)*10 = 9*100 ∧ ¬ (9*100 < (90:ℕ)*10) ∧
    (1:ℝ)/2 ≤ 1/2 ∧ ¬ ((1:ℝ)/2 < 1/2) := by norm_num

end BioProblems.Proofs.InfantMaturation
