import BioProblems.Statements.MSCEChainIdentification

/- 10.1111/risa.12684 • §§2.1–2.2 Eq (6), Definition 1, §3.3 Conjecture 1 and §3.1 (11)–(12)
   All fixed n≥3. Exact survival, all-ones initial condition, constant rates, generic structural identifiability against all admissible alternatives. Exact list of 3n−3 and completeness. Audit the two-stage displays separately. See the accompanying proof for the analytical steps. -/
namespace BioProblems.Proofs.MSCEChainIdentification
open BioProblems.Statements.MSCEChainIdentification
noncomputable section

theorem solution_top_slope {a v A V S : ℝ} (hs : S ≠ 0) (hp : 0 < A+V)
    (h : S*a + S*(v-V*S) = A*S^2) : S = (a+v)/(A+V) := by
  apply (eq_div_iff hp.ne').2
  apply mul_left_cancel₀ hs
  linarith

theorem solution_zero_offset {v V S L x b : ℝ} (hV : V ≠ 0) (hs : S ≠ 0)
    (h : v*L*x = V*S*(L*x+b)) (he : v = V*S) : b = 0 := by
  apply (mul_eq_zero.mp (show V*S*b = 0 by rw [he] at h; linarith)).resolve_left
  exact mul_ne_zero hV hs

theorem solution_terminal {a b u v c d A B U V C D S P R L : ℝ}
    (h : Rows a b u v c d A B U V C D S P R L)
    (ha : 0 < a) (hv : 0 < v) (hd0 : 0 < d) (hc : 0 < c) (hC : 0 ≤ C) :
    P = 0 ∧ R = 0 ∧ L = 1 ∧ c = C ∧ d = D ∧ fibre a b u v = fibre A B U V := by
  have hp : P = 0 := by
    apply (mul_eq_zero.mp (show (v+2*a)*P = 0 by rw [h.square]; linarith [h.pole])).resolve_left
    positivity
  have hl : L = 1 := by
    have hres := h.residue
    rw [hp] at hres
    apply mul_right_cancel₀ hd0.ne'
    linarith [h.atInitial hp]
  have hr : R = 0 := by
    by_contra hn
    have he : v = 2*A*S := mul_right_cancel₀ hn (by linarith [h.linear])
    have hq : c = A*R := mul_left_cancel₀ hn (by linarith [h.quadratic])
    have hs : S ≠ 0 := right_ne_zero_of_mul (h.slope ▸ hv.ne' : V*S ≠ 0)
    have hh : V = 2*A := mul_right_cancel₀ hs (by rw [← h.slope, he])
    have hw := h.response
    rw [hl, hh] at hw
    nlinarith
  have hd := h.residue
  have hw := h.response
  rw [hl, hp] at hd
  rw [hl, hr] at hw
  have h0 := h.terminal hr hp 0
  have h1 := h.terminal hr hp 1
  norm_num [last] at h0 h1
  have hs : S ≠ 0 := right_ne_zero_of_mul (h.slope ▸ hv.ne' : V*S ≠ 0)
  have hU : U = S*u := by linarith
  refine ⟨hp, hr, hl, by linarith, by linarith, ?_⟩
  unfold fibre
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change u*v = U*V
    rw [hU, h.slope]
    ring
  · change a*u = A*U
    rw [hU, h.square]
    ring
  · change a-b-u = A-B-U
    apply mul_left_cancel₀ hs
    rw [h.square]
    linarith

theorem solution_backward_step {a b u A B U s : ℝ}
    (h : ∀ x y : ℝ, s * stage a b u x y = stage A B U (s*x) y)
    (hi : s*1 = 1) : s = 1 ∧ a = A ∧ b = B ∧ u = U := by
  have hs : s = 1 := by simpa using hi
  subst s
  have h0 := h 0 0
  have h1 := h 1 0
  have h2 := h 2 0
  norm_num [stage] at h0 h1 h2
  exact ⟨rfl, by linarith, by linarith, by linarith⟩

theorem solution_all_stages (m : ℕ) (fixed : ℕ → Prop) (ht : fixed m)
    (back : ∀ i, i < m → fixed (i+1) → fixed i) :
    ∀ i, i ≤ m → fixed i := by
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self => exact ht
  | of_succ i hi ih => exact back i hi ih

theorem solution_reduced_last (a b u v z : ℝ) (hv : v ≠ 0) :
    v * last a b u (z/v) = u*v + (a-b-u)*z - (a*u)/(u*v)*z^2 ∨ u = 0 := by
  by_cases hu : u = 0
  · exact Or.inr hu
  left
  unfold last
  field_simp

theorem solution_eq11 (m u a b x dx ddx : ℝ) (hm : m ≠ 0) (hx : x ≠ 0)
    (h : (ddx*x-dx^2)/(m*x^2) = -last a b u (-dx/(m*x))) :
    ddx*x + m*u*x^2 - (a-b-u)*dx*x - (a/m+1)*dx^2 = 0 := by
  unfold last at h
  field_simp at h ⊢
  linarith

theorem solution_printed11 :
    ∃ m u a b x dx ddx : ℝ, 0 < m ∧ 0 < u ∧ 0 < a ∧ 0 < b ∧ x = 1 ∧ dx = 0 ∧
    (ddx*x-dx^2)/(m*x^2) = -last a b u (-dx/(m*x)) ∧
    ddx*x + m*u*x^2 - (a-b-u)*ddx*x - (a/m+1)*dx^2 ≠ 0 := by
  exact ⟨1,1,1,1,1,0,-1,by norm_num [last]⟩

theorem solution_distinct_roots (d a u : ℝ) (ha : 0 < a) (hu : 0 < u) :
    let s := Real.sqrt (d^2 + 4*a*u)
    (-d-s)/2 < (-d+s)/2 ∧ ((-d-s)/2)*((-d+s)/2) = -a*u ∧
      ((-d-s)/2)^2+d*((-d-s)/2)-a*u = 0 ∧ ((-d+s)/2)^2+d*((-d+s)/2)-a*u = 0 := by
  have h : 0 < d^2+4*a*u := by positivity
  dsimp
  refine ⟨by linarith [Real.sqrt_pos.2 h], ?_, ?_, ?_⟩ <;>
    nlinarith [Real.sq_sqrt h.le]

theorem solution_repeated_root_counter :
    let p : ℝ := (-1-Real.sqrt (1^2+4*2*1))/2
    p*p ≠ -2*1 ∧ p+p ≠ -1 := by
  have hs : Real.sqrt ((1:ℝ)^2+4*2*1) = 3 := by norm_num
  dsimp
  rw [hs]
  norm_num


theorem solution_list_lengths (n : ℕ) (h : 3 ≤ n) :
    (n-2)+3 = n+1 ∧ (n-2)+3 ≠ n ∧ 3*(n-2)+3 = 3*n-3 := by omega

theorem solution_fibre_chart {p q d u : ℝ} (hu : 0 < u) :
    fibre (q/u) (q/u-u-d) u (p/u) = (p,q,d) := by
  simp only [fibre,Prod.mk.injEq]
  exact ⟨mul_div_cancel₀ _ hu.ne',div_mul_cancel₀ _ hu.ne',by ring⟩

end
end BioProblems.Proofs.MSCEChainIdentification
