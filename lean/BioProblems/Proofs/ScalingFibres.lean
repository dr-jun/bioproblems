import BioProblems.Statements.ScalingFibres

namespace BioProblems.Proofs.ScalingFibres
open BioProblems.Statements.ScalingFibres

theorem solution_dynamics (a b c u₀ t v : ℝ) (U : ℝ → ℝ) (h : HasDerivAt U v t) :
    HasDerivAt (response a b c u₀ U) (-a*b*v * response a b c u₀ U t) t := by
  unfold response
  convert ((h.const_mul (-(a*b))).exp.const_mul (c+b*u₀)) using 1 <;> first | rfl | ring

theorem solution_primitive (t : ℝ) : HasDerivAt primitive (input t) t := by
  unfold input primitive
  convert ((hasDerivAt_id' t).sub_const 1).add (hasDerivAt_id' t).neg.exp using 1 <;> first | rfl | (simp [Pi.neg_apply]; ring)

theorem solution_bounded (t : ℝ) (ht : 0 ≤ t) : 0 ≤ input t ∧ input t < 1 := by
  have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  unfold input
  constructor <;> linarith [Real.exp_pos (-t)]

theorem solution_original (a b v w c : ℝ) (hb : 0 < b) (hc : 0 < c)
    (h : response a b c 1 id = response v w c 1 id) : a = v ∧ b = w := by
  have e : b = w := by simpa [response] using congrFun h 0
  subst w
  refine ⟨?_,rfl⟩
  have h1 := congrFun h 1
  simp only [response,id_eq,mul_one] at h1
  have h2 := Real.exp_injective (mul_left_cancel₀ (show c+b ≠ 0 by positivity) h1)
  exact mul_right_cancel₀ hb.ne' (neg_injective h2)

theorem solution_local_loss (a b c ε : ℝ) (ha : 0 < a) (hb : 0 < b) (he : 0 < ε) :
    ∃ v w : ℝ, a < v ∧ v < a+ε ∧ 0 < w ∧ b-ε < w ∧ w < b ∧
      response v w c 0 primitive = response a b c 0 primitive := by
  let h := min (ε/2) (ε*a/(2*b))
  have h0 : 0 < h := lt_min (by positivity) (by positivity)
  have h1 : h ≤ ε/2 := min_le_left _ _
  have h2 : h*(2*b) ≤ ε*a := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have h3 : 0 < a+h := by positivity
  refine ⟨a+h,a*b/(a+h),by linarith, by linarith,by positivity,?_,?_,?_⟩
  · rw [lt_div_iff₀ h3]
    nlinarith [mul_pos he h0]
  · rw [div_lt_iff₀ h3]; nlinarith
  · funext t
    simp [response, mul_div_cancel₀ _ h3.ne']

theorem solution_repair (a b v w d c : ℝ) (hb : b ≠ 0) (hd : d ≠ 0)
    (h0 : c+b*d = c+w*d) (h1 : a*b = v*w) : a = v ∧ b = w := by
  have e := mul_right_cancel₀ hd (add_left_cancel h0)
  subst w
  exact ⟨mul_right_cancel₀ hb h1,rfl⟩

theorem solution_fibre_transfer {Θ X Y Z : Type*} (old : Θ → X) (new : Θ → Y)
    (param : Θ → Z) (reg : Set Θ) (r : Y → X)
    (hr : ∀ x ∈ reg, r (new x) = old x)
    (h : ∀ a ∈ reg, ∀ b ∈ reg, old a = old b → param a = param b) :
    ∀ a ∈ reg, ∀ b ∈ reg, new a = new b → param a = param b := by
  intro a ha b hb he
  exact h a ha b hb ((hr a ha).symm.trans ((congrArg r he).trans (hr b hb)))

theorem solution_pool_family (A B P x : ℝ) (ha : 0 < A) (hp : 0 < P)
    (hx : P/A < x) (hu : x < B) :
    0 < A-P/x ∧ 0 < B-x ∧ 0 < x ∧ 0 < P/x ∧
    (A-P/x)+P/x = A ∧ (B-x)+x = B ∧ x*(P/x) = P := by
  have hx0 := lt_trans (div_pos hp ha) hx
  refine ⟨sub_pos.mpr ((div_lt_iff₀ hx0).mpr ?_),by linarith,hx0,by positivity,
    by ring,by ring,mul_div_cancel₀ _ hx0.ne'⟩
  rw [mul_comm]; exact (div_lt_iff₀ ha).mp hx

theorem solution_pool_split (m n k l a b c d : ℝ) (hk : 0 < k)
    (hA : m+l=a+d) (hB : n+k=b+c) (hP : k*l=c*d) (h : n=b) :
    m=a ∧ n=b ∧ k=c ∧ l=d := by
  have e : k=c := by linarith
  subst c
  have f := mul_left_cancel₀ hk.ne' hP
  exact ⟨by linarith,h,rfl,f⟩

end BioProblems.Proofs.ScalingFibres
