import BioProblems.Statements.WoundFibrin
open BioProblems.Statements.WoundFibrin

namespace BioProblems.Proofs.WoundFibrin

/- PMC13730640 · Equations 2.1–2.14, kinetic system, randomized sensitivity analysis and reduced model · https://pmc-oa-opendata.s3.amazonaws.com/PMC13730640.1/PMC13730640.1.xml -/
theorem solution_flows (u k v w r q : ℝ) :
    conserved (-u) (k-v-r) (-u+k-v+w) (u-k) (v-w-r+q) (r-q) (w+q) 0 0 0 := by
  unfold conserved
  constructor <;> ring

theorem solution_elimination (i a t o c d f I T F : ℝ) :
    conserved i a t o c d f I T F ↔
      c = -I+2*T-F+a+f-2*t+i-o ∧ d=I-T+F-a-f+t-i := by
  unfold conserved
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem solution_monomer (u a b t c d f : ℝ) (_hu : 0 ≤ u) (ha : 0 ≤ a) (_hb : 0 ≤ b)
    (_ht : 0 ≤ t) (hc : 0 ≤ c) (hd : 0 ≤ d) (hf : f = 0) :
    0 ≤ a*c-u*t*f-b*c*f+d := by
  rw [hf]
  nlinarith [mul_nonneg ha hc]

theorem solution_readout (t f u v : ℝ) (ht : 0 < t) (hf : 0 < f)
    (he : -u*t*f = -v*t*f) : u=v := by
  exact neg_injective (mul_right_cancel₀ ht.ne' (mul_right_cancel₀ hf.ne' he))

theorem solution_interior (I F i a o c d f t T : ℝ)
    (h : conserved i a t o c d f I T F)
    (hi : 0 ≤ i) (ha : 0 ≤ a) (ho : 0 ≤ o) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (_hf : 0 ≤ f) (ht : 0 ≤ t) : f ≤ I+F ∧ c+d ≤ T := by
  obtain ⟨h₁,h₂⟩ := h
  constructor <;> linarith

theorem solution_det :
    (-1993060802512867297384359627107381070251842245539828204909825084730726106005504 : ℝ) ≠ 0 := by
  norm_num

theorem solution_inverse {E F : Type*} (curve : E → F) (jet : F → Fin 11 → ℝ)
    (U : Set E) (h : Set.InjOn (jet ∘ curve) U) : Set.InjOn curve U := by
  intro a ha b hb e
  exact h ha hb (congrArg jet e)

theorem solution_local_recovery {Y : Type*}
    (curve : (Fin 11 → ℝ) → Y) (jet : Y → (Fin 11 → ℝ))
    (x : Fin 11 → ℝ) (A : (Fin 11 → ℝ) ≃L[ℝ] (Fin 11 → ℝ))
    (h : HasStrictFDerivAt (jet ∘ curve) (A : (Fin 11 → ℝ) →L[ℝ] (Fin 11 → ℝ)) x) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ Set.InjOn curve U := by
  let e := h.toOpenPartialHomeomorph (jet ∘ curve)
  refine ⟨e.source, e.open_source, h.mem_toOpenPartialHomeomorph_source, ?_⟩
  exact solution_inverse curve jet e.source e.injOn

end BioProblems.Proofs.WoundFibrin
