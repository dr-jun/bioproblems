import BioProblems.Statements.TreatmentTime
open BioProblems.Statements.TreatmentTime

/- p1–ini, cost:i, Uad:i, P1/P2, F1, U1/U2, C1–C3, longtime, thm:minimizer, difft, necess1.
   https://arxiv.org/src/1901.07500 -/
namespace BioProblems.Proofs.TreatmentTime
noncomputable section

theorem solution_open (T : ℝ) (ht : 0 < T) :
    (∃ t ∈ Set.Ioo 0 T, t < T) ∧
    (∀ t ∈ Set.Ioc 0 T, ∃ v ∈ Set.Ioo 0 T, v < t) ∧
    (∀ t ∈ Set.Icc 0 T, 0 ≤ t) := by
  refine ⟨⟨T/2,⟨by linarith,by linarith⟩,by linarith⟩,?_,fun _ h => h.1⟩
  rintro t ⟨h,k⟩
  exact ⟨t/2,⟨by linarith,by linarith⟩,by linarith⟩
theorem solution_corner (h : ℝ) (hp : 0 < h) :
    (kink (1+h)-kink 1)/h = 1 ∧ (kink (1-h)-kink 1)/(-h) = 0 := by
  unfold kink
  rw [show 1+h-1=h by ring,show 1-h-1= -h by ring,max_eq_right hp.le,
    max_eq_left (neg_nonpos.mpr hp.le)]
  simp [hp.ne']
theorem solution_terminal {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (T : ℝ) (ht : 0 ≤ T) (J : X × ℝ → ℝ)
    (hc : ContinuousOn J (Set.univ ×ˢ Set.Icc 0 T)) :
    ∃ v ∈ (Set.univ ×ˢ Set.Icc 0 T : Set (X × ℝ)),
      ∀ w ∈ (Set.univ ×ˢ Set.Icc 0 T : Set (X × ℝ)), J v ≤ J w := by
  exact (isCompact_univ.prod isCompact_Icc).exists_isMinOn
    (Set.univ_nonempty.prod ⟨0,le_rfl,ht⟩) hc
theorem solution_energy (A B P m s u : ℝ) :
    m*(-A+P*(s-m))+s*(-B-P*(s-m)+u) =
    -m*A-s*B-P*(s-m)^2+s*u := by ring

-- Any uniform estimate for the chemical potential up to t=0 would
-- force a bounded volume representation of the initial boundary flux.
theorem solution_boundary_layer (C : ℝ) :
    ∃ n : ℕ, C^2 / (4*(n:ℝ)+3) < 4 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (C^2)
  exact ⟨n,(div_lt_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩

theorem solution_trace_conflict (M : ℝ) 
    (b : ℕ → ℝ) (h : ∀ n : ℕ, (b n)^2 ≤ M^2 / (4*(n:ℝ)+3))
    (hflux : ∀ n : ℕ, b n = 2) : False := by
  obtain ⟨n,hn⟩ := solution_boundary_layer M
  have he := h n
  rw [hflux] at he
  linarith

end
end BioProblems.Proofs.TreatmentTime
