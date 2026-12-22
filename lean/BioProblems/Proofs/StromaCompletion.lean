import BioProblems.Statements.StromaCompletion

namespace BioProblems.Proofs.StromaCompletion
open BioProblems.Statements.StromaCompletion

open Filter
open scoped Topology

theorem solution_spectrum (u : ℝ) (hu : 1 < u) :
    held u*u+1=u*u ∧ held u-u=-(1/u) ∧ 1/u < u ∧
    updated u = u*(u*u)/(u^2+1) := by
  have hp : 0 < u := by linarith
  unfold held updated
  refine ⟨?_,?_,?_,?_⟩
  · field_simp
    ring
  · ring
  · rw [div_lt_iff₀ hp]
    nlinarith
  · field_simp

theorem solution_increment (u : ℝ) (hu : 0 < u) :
    updated u-held u=1/(u^2*(u+1/u)) := by
  unfold updated held
  field_simp
  ring

theorem solution_unbounded (x u : ℕ → ℝ) (hx : 0 ≤ x 0)
    (hu : ∀ n, 1 < u n) (he : ∀ n, x n=held (u n))
    (hs : ∀ n, x (n+1)=updated (u n)) (B : ℝ) : ∃ n, B < x n := by
  by_contra! hb
  have h0 := hx.trans (hb 0)
  let e := 1/((B+1)^2*(B+2))
  have ep : 0 < e := by unfold e;positivity
  have inc (n : ℕ) : e ≤ x (n+1)-x n := by
    have h := hu n
    have hp : 0 < u n := by linarith
    have hq : 1 / u n ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
    have hl := hb n
    rw [he n,held] at hl
    rw [hs n,he n,solution_increment _ hp]
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul (pow_le_pow_left₀ hp.le (show u n ≤ B+1 by linarith) 2)
      (by linarith) (by positivity) (by positivity)
  have lower (n : ℕ) : (n:ℝ)*e ≤ x n := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith [inc n]
  obtain ⟨n,hn⟩ := exists_nat_gt (B/e)
  exact (not_lt_of_ge ((lower n).trans (hb n))) ((div_lt_iff₀ ep).mp hn)

theorem solution_clipped (x u : ℕ → ℝ) (B : ℝ) (hx : x 0 ≤ B)
    (hu : ∀ n, 1 < u n) (he : ∀ n, x n=held (u n))
    (hs : ∀ n, x (n+1)=min B (updated (u n))) :
    ∃ l, Filter.Tendsto x Filter.atTop (𝓝 l) := by
  have hb (n : ℕ) : x n ≤ B := by
    cases n with
    | zero => exact hx
    | succ n => rw [hs];exact min_le_left _ _
  refine ⟨⨆ n, x n,tendsto_atTop_ciSup ?_ ?_⟩
  · apply monotone_nat_of_le_succ
    intro n
    rw [hs]
    refine le_min (hb n) ?_
    have hp : 0 < u n := by linarith [hu n]
    rw [he n,← sub_nonneg,solution_increment _ hp]
    positivity
  · exact ⟨B,by rintro _ ⟨n,rfl⟩;exact hb n⟩

theorem solution_two_signals (a b c d s : ℝ) : a*(c-s*d)+(b+s*a)*d=a*c+b*d := by ring

theorem solution_root (x : ℝ) (hx : 0 < x) :
    1 < topRoot x ∧ x=held (topRoot x) := by
  have h := Real.sq_sqrt (show 0 ≤ x^2+4 by positivity)
  have hn := Real.sqrt_nonneg (x^2+4)
  have hs : 2 ≤ Real.sqrt (x^2+4) := by nlinarith [sq_nonneg x]
  have ht : 1 < topRoot x := by unfold topRoot;linarith
  refine ⟨ht,?_⟩
  unfold held
  have q : (topRoot x-x)*topRoot x = 1 := by
    unfold topRoot
    linarith
  have y := (eq_div_iff (by linarith : topRoot x ≠ 0)).mpr q
  linarith

theorem solution_actual (x : ℝ) (hx : 0 < x) (B : ℝ) : ∃ n, B < iteration x n := by
  have pos (n : ℕ) : 0 < iteration x n := by
    induction n with
    | zero => exact hx
    | succ n ih =>
      have h := (solution_root _ ih).1
      have hp : 0 < topRoot (iteration x n) := by linarith
      rw [iteration,updated]
      positivity
  exact solution_unbounded (iteration x) (fun n => topRoot (iteration x n)) hx.le
    (fun n => (solution_root _ (pos n)).1) (fun n => (solution_root _ (pos n)).2)
    (fun n => by rw [iteration]) B

theorem solution_padded (B : ℝ) : ∃ n, B < iteration (2/431) n :=
  solution_actual _ (by norm_num) B

theorem solution_hits_cap (x u : ℕ → ℝ) (B : ℝ) (hx : 0 ≤ x 0) (h0 : x 0 ≤ B)
    (hu : ∀ n, 1 < u n) (he : ∀ n, x n=held (u n))
    (hs : ∀ n, x (n+1)=min B (updated (u n))) : ∃ n, x n=B := by
  by_contra! hn
  have h (n : ℕ) : x (n+1)=updated (u n) := by
    rcases le_total B (updated (u n)) with q|q
    · exact (hn (n+1) ((hs n).trans (min_eq_left q))).elim
    · exact (hs n).trans (min_eq_right q)
  obtain ⟨n,hh⟩ := solution_unbounded x u hx hu he h B
  cases n with
  | zero => exact (not_lt.mpr h0) hh
  | succ n =>
    rw [hs] at hh
    exact (not_lt.mpr (min_le_left _ _)) hh

end BioProblems.Proofs.StromaCompletion
