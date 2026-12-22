import BioProblems.Statements.DrugNetworkCycles

namespace BioProblems.Proofs.DrugNetworkCycles

/- PMC4049370 · Methods (1a)–(3), design detachment (4)–(5), Tables 4–6 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4049370/ -/
open BioProblems.Statements.DrugNetworkCycles

theorem solution_cycle (n : ℕ) (f : ℕ → ℝ) (p : ℕ → ℕ) :
    (∑ i ∈ Finset.range n, contrast f (p i) (p (i+1))) = f (p n)-f (p 0) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih]; unfold contrast; ring

theorem solution_design (y : ℕ → ℕ → ℝ) (f : ℕ → ℝ) (b : ℕ → ℕ) :
    (∀ h j, y h j-y h (b h)=contrast f (b h) j) ↔
    ∃ a : ℕ → ℝ, ∀ h j, y h j=a h+f j := by
  constructor
  · intro h
    refine ⟨fun i => y i (b i)-f (b i), fun i j => ?_⟩
    have e := h i j
    unfold contrast at e
    linarith
  · rintro ⟨a,ha⟩ i j
    rw [ha,ha]; unfold contrast; ring

theorem solution_projection (w y a v : ℕ → ℝ) (n : ℕ)
    (h : ∑ i ∈ Finset.range n, w i*(y i-a i)*v i=0) :
    loss w y (fun i => a i+v i) n = loss w y a n +
      ∑ i ∈ Finset.range n, w i*(v i)^2 := by
  unfold loss
  have iden : ∀ i, w i*(y i-(a i+v i))^2 =
      w i*(y i-a i)^2 + w i*(v i)^2 - 2*(w i*(y i-a i)*v i) := by intro i; ring
  simp_rw [iden]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,h]
  ring

theorem solution_bridge (x y z : ℝ) :
    ∃ a : ℝ, (y+a)-x=z := ⟨z+x-y,by ring⟩

theorem solution_replicate (p q u v x : ℝ) (h : 0 < p+q) :
    p*(u-x)^2+q*(v-x)^2=(p+q)*(x-(p*u+q*v)/(p+q))^2+p*q/(p+q)*(u-v)^2 := by
  field_simp
  ring

end BioProblems.Proofs.DrugNetworkCycles
