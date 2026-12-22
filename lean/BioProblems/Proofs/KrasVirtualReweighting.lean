import BioProblems.Statements.KrasVirtualReweighting

namespace BioProblems.Proofs.KrasVirtualReweighting

/- PMC8376128 · Methods, pharmacokinetics and RAS cycling, virtual population PW, Table 3 and Fig. 6 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8376128/ -/
open BioProblems.Statements.KrasVirtualReweighting

theorem solution_bin (a b : ℝ) (hb : 0 < b) : b*pw a b=a := by
  unfold pw
  field_simp

theorem solution_gap (a : ℝ) (ha : 0 < a) : ¬ ∃ w : ℝ, 0*w=a := by
  simp [ha.ne]

theorem solution_distribution (n : ℕ) (a b f : ℕ → ℝ)
    (hb : ∀ i ∈ Finset.range n, 0 < b i) :
    (∑ i ∈ Finset.range n, b i*pw (a i) (b i)*f i)=∑ i ∈ Finset.range n, a i*f i := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [solution_bin _ _ (hb i hi)]

theorem solution_binding (k x r v : ℝ) (hk : 0 < k) :
    hit k (x/k) r v = hit 1 x r v := by
  unfold hit
  rw [mul_div_cancel₀ _ hk.ne',one_mul]

theorem solution_pool (s d x y z f r h : ℝ) :
    (s+(-d-f-h)*x+r*y)+((-d-r)*y+f*x)+(-d*z+h*x)=s-d*(x+y+z) := by ring

theorem solution_transport (a fa m e j u v bind : ℝ) :
    (-a)+(a*fa-m-e+j-u+v)+(e-j-bind)+(u-v) = -a*(1-fa)-m-bind := by ring

theorem solution_support_counter :
    (3:ℝ)/10-0 ≠ 1/5 ∧ (7:ℝ)/10-1/2=1/5 ∧ (228+272+256+160+84:ℕ)=1000 := by
  norm_num

end BioProblems.Proofs.KrasVirtualReweighting
