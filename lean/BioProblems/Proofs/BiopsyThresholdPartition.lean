import BioProblems.Statements.BiopsyThresholdPartition
open BioProblems.Statements.BiopsyThresholdPartition

namespace BioProblems.Proofs.BiopsyThresholdPartition

/- arXiv 2209.00105, Personalized Biopsy Schedules, Generation of Personalized Schedules, threshold objective and visit rule · https://arxiv.org/abs/2209.00105 -/
theorem solution_ceiling (S : Finset ℝ) (h1 : 1 ∈ S) (φ : ℝ) (h : φ≤1) :
    ∃ c ∈ S, φ≤c ∧ ∀ r ∈ S, (φ≤r ↔ c≤r) := by
  let U := S.filter (fun x => φ ≤ x)
  have hn : U.Nonempty := ⟨1,Finset.mem_filter.mpr ⟨h1,h⟩⟩
  have hx := Finset.mem_filter.mp (U.min'_mem hn)
  refine ⟨U.min' hn,hx.1,hx.2,?_⟩
  intro r hr
  exact ⟨fun he => Finset.min'_le U r (Finset.mem_filter.mpr ⟨hr,he⟩),fun he => hx.2.trans he⟩

theorem solution_schedule (risk : ℕ → ℕ → ℝ) (φ c : ℝ) (h : ∀ i j, (φ≤risk i j ↔ c≤risk i j))
    (i : ℕ) (visits : List ℕ) : visit risk φ i visits = visit risk c i visits := by
  induction visits generalizing i with
  | nil => rfl
  | cons j rest ih => simp only [visit,h i j,ih]

theorem solution_global_min (S : Finset ℝ) (h1 : 1 ∈ S)
    (hs : ∀ t ∈ S, t ∈ Set.Icc (0:ℝ) 1) (risk : ℕ → ℕ → ℝ)
    (hr : ∀ i j, risk i j ∈ S) (visits : List ℕ) (J : List ℕ → ℝ) :
    ∃ c ∈ Set.Icc (0:ℝ) 1, c ∈ S ∧
      ∀ φ ∈ Set.Icc (0:ℝ) 1, J (visit risk c 0 visits) ≤ J (visit risk φ 0 visits) := by
  obtain ⟨c,hc,hm⟩ := Finset.exists_min_image S (fun t => J (visit risk t 0 visits)) ⟨1,h1⟩
  refine ⟨c,hs c hc,hc,?_⟩
  intro φ hφ
  obtain ⟨r,hr',_,he⟩ := solution_ceiling S h1 φ hφ.2
  rw [solution_schedule risk φ r (fun i j => he _ (hr i j))]
  exact hm r hr'

theorem solution_condition (p q : ℝ) (h : p<1) :
    p+(1-p)*((q-p)/(1-p))=q := by
  rw [mul_div_cancel₀ _ (sub_pos.mpr h).ne']
  ring

theorem solution_decision (p q φ : ℝ) (h : p<1) :
    φ≤(q-p)/(1-p) ↔ φ*(1-p)≤q-p := le_div_iff₀ (sub_pos.mpr h)

theorem solution_dominance (a b n d r t : ℝ) (ha : 0≤a) (hb : 0≤b) (hn : 1≤n)
    (hd : 0≤d) (hnr : n≤r) (hdt : d≤t) : loss a b n d ≤ loss a b r t := by
  unfold loss
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hn)
    (by linarith) 2) ha)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hdt 2) hb)

theorem solution_bad_normalizer :
    ((1:ℝ)/4+1/4)/(3/4) ≠ 1 ∧ ((1:ℝ)/4+1/4)/(1/2)=1 := by norm_num

end BioProblems.Proofs.BiopsyThresholdPartition
