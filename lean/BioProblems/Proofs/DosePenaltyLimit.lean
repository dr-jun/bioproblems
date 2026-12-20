import BioProblems.Statements.DosePenaltyLimit
open BioProblems.Statements.DosePenaltyLimit

/- Eqs. (1)–(11) and Penalty methods, fixed finite coefficient versus limit.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC11579100.1/PMC11579100.1.xml -/
namespace BioProblems.Proofs.DosePenaltyLimit
noncomputable section

theorem solution_finite (r : ℝ) (hr : 0 < r) :
    ∃ x ∈ Set.Icc (0:ℝ) 1, 0 < x ∧
      ∀ y ∈ Set.Icc (0:ℝ) 1, y ≠ x → penal r x < penal r y := by
  by_cases h : r ≤ 3
  · refine ⟨1,⟨by norm_num,le_rfl⟩,by norm_num,?_⟩
    intro y hy ne
    have hy' := hy.2.lt_of_ne ne
    unfold penal
    nlinarith [mul_pos hr (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)),
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hy'.le)]
  · have h3 : 3/r ≤ 1 := (div_le_iff₀ hr).mpr (by linarith)
    refine ⟨3/r,⟨by positivity,h3⟩,by positivity,?_⟩
    intro y _ ne
    have he : r*(3/r)=3 := mul_div_cancel₀ _ hr.ne'
    unfold penal
    nlinarith [mul_pos hr (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)),
      congrArg (fun z : ℝ => z*(y-3/r)) he]
theorem solution_penalty_bound (J B m P r : ℝ) (hr : 0 < r) (hm : m ≤ J)
    (hp : 0 ≤ P) (h : J+r*P ≤ B) : J ≤ B ∧ P ≤ (B-m)/r := by
  exact ⟨by nlinarith, (le_div_iff₀ hr).mpr (by linarith)⟩
open Filter
theorem solution_cluster {X : Type} [TopologicalSpace X] (J P : X → ℝ)
    (hJ : Continuous J) (hP : Continuous P) (x : ℕ → X) (z : X)
    (hx : Tendsto x atTop (nhds z)) (hp : Tendsto (fun n => P (x n)) atTop (nhds 0))
    (h : ∀ n, ∀ y : X, P y = 0 → J (x n) ≤ J y) :
    P z = 0 ∧ ∀ y : X, P y = 0 → J z ≤ J y := by
  refine ⟨tendsto_nhds_unique ((hP.tendsto z).comp hx) hp,?_⟩
  intro y hy
  exact le_of_tendsto ((hJ.tendsto z).comp hx) (Eventually.of_forall (fun n => h n y hy))
theorem solution_monotone (a b f g p q : ℝ) (hab : a < b)
    (ha : f+a*p ≤ g+a*q) (hb : g+b*q ≤ f+b*p) : q ≤ p := by
  by_contra! h
  nlinarith [mul_pos (sub_pos.mpr hab) (sub_pos.mpr h)]

theorem solution_single_time :
    (∫ _ : ℝ in (1:ℝ)..1, (1:ℝ)) = 0 ∧ (max 0 (1:ℝ))^2 = 1 := by simp

theorem solution_nonunique :
    (∀ r : ℝ, 0 ≤ r → ∀ x ∈ Set.Icc (0:ℝ) 1,
      (0:ℝ) ≤ (x*(1-x))^2+r*(max 0 (x-1))^2) ∧
    (∀ r : ℝ, ((1:ℝ)*(1-1))^2+r*(max 0 (1-1))^2 = 0 ∧
      ((0:ℝ)*(1-0))^2+r*(max 0 (0-1))^2 = 0) := by
  constructor
  · intro r hr x _
    positivity
  · intro r
    norm_num

/-- Uniform exclusion of every closed set disjoint from the optimum set.
    X may be the dose box subtype. Taking K to be the complement of any
    open neighbourhood proves convergence to the entire argmin set. -/
theorem solution_exclusion {X : Type} [TopologicalSpace X] [CompactSpace X]
    (J P : X → ℝ) (hJ : Continuous J) (hP : Continuous P)
    (hn : ∀ x, 0 ≤ P x) (y : X) (hy : P y = 0)
    (K : Set X) (hc : IsClosed K)
    (hk : ∀ z ∈ K, P z = 0 → J y < J z) :
    ∃ R : ℝ, ∀ r : ℝ, R < r → ∀ x : X,
      (∀ z : X, J x + r * P x ≤ J z + r * P z) → x ∉ K := by
  have hcomp := hc.isCompact.inter_right (isClosed_le hJ (continuous_const (y := J y)))
  obtain ⟨m, _, hmin⟩ := isCompact_univ.exists_isMinOn
    (show (Set.univ : Set X).Nonempty from ⟨y, Set.mem_univ y⟩) hJ.continuousOn
  by_cases he : (K ∩ {x | J x ≤ J y}).Nonempty
  · obtain ⟨z, hz, hzmin⟩ := hcomp.exists_isMinOn he hP.continuousOn
    have hp : 0 < P z := (hn z).lt_of_ne (fun e => (hk z hz.1 e.symm).not_ge hz.2)
    refine ⟨(J y - J m)/P z, ?_⟩
    intro r hr x h hx
    have hm : J m ≤ J x := hmin (Set.mem_univ x)
    have hmy : J m ≤ J y := hmin (Set.mem_univ y)
    have hr0 : 0 < r := lt_of_le_of_lt (div_nonneg (sub_nonneg.mpr hmy) hp.le) hr
    have hb := h y
    rw [hy, mul_zero, add_zero] at hb
    have hl : J x ≤ J y := by linarith [mul_nonneg hr0.le (hn x)]
    have hs : P z ≤ P x := hzmin (show x ∈ K ∩ {u | J u ≤ J y} from ⟨hx,hl⟩)
    linarith [(div_lt_iff₀ hp).mp hr, mul_le_mul_of_nonneg_left hs hr0.le]
  · refine ⟨0, ?_⟩
    intro r hr x h hx
    have hb := h y
    rw [hy, mul_zero, add_zero] at hb
    have hl : J x ≤ J y := by linarith [mul_nonneg hr.le (hn x)]
    exact he ⟨x, hx, hl⟩
end
end BioProblems.Proofs.DosePenaltyLimit
