import BioProblems.Statements.AmyloidFibrilNetworkHamiltonian
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Formal Proofs for Network Hamiltonian Models of Amyloid Fibril Formation

Complete machine-verified Lean 4.33.1 + Mathlib proofs for
Yue Yu, Gianmarc Grazioli, Megha H. Unhelkar, Rachel W. Martin, and Carter T. Butts (2020),
*Network Hamiltonian models reveal pathways to amyloid fibril formation*,
Scientific Reports 10:15668 (DOI: 10.1038/s41598-020-72260-8, PMC7515878, PMID: 32973286).
-/

namespace BioProblems.AmyloidFibrilNetworkHamiltonian

noncomputable section

open Finset Filter Topology

/-! ### Private helper lemmas -/

private lemma networkHamiltonian_eq_motifDot_add (φ : Fin 9 → ℝ) (kBT : ℝ) (t : Fin 9 → ℝ) :
    networkHamiltonian φ kBT t = motifDot φ t + kBT * t idxEdge := by
  have hL : networkHamiltonian φ kBT t =
      (φ 0 + kBT) * t 0 + φ 1 * t 1 + φ 2 * t 2 + φ 3 * t 3 +
      φ 4 * t 4 + φ 5 * t 5 + φ 6 * t 6 + φ 7 * t 7 + φ 8 * t 8 := rfl
  have hR : motifDot φ t =
      φ 0 * t 0 + φ 1 * t 1 + φ 2 * t 2 + φ 3 * t 3 +
      φ 4 * t 4 + φ 5 * t 5 + φ 6 * t 6 + φ 7 * t 7 + φ 8 * t 8 := by
    unfold motifDot
    simp [Fin.sum_univ_succ]
    ring
  change networkHamiltonian φ kBT t = motifDot φ t + kBT * t 0
  rw [hL, hR]
  ring

private lemma motifDot_add_smul (θ v t : Fin 9 → ℝ) (α : ℝ) :
    motifDot (fun k => θ k + α * v k) t = motifDot θ t + α * motifDot v t := by
  unfold motifDot
  simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma hasDerivAt_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (f' : ι → ℝ) (x : ℝ)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun y => ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) x := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const x (0 : ℝ)
  | insert a s ha ih =>
    have hfa : HasDerivAt (f a) (f' a) x := hf a (Finset.mem_insert_self a s)
    have hfs : HasDerivAt (fun y => ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) x :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hadd : HasDerivAt (fun y => f a y + ∑ i ∈ s, f i y) (f' a + ∑ i ∈ s, f' i) x :=
      hfa.fun_add hfs
    simpa only [Finset.sum_insert ha] using hadd

private lemma partitionFunction_pos {G : Type*} [Fintype G] [Nonempty G]
    (t : G → Fin 9 → ℝ) (h : G → ℝ) (hh : ∀ g, 0 < h g) (θ : Fin 9 → ℝ) :
    0 < partitionFunction t h θ := by
  unfold partitionFunction ergmWeight
  exact Finset.sum_pos (fun g _ => mul_pos (hh g) (Real.exp_pos _)) Finset.univ_nonempty

private lemma ergmProb_pos {G : Type*} [Fintype G] [Nonempty G]
    (t : G → Fin 9 → ℝ) (h : G → ℝ) (hh : ∀ g, 0 < h g) (θ : Fin 9 → ℝ) (g : G) :
    0 < ergmProb t h θ g := by
  unfold ergmProb ergmWeight
  exact div_pos (mul_pos (hh g) (Real.exp_pos _)) (partitionFunction_pos t h hh θ)

private lemma ergmProb_sum_one {G : Type*} [Fintype G] [Nonempty G]
    (t : G → Fin 9 → ℝ) (h : G → ℝ) (hh : ∀ g, 0 < h g) (θ : Fin 9 → ℝ) :
    ∑ g : G, ergmProb t h θ g = 1 := by
  unfold ergmProb
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (partitionFunction_pos t h hh θ))

private lemma ergmVar_eq_second_moment_sub_sq {G : Type*} [Fintype G] [Nonempty G]
    (t : G → Fin 9 → ℝ) (h : G → ℝ) (hh : ∀ g, 0 < h g) (θ : Fin 9 → ℝ) (f : G → ℝ) :
    ergmVar t h θ f =
      ergmExpect t h θ (fun g => (f g) ^ 2) - (ergmExpect t h θ f) ^ 2 := by
  set μ := ergmExpect t h θ f
  change ∑ g : G, ergmProb t h θ g * (f g - μ) ^ 2 =
    (∑ g : G, ergmProb t h θ g * (f g) ^ 2) - μ ^ 2
  have hterm : ∀ g : G,
      ergmProb t h θ g * (f g - μ) ^ 2 =
      ergmProb t h θ g * (f g) ^ 2 - (2 * μ) * (ergmProb t h θ g * f g) +
        μ ^ 2 * ergmProb t h θ g := fun g => by ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 : ∑ g : G, ergmProb t h θ g = 1 := ergmProb_sum_one t h hh θ
  have h2 : ∑ g : G, ergmProb t h θ g * f g = μ := rfl
  rw [h1, h2]
  ring

private lemma ergmVar_nonneg {G : Type*} [Fintype G] [Nonempty G]
    (t : G → Fin 9 → ℝ) (h : G → ℝ) (hh : ∀ g, 0 < h g) (θ : Fin 9 → ℝ) (f : G → ℝ) :
    0 ≤ ergmVar t h θ f := by
  unfold ergmVar ergmExpect
  exact Finset.sum_nonneg (fun g _ => mul_nonneg (le_of_lt (ergmProb_pos t h hh θ g)) (sq_nonneg _))

private lemma ergmVar_pos_of_nonconst {G : Type*} [Fintype G] [Nonempty G]
    (t : G → Fin 9 → ℝ) (h : G → ℝ) (hh : ∀ g, 0 < h g) (θ : Fin 9 → ℝ) (f : G → ℝ)
    (hnc : ∃ g₁ g₂ : G, f g₁ ≠ f g₂) :
    0 < ergmVar t h θ f := by
  rcases hnc with ⟨g₁, g₂, hne⟩
  set μ := ergmExpect t h θ f
  have hne_mu : f g₁ ≠ μ ∨ f g₂ ≠ μ := by
    by_contra hc
    push Not at hc
    exact hne (hc.1.trans hc.2.symm)
  have hpos_of : ∀ g : G, f g ≠ μ → 0 < ergmVar t h θ f := fun g hgm => by
    change 0 < ∑ x : G, ergmProb t h θ x * (f x - μ) ^ 2
    have hnonneg : ∀ x ∈ (Finset.univ : Finset G),
        0 ≤ ergmProb t h θ x * (f x - μ) ^ 2 := fun x _ =>
      mul_nonneg (le_of_lt (ergmProb_pos t h hh θ x)) (sq_nonneg _)
    have hgt : 0 < ergmProb t h θ g * (f g - μ) ^ 2 :=
      mul_pos (ergmProb_pos t h hh θ g) (sq_pos_of_ne_zero (sub_ne_zero.mpr hgm))
    have hle := Finset.single_le_sum hnonneg (Finset.mem_univ g)
    exact lt_of_lt_of_le hgt hle
  rcases hne_mu with h1 | h2
  · exact hpos_of g₁ h1
  · exact hpos_of g₂ h2

private lemma hasDerivAt_ergmWeight_line {G : Type*}
    (t : G → Fin 9 → ℝ) (h : G → ℝ) (θ v : Fin 9 → ℝ) (g : G) (α : ℝ) :
    HasDerivAt (fun a => ergmWeight t h (fun k => θ k + a * v k) g)
      (ergmWeight t h (fun k => θ k + α * v k) g * motifDot v (t g)) α := by
  have heq : (fun a => ergmWeight t h (fun k => θ k + a * v k) g) =
      fun a => h g * Real.exp (motifDot θ (t g) + a * motifDot v (t g)) := by
    ext a
    unfold ergmWeight
    rw [motifDot_add_smul]
  rw [heq]
  have hlin : HasDerivAt (fun a => motifDot θ (t g) + a * motifDot v (t g))
      (motifDot v (t g)) α := by
    have h1 := (hasDerivAt_const α (motifDot θ (t g))).add
      ((hasDerivAt_id' α).mul_const (motifDot v (t g)))
    exact h1.congr_deriv (by ring)
  have hexp := (Real.hasDerivAt_exp _).comp α hlin
  have hmul := hexp.const_mul (h g)
  refine hmul.congr_deriv ?_
  unfold ergmWeight
  rw [motifDot_add_smul]
  ring

private lemma hasDerivAt_logPartition_line {G : Type*} [Fintype G] [Nonempty G]
    (t : G → Fin 9 → ℝ) (h : G → ℝ) (hh : ∀ g, 0 < h g) (θ v : Fin 9 → ℝ) (α : ℝ) :
    HasDerivAt (fun a => logPartition t h (fun k => θ k + a * v k))
      (ergmExpect t h (fun k => θ k + α * v k) (fun g => motifDot v (t g))) α := by
  classical
  have hZ : HasDerivAt (fun a => partitionFunction t h (fun k => θ k + a * v k))
      (∑ g : G, ergmWeight t h (fun k => θ k + α * v k) g * motifDot v (t g)) α := by
    unfold partitionFunction
    exact hasDerivAt_finset_sum Finset.univ
      (fun g a => ergmWeight t h (fun k => θ k + a * v k) g)
      (fun g => ergmWeight t h (fun k => θ k + α * v k) g * motifDot v (t g))
      α (fun g _ => hasDerivAt_ergmWeight_line t h θ v g α)
  have hZpos : partitionFunction t h (fun k => θ k + α * v k) ≠ 0 :=
    ne_of_gt (partitionFunction_pos t h hh _)
  have hlog := hZ.log hZpos
  refine hlog.congr_deriv ?_
  unfold ergmExpect ergmProb
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  ring

private lemma hasDerivAt_ergmExpect_line {G : Type*} [Fintype G] [Nonempty G]
    (t : G → Fin 9 → ℝ) (h : G → ℝ) (hh : ∀ g, 0 < h g) (θ v : Fin 9 → ℝ) (α : ℝ) :
    HasDerivAt
      (fun a => ergmExpect t h (fun k => θ k + a * v k) (fun g => motifDot v (t g)))
      (ergmVar t h (fun k => θ k + α * v k) (fun g => motifDot v (t g))) α := by
  classical
  set f : G → ℝ := fun g => motifDot v (t g)
  set θa : Fin 9 → ℝ := fun k => θ k + α * v k
  have heq : (fun a => ergmExpect t h (fun k => θ k + a * v k) f) =
      fun a => (∑ g : G, ergmWeight t h (fun k => θ k + a * v k) g * f g) /
        partitionFunction t h (fun k => θ k + a * v k) := by
    ext a
    unfold ergmExpect ergmProb
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun g _ => ?_)
    ring
  rw [heq]
  have hN : HasDerivAt
      (fun a => ∑ g : G, ergmWeight t h (fun k => θ k + a * v k) g * f g)
      (∑ g : G, ergmWeight t h θa g * (f g) ^ 2) α := by
    refine hasDerivAt_finset_sum Finset.univ
      (fun g a => ergmWeight t h (fun k => θ k + a * v k) g * f g)
      (fun g => ergmWeight t h θa g * (f g) ^ 2) α (fun g _ => ?_)
    have hw := (hasDerivAt_ergmWeight_line t h θ v g α).mul_const (f g)
    exact hw.congr_deriv (by ring)
  have hZ : HasDerivAt (fun a => partitionFunction t h (fun k => θ k + a * v k))
      (∑ g : G, ergmWeight t h θa g * f g) α := by
    unfold partitionFunction
    exact hasDerivAt_finset_sum Finset.univ
      (fun g a => ergmWeight t h (fun k => θ k + a * v k) g)
      (fun g => ergmWeight t h θa g * f g) α
      (fun g _ => hasDerivAt_ergmWeight_line t h θ v g α)
  have hZpos : partitionFunction t h θa ≠ 0 := ne_of_gt (partitionFunction_pos t h hh θa)
  have hdiv := hN.div hZ hZpos
  refine hdiv.congr_deriv ?_
  rw [ergmVar_eq_second_moment_sub_sq t h hh θa f]
  unfold ergmExpect ergmProb
  have hS1 : (∑ g : G, ergmWeight t h θa g / partitionFunction t h θa * (f g) ^ 2) =
      (∑ g : G, ergmWeight t h θa g * (f g) ^ 2) / partitionFunction t h θa := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun g _ => by ring)
  have hS2 : (∑ g : G, ergmWeight t h θa g / partitionFunction t h θa * f g) =
      (∑ g : G, ergmWeight t h θa g * f g) / partitionFunction t h θa := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun g _ => by ring)
  rw [hS1, hS2]
  dsimp only [θa] at hZpos ⊢
  field_simp [hZpos]

private lemma boltzmannSum_pos {G : Type*} [Fintype G] [Nonempty G]
    (β : ℝ) (H s : G → ℝ) :
    0 < ∑ g' : G, boltzmannWeight β H s g' := by
  unfold boltzmannWeight
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

private lemma boltzmannProb_pos {G : Type*} [Fintype G] [Nonempty G]
    (β : ℝ) (H s : G → ℝ) (g : G) :
    0 < boltzmannProb β H s g := by
  unfold boltzmannProb boltzmannWeight
  exact div_pos (Real.exp_pos _) (boltzmannSum_pos β H s)

private lemma boltzmannProb_sum_one {G : Type*} [Fintype G] [Nonempty G]
    (β : ℝ) (H s : G → ℝ) :
    ∑ g : G, boltzmannProb β H s g = 1 := by
  unfold boltzmannProb
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (boltzmannSum_pos β H s))

private lemma glauberLogistic_pos {A : ℝ} (hA : 0 < A) (x : ℝ) :
    0 < glauberLogistic A x := by
  unfold glauberLogistic
  exact div_pos hA (by linarith [Real.exp_pos x])

private lemma glauberLogistic_lt {A : ℝ} (hA : 0 < A) (x : ℝ) :
    glauberLogistic A x < A := by
  unfold glauberLogistic
  have hden : 1 < 1 + Real.exp x := by linarith [Real.exp_pos x]
  rw [div_lt_iff₀ (by linarith : 0 < 1 + Real.exp x)]
  nlinarith

private lemma glauberLogistic_add_neg (A x : ℝ) :
    glauberLogistic A x + glauberLogistic A (-x) = A := by
  unfold glauberLogistic
  have h1 : (1 : ℝ) + Real.exp x ≠ 0 := by linarith [Real.exp_pos x]
  have h2 : (1 : ℝ) + Real.exp (-x) ≠ 0 := by linarith [Real.exp_pos (-x)]
  have hexp : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
  have hpos : Real.exp x ≠ 0 := ne_of_gt (Real.exp_pos x)
  rw [hexp]
  field_simp [h1, hpos]
  ring

private lemma glauberRate_eq_boltzmann_ratio {G : Type*} [Fintype G] [Nonempty G]
    (A β : ℝ) (H s : G → ℝ) (i j : G) :
    glauberRate A β H s i j =
      A * (boltzmannProb β H s j / (boltzmannProb β H s i + boltzmannProb β H s j)) := by
  unfold glauberRate glauberLogistic freeEnergyDiff deltaH deltaS boltzmannProb boltzmannWeight
  set Z : ℝ := ∑ g' : G, Real.exp (-β * H g' + s g')
  have hZpos : 0 < Z := by
    exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hZne : Z ≠ 0 := ne_of_gt hZpos
  set wi := Real.exp (-β * H i + s i)
  set wj := Real.exp (-β * H j + s j)
  have hwi : 0 < wi := Real.exp_pos _
  have hwj : 0 < wj := Real.exp_pos _
  have hratio : Real.exp (β * (H j - H i) - (s j - s i)) = wi / wj := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [hratio]
  have hwjne : wj ≠ 0 := ne_of_gt hwj
  have hsum : wi + wj ≠ 0 := by linarith
  field_simp [hZne, hwjne, hsum]
  ring

private lemma card_symm_offDiag_eq_two_mul {n : ℕ}
    (S : Finset (Fin n × Fin n))
    (hnoDiag : ∀ p ∈ S, p.1 ≠ p.2)
    (hsymm : ∀ p ∈ S, Prod.swap p ∈ S) :
    S.card = 2 * (S.filter (fun p => p.1 < p.2)).card := by
  set Slt := S.filter (fun p => p.1 < p.2)
  set Sgt := S.filter (fun p => p.2 < p.1)
  have hdisj : Disjoint Slt Sgt := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Slt, Sgt, Finset.mem_filter] at hp1 hp2
    exact lt_asymm hp1.2 hp2.2
  have hunion : Slt ∪ Sgt = S := by
    ext p
    simp only [Slt, Sgt, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      rcases lt_or_gt_of_ne (hnoDiag p hp) with hlt | hgt
      · exact Or.inl ⟨hp, hlt⟩
      · exact Or.inr ⟨hp, hgt⟩
  have hswap_card : Sgt.card = Slt.card := by
    refine Finset.card_bij (fun p _ => Prod.swap p) ?_ ?_ ?_
    · intro p hp
      simp only [Slt, Sgt, Finset.mem_filter] at hp ⊢
      exact ⟨hsymm p hp.1, hp.2⟩
    · intro p₁ _ p₂ _ h
      exact Prod.swap_injective h
    · intro p hp
      refine ⟨Prod.swap p, ?_, Prod.swap_swap p⟩
      simp only [Slt, Sgt, Finset.mem_filter] at hp ⊢
      exact ⟨hsymm p hp.1, hp.2⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj, hswap_card, two_mul]

private lemma handshaking_eq {n : ℕ} (g : AggregationGraph n) :
    ∑ u : Fin n, degree g u = 2 * edgeCount g := by
  set Edir : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p : Fin n × Fin n => g.adj p.1 p.2 = true)
  have hsum : ∑ u : Fin n, degree g u = Edir.card := by
    unfold degree
    simp_rw [Finset.card_filter]
    have hprod : (∑ p : Fin n × Fin n, if g.adj p.1 p.2 = true then 1 else 0) =
        ∑ u : Fin n, ∑ v : Fin n, if g.adj u v = true then 1 else 0 :=
      Fintype.sum_prod_type (fun p : Fin n × Fin n => if g.adj p.1 p.2 = true then 1 else 0)
    rw [← hprod]
    exact (Finset.card_filter (fun p : Fin n × Fin n => g.adj p.1 p.2 = true) Finset.univ).symm
  have hnoDiag : ∀ p ∈ Edir, p.1 ≠ p.2 := by
    intro p hp hEq
    simp only [Edir, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [hEq, g.loopless] at hp
    exact Bool.false_ne_true hp
  have hsymm : ∀ p ∈ Edir, Prod.swap p ∈ Edir := by
    intro p hp
    simp only [Edir, Finset.mem_filter, Finset.mem_univ, true_and, Prod.swap] at hp ⊢
    rw [g.symm]
    exact hp
  have hlt : Edir.filter (fun p => p.1 < p.2) =
      (orderedPairs n).filter (fun p => g.adj p.1 p.2 = true) := by
    ext p
    simp [Edir, orderedPairs, and_comm]
  rw [hsum, card_symm_offDiag_eq_two_mul Edir hnoDiag hsymm, hlt]
  rfl

private lemma even_mul_pred (d : ℕ) : Even (d * (d - 1)) := by
  rcases Nat.even_or_odd d with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨k * (d - 1), ?_⟩
    rw [hk]
    ring
  · refine ⟨d * k, ?_⟩
    have hpred : d - 1 = 2 * k := by omega
    rw [hpred]
    ring

private lemma two_mul_choose2 (d : ℕ) : 2 * (d * (d - 1) / 2) = d * (d - 1) := by
  have hev := even_mul_pred d
  rcases hev with ⟨m, hm⟩
  omega

private lemma twoStarCount_eq_sum_commonNeighbors {n : ℕ} (g : AggregationGraph n) :
    twoStarCount g = ∑ p ∈ orderedPairs n, commonNeighbors g p.1 p.2 := by
  suffices h2 : 2 * twoStarCount g = 2 * ∑ p ∈ orderedPairs n, commonNeighbors g p.1 p.2 by
    omega
  have hLHS : 2 * twoStarCount g = ∑ w : Fin n, degree g w * (degree g w - 1) := by
    unfold twoStarCount
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun w _ => two_mul_choose2 (degree g w))
  have hswap :
      ∑ p ∈ orderedPairs n, commonNeighbors g p.1 p.2 =
      ∑ w : Fin n,
        ((orderedPairs n).filter (fun p => g.adj p.1 w = true ∧ g.adj p.2 w = true)).card := by
    unfold commonNeighbors
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hLHS, hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  set Nw : Finset (Fin n) := Finset.univ.filter (fun u : Fin n => g.adj w u = true)
  have hcard : Nw.card = degree g w := rfl
  have hnoDiag : ∀ p ∈ Nw.offDiag, p.1 ≠ p.2 := fun p hp => (Finset.mem_offDiag.mp hp).2.2
  have hsymm : ∀ p ∈ Nw.offDiag, Prod.swap p ∈ Nw.offDiag := by
    intro p hp
    rcases Finset.mem_offDiag.mp hp with ⟨h1, h2, hne⟩
    exact Finset.mem_offDiag.mpr ⟨h2, h1, hne.symm⟩
  have hfilt : Nw.offDiag.filter (fun p => p.1 < p.2) =
      (orderedPairs n).filter (fun p => g.adj p.1 w = true ∧ g.adj p.2 w = true) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_offDiag, Nw, orderedPairs, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, h2, _⟩, hlt⟩
      exact ⟨hlt, by rwa [g.symm], by rwa [g.symm]⟩
    · rintro ⟨hlt, h1, h2⟩
      exact ⟨⟨by rwa [g.symm], by rwa [g.symm], ne_of_lt hlt⟩, hlt⟩
  have hoff : Nw.offDiag.card = degree g w * (degree g w - 1) := by
    rw [Finset.offDiag_card, hcard]
    have hmul : degree g w * degree g w - degree g w = degree g w * (degree g w - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    exact hmul
  rw [← hoff, card_symm_offDiag_eq_two_mul Nw.offDiag hnoDiag hsymm, hfilt]

/-! ### Main Verified Theorems (`solution_*`) -/

/-- **Theorem 1 (Eq. (1)–(2) Hamiltonian–ERGM Map & Edge-Shift Erratum Audit)**:
    Audits the exact algebraic mismatch between Eq. (1) (`H(g)` containing `(φ_e + k_B T) t_e(g)`)
    and Background Par. 8 (defining `θ = -φ / (k_B T)` yet asserting `-H(g) / (k_B T) = θ^T t(g)`):
    1. `-H(g) / (k_B T) = θ_pub^T t(g) - t_e(g)` identically, so the published map fails whenever
       `t_e(g) ≠ 0` by an exact discrepancy of `+t_e(g)` (one unit of `k_B T` per edge).
    2. Shifting only the edge parameter to `θ_{e,corr} = -(φ_e + k_B T) / (k_B T) = θ_{e,pub} - 1`
       restores `-H(g) / (k_B T) = θ_corr^T t(g)` identically for every motif vector `t`.
    3. Pairwise Boltzmann weight ratios under Eq. (1) differ from Eq. (2) at `θ_pub` by the exact
       factor `exp(-(t_e(g₂) - t_e(g₁)))`, and are exactly restored either by `θ_corr` or by the
       effective reference measure `h_eff(g) = exp(-t_e(g)) h(g)`.
    4. Differentiating Eq. (1) with respect to temperature `T` gives `∂H / ∂T = k_B t_e(g)`,
       confirming Eq. (1) is a temperature-dependent effective free energy rather than pure enthalpy
       whenever `t_e(g) ≠ 0`. -/
theorem solution_hamiltonian_ergm_map_and_edge_shift_erratum
    (φ : Fin 9 → ℝ) {kBT : ℝ} (hkBT : kBT ≠ 0) :
    (∀ t : Fin 9 → ℝ,
      -(networkHamiltonian φ kBT t) / kBT = motifDot (thetaPublished φ kBT) t - t idxEdge) ∧
    (∀ t : Fin 9 → ℝ, t idxEdge ≠ 0 →
      -(networkHamiltonian φ kBT t) / kBT ≠ motifDot (thetaPublished φ kBT) t) ∧
    (∀ t : Fin 9 → ℝ,
      -(networkHamiltonian φ kBT t) / kBT = motifDot (thetaCorrected φ kBT) t) ∧
    (thetaCorrected φ kBT idxEdge = thetaPublished φ kBT idxEdge - 1 ∧
      ∀ k : Fin 9, k ≠ idxEdge → thetaCorrected φ kBT k = thetaPublished φ kBT k) ∧
    (∀ (t₁ t₂ : Fin 9 → ℝ) (h₁ h₂ : ℝ), h₁ ≠ 0 → h₂ ≠ 0 →
      (h₂ * Real.exp (-(networkHamiltonian φ kBT t₂) / kBT)) /
        (h₁ * Real.exp (-(networkHamiltonian φ kBT t₁) / kBT)) =
      Real.exp (-(t₂ idxEdge - t₁ idxEdge)) *
        ((h₂ * Real.exp (motifDot (thetaPublished φ kBT) t₂)) /
          (h₁ * Real.exp (motifDot (thetaPublished φ kBT) t₁)))) ∧
    (∀ {G : Type*} (h : G → ℝ) (t : G → Fin 9 → ℝ) (g : G),
      h g * Real.exp (-(networkHamiltonian φ kBT (t g)) / kBT) =
        ergmWeight t (effectiveRefMeasure h t) (thetaPublished φ kBT) g) ∧
    (∀ (kB T : ℝ) (t : Fin 9 → ℝ),
      HasDerivAt (fun temp => networkHamiltonian φ (kB * temp) t) (kB * t idxEdge) T) := by
  have hpub : ∀ t : Fin 9 → ℝ,
      -(networkHamiltonian φ kBT t) / kBT = motifDot (thetaPublished φ kBT) t - t idxEdge := by
    intro t
    rw [networkHamiltonian_eq_motifDot_add]
    unfold motifDot thetaPublished
    have hsum : ∑ k : Fin 9, (-φ k / kBT) * t k = -(∑ k : Fin 9, φ k * t k) / kBT := by
      have hterm : ∀ k : Fin 9, (-φ k / kBT) * t k = (-(φ k * t k)) / kBT := fun k => by ring
      simp_rw [hterm, ← Finset.sum_div, Finset.sum_neg_distrib]
    rw [hsum]
    field_simp [hkBT]
    ring
  have hcorr : ∀ t : Fin 9 → ℝ,
      -(networkHamiltonian φ kBT t) / kBT = motifDot (thetaCorrected φ kBT) t := by
    intro t
    rw [hpub t]
    unfold motifDot thetaCorrected thetaPublished
    have hterm : ∀ k : Fin 9,
        (if k = idxEdge then -(φ idxEdge + kBT) / kBT else -φ k / kBT) * t k =
          (-φ k / kBT) * t k - if k = idxEdge then t k else 0 := by
      intro k
      by_cases hk : k = idxEdge
      · subst hk
        simp only [↓reduceIte]
        field_simp [hkBT]
        ring
      · rw [if_neg hk, if_neg hk]
        ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp
  refine ⟨hpub, ?_, hcorr, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro t hte heq
    rw [hpub t] at heq
    exact hte (by linarith)
  · unfold thetaCorrected thetaPublished
    simp only [↓reduceIte]
    field_simp [hkBT]
    ring
  · intro k hk
    unfold thetaCorrected thetaPublished
    rw [if_neg hk]
  · intro t₁ t₂ h₁ h₂ hh₁ hh₂
    rw [hpub t₁, hpub t₂]
    have hexp1 : Real.exp (motifDot (thetaPublished φ kBT) t₁ - t₁ idxEdge) =
        Real.exp (motifDot (thetaPublished φ kBT) t₁) * Real.exp (-t₁ idxEdge) := by
      rw [sub_eq_add_neg, Real.exp_add]
    have hexp2 : Real.exp (motifDot (thetaPublished φ kBT) t₂ - t₂ idxEdge) =
        Real.exp (motifDot (thetaPublished φ kBT) t₂) * Real.exp (-t₂ idxEdge) := by
      rw [sub_eq_add_neg, Real.exp_add]
    have hexpDiff : Real.exp (-(t₂ idxEdge - t₁ idxEdge)) =
        Real.exp (-t₂ idxEdge) / Real.exp (-t₁ idxEdge) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    rw [hexp1, hexp2, hexpDiff]
    have he1 : Real.exp (motifDot (thetaPublished φ kBT) t₁) ≠ 0 := ne_of_gt (Real.exp_pos _)
    have he2 : Real.exp (-t₁ idxEdge) ≠ 0 := ne_of_gt (Real.exp_pos _)
    field_simp [hh₁, hh₂, he1, he2]
  · intro G h t g
    unfold ergmWeight effectiveRefMeasure
    rw [hpub (t g), sub_eq_add_neg, Real.exp_add]
    ring
  · intro kB T t
    have heq : (fun temp => networkHamiltonian φ (kB * temp) t) =
        fun temp => motifDot φ t + (kB * t idxEdge) * temp := by
      ext temp
      rw [networkHamiltonian_eq_motifDot_add]
      ring
    rw [heq]
    have hd := (hasDerivAt_const T (motifDot φ t)).add
      ((hasDerivAt_id' T).const_mul (kB * t idxEdge))
    exact hd.congr_deriv (by ring)

/-- **Theorem 2 (Eq. (2) ERGM / Boltzmann Cumulants, Global Convexity & Counting-Measure Audit)**:
    For any finite nonempty aggregation-graph microstate space `G`, sufficient statistics
    `t : G → Fin 9 → ℝ`, and positive reference measure `h : G → ℝ`:
    1. `ergmProb t h θ` is a strictly positive normalized probability distribution on `G`.
    2. Scaling `h ↦ c * h` (`c > 0`) leaves `ergmProb` invariant and shifts `logPartition` by
       `log c`; for the counting measure `h ≡ 1`, `microstateEntropy h g = log 1 = 0 ≠ 1`
       (auditing Background Par. 8's statement that `log h(g)` takes a unit value), while
       `microstateEntropy h g = 1 ↔ h g = exp 1`.
    3. Exact directional first cumulant: `d/dα log Z(θ + α v) |_{α=0} = E_θ[v^T t(G)]`.
    4. Exact directional second cumulant: `d/dα E_{θ + α v}[v^T t(G)] |_{α=0} = Var_θ(v^T t(G)) ≥ 0`,
       strictly positive iff `v^T t(g)` is non-constant on `G`.
    5. Monotone motif response: `α ↦ E_{θ + α v}[v^T t(G)]` is `Monotone` (and `StrictMono` when
       `v^T t` is non-constant).
    6. Global convexity of `logPartition`: for all `θ₁, θ₂` and `lam ∈ [0, 1]`,
       `log Z((1 - lam) θ₁ + lam θ₂) ≤ (1 - lam) log Z(θ₁) + lam log Z(θ₂)`. -/
theorem solution_ergm_boltzmann_cumulants_convexity_and_entropy_audit
    {G : Type*} [Fintype G] [Nonempty G]
    (t : G → Fin 9 → ℝ) (h : G → ℝ) (hh : ∀ g, 0 < h g) :
    (∀ θ g, 0 < partitionFunction t h θ ∧ 0 < ergmProb t h θ g ∧
      ∑ g' : G, ergmProb t h θ g' = 1) ∧
    (∀ (c : ℝ), 0 < c → ∀ θ g,
      ergmProb t (fun x => c * h x) θ g = ergmProb t h θ g ∧
      logPartition t (fun x => c * h x) θ = logPartition t h θ + Real.log c) ∧
    (∀ g : G, microstateEntropy (fun _ : G => (1 : ℝ)) g = 0 ∧
      microstateEntropy (fun _ : G => (1 : ℝ)) g ≠ 1 ∧
      (microstateEntropy h g = 1 ↔ h g = Real.exp 1)) ∧
    (∀ θ v : Fin 9 → ℝ,
      HasDerivAt (fun α => logPartition t h (fun k => θ k + α * v k))
        (ergmExpect t h θ (fun g => motifDot v (t g))) 0) ∧
    (∀ θ v : Fin 9 → ℝ,
      HasDerivAt (fun α => ergmExpect t h (fun k => θ k + α * v k) (fun g => motifDot v (t g)))
        (ergmVar t h θ (fun g => motifDot v (t g))) 0 ∧
      0 ≤ ergmVar t h θ (fun g => motifDot v (t g)) ∧
      ((∃ g₁ g₂ : G, motifDot v (t g₁) ≠ motifDot v (t g₂)) →
        0 < ergmVar t h θ (fun g => motifDot v (t g)))) ∧
    (∀ θ v : Fin 9 → ℝ,
      Monotone (fun α => ergmExpect t h (fun k => θ k + α * v k) (fun g => motifDot v (t g))) ∧
      ((∃ g₁ g₂ : G, motifDot v (t g₁) ≠ motifDot v (t g₂)) →
        StrictMono
          (fun α => ergmExpect t h (fun k => θ k + α * v k) (fun g => motifDot v (t g))))) ∧
    (∀ (θ₁ θ₂ : Fin 9 → ℝ) (lam : ℝ), 0 ≤ lam → lam ≤ 1 →
      logPartition t h (fun k => (1 - lam) * θ₁ k + lam * θ₂ k) ≤
        (1 - lam) * logPartition t h θ₁ + lam * logPartition t h θ₂) := by
  have hmono : ∀ θ v : Fin 9 → ℝ,
      Monotone (fun α => ergmExpect t h (fun k => θ k + α * v k) (fun g => motifDot v (t g))) := by
    intro θ v
    have hdiff : Differentiable ℝ
        (fun α => ergmExpect t h (fun k => θ k + α * v k) (fun g => motifDot v (t g))) :=
      fun α => (hasDerivAt_ergmExpect_line t h hh θ v α).differentiableAt
    refine monotone_of_deriv_nonneg hdiff (fun α => ?_)
    rw [(hasDerivAt_ergmExpect_line t h hh θ v α).deriv]
    exact ergmVar_nonneg t h hh _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro θ g
    exact ⟨partitionFunction_pos t h hh θ, ergmProb_pos t h hh θ g, ergmProb_sum_one t h hh θ⟩
  · intro c hc θ g
    have hZscale : partitionFunction t (fun x => c * h x) θ = c * partitionFunction t h θ := by
      unfold partitionFunction ergmWeight
      simp_rw [mul_assoc, ← Finset.mul_sum]
    constructor
    · unfold ergmProb
      rw [hZscale]
      unfold ergmWeight
      have hcne : c ≠ 0 := ne_of_gt hc
      field_simp [hcne]
    · unfold logPartition
      rw [hZscale, Real.log_mul (ne_of_gt hc) (ne_of_gt (partitionFunction_pos t h hh θ))]
      ring
  · intro g
    unfold microstateEntropy
    refine ⟨Real.log_one, by rw [Real.log_one]; norm_num, ?_⟩
    constructor
    · intro hlog
      calc h g = Real.exp (Real.log (h g)) := (Real.exp_log (hh g)).symm
        _ = Real.exp 1 := by rw [hlog]
    · intro hEq
      rw [hEq, Real.log_exp]
  · intro θ v
    have hd := hasDerivAt_logPartition_line t h hh θ v 0
    have hθ0 : (fun k => θ k + (0 : ℝ) * v k) = θ := by ext k; ring
    simpa [hθ0] using hd
  · intro θ v
    have hd := hasDerivAt_ergmExpect_line t h hh θ v 0
    have hθ0 : (fun k => θ k + (0 : ℝ) * v k) = θ := by ext k; ring
    rw [hθ0] at hd
    exact ⟨hd, ergmVar_nonneg t h hh θ _, ergmVar_pos_of_nonconst t h hh θ _⟩
  · intro θ v
    refine ⟨hmono θ v, fun hnc => ?_⟩
    refine strictMono_of_deriv_pos (fun α => ?_)
    rw [(hasDerivAt_ergmExpect_line t h hh θ v α).deriv]
    exact ergmVar_pos_of_nonconst t h hh _ _ hnc
  · intro θ₁ θ₂ lam h0 h1
    set v : Fin 9 → ℝ := fun k => θ₂ k - θ₁ k
    set φl : ℝ → ℝ := fun α => logPartition t h (fun k => θ₁ k + α * v k)
    set dφ : ℝ → ℝ := fun α => ergmExpect t h (fun k => θ₁ k + α * v k) (fun g => motifDot v (t g))
    have hφ_eq : ∀ α : ℝ, (fun k => (1 - α) * θ₁ k + α * θ₂ k) =
        fun k => θ₁ k + α * v k := fun α => by ext k; simp [v]; ring
    have hφ0 : φl 0 = logPartition t h θ₁ := by
      simp [φl]
    have hφ1 : φl 1 = logPartition t h θ₂ := by
      dsimp only [φl]
      congr 1
      ext k
      simp [v]
    rw [hφ_eq lam]
    change φl lam ≤ (1 - lam) * logPartition t h θ₁ + lam * logPartition t h θ₂
    rw [← hφ0, ← hφ1]
    rcases eq_or_lt_of_le h0 with rfl | hlam_pos
    · norm_num
    rcases eq_or_lt_of_le h1 with rfl | hlam_lt
    · norm_num
    have hderiv : ∀ α : ℝ, HasDerivAt φl (dφ α) α :=
      fun α => hasDerivAt_logPartition_line t h hh θ₁ v α
    have hcont : Continuous φl := continuous_iff_continuousAt.mpr
      (fun α => (hderiv α).continuousAt)
    have hmvt1 := exists_hasDerivAt_eq_slope φl dφ hlam_pos hcont.continuousOn
      (fun x _ => hderiv x)
    have hmvt2 := exists_hasDerivAt_eq_slope φl dφ hlam_lt hcont.continuousOn
      (fun x _ => hderiv x)
    rcases hmvt1 with ⟨c₁, ⟨_, hc₁_lt⟩, hslope1⟩
    rcases hmvt2 with ⟨c₂, ⟨hc₂_gt, _⟩, hslope2⟩
    have hle : dφ c₁ ≤ dφ c₂ := hmono θ₁ v (le_of_lt (lt_trans hc₁_lt hc₂_gt))
    rw [hslope1, hslope2] at hle
    have h1mlam : 0 < 1 - lam := by linarith
    rw [sub_zero] at hle
    have hcross : (φl lam - φl 0) * (1 - lam) ≤ (φl 1 - φl lam) * lam := by
      have := (div_le_div_iff₀ hlam_pos h1mlam).mp hle
      linarith
    linarith

/-- **Theorem 3 (Two-State Ratio, Eq. (3) Glauber Detailed Balance & Entropy-Sign Audit)**:
    1. Exact derivation of Methods' unnumbered two-state equilibrium identity
       `P_j / (P_i + P_j) = (1 + exp(β ΔH_{ij} - ΔS_{ij}))⁻¹` and `r_{ij} = A P_j / (P_i + P_j)`
       under forward differences `ΔH_{ij} = H_j - H_i`, `ΔS_{ij} = s_j - s_i`.
    2. Exact continuous-time detailed balance `P_i r_{ij} = P_j r_{ji}` for all states `i, j`;
       for pair-dependent frequency factors `A_{ij}, A_{ji} > 0`, detailed balance holds iff
       `A_{ij} = A_{ji}`.
    3. Exact antisymmetry `ΔF_{ji} = -ΔF_{ij}` and Boltzmann rate ratio
       `r_{ij} / r_{ji} = exp(-ΔF_{ij}) = P_j / P_i`.
    4. Entropy-sign audit: replacing `-ΔS_{ij}` by `+ΔS_{ij}` breaks detailed balance with respect
       to `P` by the exact factor `exp(-2 ΔS_{ij})` (failing iff `s_i ≠ s_j`) and instead obeys
       detailed balance with respect to the inverted-entropy distribution `P^{inv}_g ∝ exp(-β H_g - s_g)`. -/
theorem solution_two_state_ratio_detailed_balance_and_entropy_sign_audit
    {G : Type*} [Fintype G] [Nonempty G]
    (A β : ℝ) (hA : 0 < A) (H s : G → ℝ) (i j : G) :
    (boltzmannProb β H s j / (boltzmannProb β H s i + boltzmannProb β H s j) =
      (1 + Real.exp (freeEnergyDiff β H s i j))⁻¹) ∧
    (glauberRate A β H s i j =
      A * (boltzmannProb β H s j / (boltzmannProb β H s i + boltzmannProb β H s j))) ∧
    (boltzmannProb β H s i * glauberRate A β H s i j =
      boltzmannProb β H s j * glauberRate A β H s j i) ∧
    (∀ Aij Aji : ℝ,
      (boltzmannProb β H s i * glauberRate Aij β H s i j =
        boltzmannProb β H s j * glauberRate Aji β H s j i) ↔ Aij = Aji) ∧
    (freeEnergyDiff β H s j i = -freeEnergyDiff β H s i j ∧
      glauberRate A β H s i j / glauberRate A β H s j i =
        Real.exp (-freeEnergyDiff β H s i j) ∧
      glauberRate A β H s i j / glauberRate A β H s j i =
        boltzmannProb β H s j / boltzmannProb β H s i) ∧
    ((boltzmannProb β H s i * glauberRateBadEntropySign A β H s i j) /
      (boltzmannProb β H s j * glauberRateBadEntropySign A β H s j i) =
        Real.exp (-2 * deltaS s i j) ∧
      (boltzmannProb β H s i * glauberRateBadEntropySign A β H s i j =
        boltzmannProb β H s j * glauberRateBadEntropySign A β H s j i ↔ s i = s j) ∧
      boltzmannProb β H (fun g => -s g) i * glauberRateBadEntropySign A β H s i j =
        boltzmannProb β H (fun g => -s g) j * glauberRateBadEntropySign A β H s j i) := by
  have hpi : 0 < boltzmannProb β H s i := boltzmannProb_pos β H s i
  have hpj : 0 < boltzmannProb β H s j := boltzmannProb_pos β H s j
  have hrate : glauberRate A β H s i j =
      A * (boltzmannProb β H s j / (boltzmannProb β H s i + boltzmannProb β H s j)) :=
    glauberRate_eq_boltzmann_ratio A β H s i j
  have htwo : boltzmannProb β H s j / (boltzmannProb β H s i + boltzmannProb β H s j) =
      (1 + Real.exp (freeEnergyDiff β H s i j))⁻¹ := by
    have h1 := glauberRate_eq_boltzmann_ratio 1 β H s i j
    unfold glauberRate glauberLogistic at h1
    simpa [one_div] using h1.symm
  have hdb_gen : ∀ Aij Aji : ℝ,
      (boltzmannProb β H s i * glauberRate Aij β H s i j =
        boltzmannProb β H s j * glauberRate Aji β H s j i) ↔ Aij = Aji := by
    intro Aij Aji
    rw [glauberRate_eq_boltzmann_ratio Aij β H s i j,
      glauberRate_eq_boltzmann_ratio Aji β H s j i]
    have hcommon : boltzmannProb β H s i * boltzmannProb β H s j /
        (boltzmannProb β H s i + boltzmannProb β H s j) ≠ 0 :=
      ne_of_gt (div_pos (mul_pos hpi hpj) (by linarith))
    have hL : boltzmannProb β H s i *
        (Aij * (boltzmannProb β H s j / (boltzmannProb β H s i + boltzmannProb β H s j))) =
        Aij * (boltzmannProb β H s i * boltzmannProb β H s j /
          (boltzmannProb β H s i + boltzmannProb β H s j)) := by ring
    have hR : boltzmannProb β H s j *
        (Aji * (boltzmannProb β H s i / (boltzmannProb β H s j + boltzmannProb β H s i))) =
        Aji * (boltzmannProb β H s i * boltzmannProb β H s j /
          (boltzmannProb β H s i + boltzmannProb β H s j)) := by
      rw [add_comm (boltzmannProb β H s j) (boltzmannProb β H s i)]
      ring
    rw [hL, hR]
    exact mul_left_inj' hcommon
  have hdb : boltzmannProb β H s i * glauberRate A β H s i j =
      boltzmannProb β H s j * glauberRate A β H s j i := (hdb_gen A A).mpr rfl
  have hanti : freeEnergyDiff β H s j i = -freeEnergyDiff β H s i j := by
    unfold freeEnergyDiff deltaH deltaS
    ring
  have hratio_exp : glauberRate A β H s i j / glauberRate A β H s j i =
      Real.exp (-freeEnergyDiff β H s i j) := by
    unfold glauberRate glauberLogistic
    rw [hanti, Real.exp_neg]
    have hAne : A ≠ 0 := ne_of_gt hA
    have he : Real.exp (freeEnergyDiff β H s i j) ≠ 0 := ne_of_gt (Real.exp_pos _)
    have h1 : (1 : ℝ) + Real.exp (freeEnergyDiff β H s i j) ≠ 0 := by linarith [Real.exp_pos (freeEnergyDiff β H s i j)]
    field_simp [hAne, he, h1]
    ring
  have hratio_prob : glauberRate A β H s i j / glauberRate A β H s j i =
      boltzmannProb β H s j / boltzmannProb β H s i := by
    have hrji : glauberRate A β H s j i ≠ 0 := ne_of_gt (glauberLogistic_pos hA _)
    have hpine : boltzmannProb β H s i ≠ 0 := ne_of_gt hpi
    rw [div_eq_div_iff hrji hpine]
    linarith [hdb]
  have hbad_eq : ∀ u v : G,
      glauberRateBadEntropySign A β H s u v = glauberRate A β H (fun g => -s g) u v := by
    intro u v
    unfold glauberRateBadEntropySign glauberRate freeEnergyDiff deltaS
    congr 2
    ring
  have hbad_inv_db :
      boltzmannProb β H (fun g => -s g) i * glauberRateBadEntropySign A β H s i j =
      boltzmannProb β H (fun g => -s g) j * glauberRateBadEntropySign A β H s j i := by
    rw [hbad_eq i j, hbad_eq j i]
    rw [glauberRate_eq_boltzmann_ratio A β H (fun g => -s g) i j,
      glauberRate_eq_boltzmann_ratio A β H (fun g => -s g) j i,
      add_comm (boltzmannProb β H (fun g => -s g) j)]
    ring
  have hbad_ratio :
      (boltzmannProb β H s i * glauberRateBadEntropySign A β H s i j) /
      (boltzmannProb β H s j * glauberRateBadEntropySign A β H s j i) =
        Real.exp (-2 * deltaS s i j) := by
    rw [hbad_eq i j, hbad_eq j i]
    have hr_bad : glauberRate A β H (fun g => -s g) i j /
        glauberRate A β H (fun g => -s g) j i =
        Real.exp (-freeEnergyDiff β H (fun g => -s g) i j) := by
      unfold glauberRate glauberLogistic
      have ha2 : freeEnergyDiff β H (fun g => -s g) j i =
          -freeEnergyDiff β H (fun g => -s g) i j := by
        unfold freeEnergyDiff deltaH deltaS; ring
      rw [ha2, Real.exp_neg]
      have hAne : A ≠ 0 := ne_of_gt hA
      have he : Real.exp (freeEnergyDiff β H (fun g => -s g) i j) ≠ 0 := ne_of_gt (Real.exp_pos _)
      have h1 : (1 : ℝ) + Real.exp (freeEnergyDiff β H (fun g => -s g) i j) ≠ 0 := by
        linarith [Real.exp_pos (freeEnergyDiff β H (fun g => -s g) i j)]
      field_simp [hAne, he, h1]
      ring
    have hp_ratio : boltzmannProb β H s i / boltzmannProb β H s j =
        Real.exp (freeEnergyDiff β H s i j) := by
      unfold boltzmannProb boltzmannWeight freeEnergyDiff deltaH deltaS
      have hZ : ∑ g' : G, Real.exp (-β * H g' + s g') ≠ 0 := ne_of_gt (boltzmannSum_pos β H s)
      rw [div_div_div_cancel_right₀ hZ, ← Real.exp_sub]
      congr 1
      ring
    calc (boltzmannProb β H s i * glauberRate A β H (fun g => -s g) i j) /
          (boltzmannProb β H s j * glauberRate A β H (fun g => -s g) j i)
        = (boltzmannProb β H s i / boltzmannProb β H s j) *
            (glauberRate A β H (fun g => -s g) i j / glauberRate A β H (fun g => -s g) j i) := by
          ring
      _ = Real.exp (freeEnergyDiff β H s i j) *
            Real.exp (-freeEnergyDiff β H (fun g => -s g) i j) := by
          rw [hp_ratio, hr_bad]
      _ = Real.exp (-2 * deltaS s i j) := by
          rw [← Real.exp_add]
          unfold freeEnergyDiff deltaH deltaS
          congr 1
          ring
  refine ⟨htwo, hrate, hdb, hdb_gen, ⟨hanti, hratio_exp, hratio_prob⟩,
    ⟨hbad_ratio, ?_, hbad_inv_db⟩⟩
  have hden_pos : 0 < boltzmannProb β H s j * glauberRateBadEntropySign A β H s j i :=
    mul_pos hpj (glauberLogistic_pos hA _)
  constructor
  · intro heq
    have h1 : Real.exp (-2 * deltaS s i j) = 1 := by
      rw [← hbad_ratio, heq, div_self (ne_of_gt hden_pos)]
    have h0 : -2 * deltaS s i j = 0 :=
      Real.exp_injective (by simpa [Real.exp_zero] using h1)
    unfold deltaS at h0
    linarith
  · intro hsi
    have h1 : Real.exp (-2 * deltaS s i j) = 1 := by
      unfold deltaS
      rw [hsi]
      norm_num
    rw [h1] at hbad_ratio
    exact (div_eq_one_iff_eq (ne_of_gt hden_pos)).mp hbad_ratio

/-- **Theorem 4 (Arrhenius Asymptotics & Barrierless Glauber Conservation-Law Obstruction)**:
    Audits Methods' reduction of Eq. (3) to the Arrhenius rate law `k_{ij} = A exp(-β E_a)`:
    1. Exact relation `glauberLogistic A (β E_a) = k_{ij} / (1 + exp(-β E_a))` and strict upper
       bound `0 < glauberLogistic A (β E_a) < k_{ij}` for all `A > 0` and all `β, E_a ∈ ℝ`.
    2. Exact relative error `(k_{ij} - r_{ij}) / k_{ij} = (1 + exp(β E_a))⁻¹`, giving an exact
       50% gap at `β E_a = 0`, threshold characterization `< ε ↔ exp(β E_a) > ε⁻¹ - 1`, and
       exact uphill Arrhenius limit `r_{ij} / k_{ij} → 1` as `β E_a → +∞`.
    3. Downhill collision-rate saturation: `glauberLogistic A x → A` as `x → -∞`, with
       `A / 2 < glauberLogistic A x < A` for all `x < 0`.
    4. **Barrierless Conservation Law**: for ALL states `i, j`, `r_{ij} + r_{ji} = A`, hence
       `max(r_{ij}, r_{ji}) ≥ A / 2` (and `r_{ij} = r_{ji} = A / 2` when `ΔF_{ij} = 0`). Thus
       Eq. (3) cannot represent a symmetric transition-state activation barrier `E‡` suppressing
       both forward and reverse rates below `A / 2`. -/
theorem solution_arrhenius_asymptotics_and_barrierless_obstruction
    {A : ℝ} (hA : 0 < A) :
    (∀ β Ea : ℝ,
      glauberLogistic A (β * Ea) = arrheniusRate A β Ea / (1 + Real.exp (-β * Ea)) ∧
      0 < glauberLogistic A (β * Ea) ∧
      glauberLogistic A (β * Ea) < arrheniusRate A β Ea) ∧
    (∀ β Ea : ℝ,
      (arrheniusRate A β Ea - glauberLogistic A (β * Ea)) / arrheniusRate A β Ea =
        1 / (1 + Real.exp (β * Ea))) ∧
    (∀ β : ℝ, glauberLogistic A (β * 0) = arrheniusRate A β 0 / 2) ∧
    (∀ (β Ea ε : ℝ), 0 < ε → ε < 1 →
      ((arrheniusRate A β Ea - glauberLogistic A (β * Ea)) / arrheniusRate A β Ea < ε ↔
        1 / ε - 1 < Real.exp (β * Ea))) ∧
    Tendsto (fun x : ℝ => glauberLogistic A x / (A * Real.exp (-x))) atTop (nhds 1) ∧
    Tendsto (fun x : ℝ => glauberLogistic A x) atBot (nhds A) ∧
    (∀ x : ℝ, x < 0 → A / 2 < glauberLogistic A x ∧ glauberLogistic A x < A) ∧
    (∀ {G : Type*} (β : ℝ) (H s : G → ℝ) (i j : G),
      glauberRate A β H s i j + glauberRate A β H s j i = A ∧
      A / 2 ≤ max (glauberRate A β H s i j) (glauberRate A β H s j i) ∧
      (freeEnergyDiff β H s i j = 0 →
        glauberRate A β H s i j = A / 2 ∧ glauberRate A β H s j i = A / 2)) := by
  have hrel : ∀ β Ea : ℝ,
      glauberLogistic A (β * Ea) = arrheniusRate A β Ea / (1 + Real.exp (-β * Ea)) := by
    intro β Ea
    unfold glauberLogistic arrheniusRate
    have hneg : Real.exp (-β * Ea) = (Real.exp (β * Ea))⁻¹ := by
      rw [neg_mul, Real.exp_neg]
    have hpos : Real.exp (β * Ea) ≠ 0 := ne_of_gt (Real.exp_pos _)
    have h1 : (1 : ℝ) + Real.exp (β * Ea) ≠ 0 := by linarith [Real.exp_pos (β * Ea)]
    rw [hneg]
    field_simp [hpos, h1]
    ring
  have herr : ∀ β Ea : ℝ,
      (arrheniusRate A β Ea - glauberLogistic A (β * Ea)) / arrheniusRate A β Ea =
        1 / (1 + Real.exp (β * Ea)) := by
    intro β Ea
    have hkpos : 0 < arrheniusRate A β Ea := mul_pos hA (Real.exp_pos _)
    have hkne : arrheniusRate A β Ea ≠ 0 := ne_of_gt hkpos
    rw [hrel β Ea]
    have hneg : Real.exp (-β * Ea) = (Real.exp (β * Ea))⁻¹ := by
      rw [neg_mul, Real.exp_neg]
    have hpos : Real.exp (β * Ea) ≠ 0 := ne_of_gt (Real.exp_pos _)
    have h1 : (1 : ℝ) + Real.exp (β * Ea) ≠ 0 := by linarith [Real.exp_pos (β * Ea)]
    rw [hneg]
    field_simp [hkne, hpos, h1]
    ring
  refine ⟨?_, herr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro β Ea
    refine ⟨hrel β Ea, glauberLogistic_pos hA _, ?_⟩
    rw [hrel β Ea]
    have hkpos : 0 < arrheniusRate A β Ea := mul_pos hA (Real.exp_pos _)
    have hden : 1 < 1 + Real.exp (-β * Ea) := by linarith [Real.exp_pos (-β * Ea)]
    exact div_lt_self hkpos hden
  · intro β
    unfold glauberLogistic arrheniusRate
    norm_num
  · intro β Ea ε hε0 _
    rw [herr β Ea]
    have hden : 0 < 1 + Real.exp (β * Ea) := by linarith [Real.exp_pos (β * Ea)]
    rw [div_lt_iff₀ hden]
    constructor
    · intro hlt
      have h1 : 1 / ε < 1 + Real.exp (β * Ea) := by
        rw [div_lt_iff₀ hε0]
        linarith
      linarith
    · intro hgt
      have h1 : 1 / ε < 1 + Real.exp (β * Ea) := by linarith
      have h2 := (div_lt_iff₀ hε0).mp h1
      linarith
  · have hsimp : (fun x : ℝ => glauberLogistic A x / (A * Real.exp (-x))) =
        fun x : ℝ => (1 : ℝ) / (1 + Real.exp (-x)) := by
      ext x
      have h1 := hrel 1 x
      unfold arrheniusRate at h1
      simp only [one_mul, neg_mul] at h1
      rw [h1]
      have hAne : A ≠ 0 := ne_of_gt hA
      have he : Real.exp (-x) ≠ 0 := ne_of_gt (Real.exp_pos (-x))
      have hd : (1 : ℝ) + Real.exp (-x) ≠ 0 := by linarith [Real.exp_pos (-x)]
      field_simp [hAne, he, hd]
    rw [hsimp]
    have hexp0 : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have hden : Tendsto (fun x : ℝ => (1 : ℝ) + Real.exp (-x)) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add hexp0
    have hlim : Tendsto (fun x : ℝ => (1 : ℝ) / (1 + Real.exp (-x))) atTop (nhds ((1 : ℝ) / (1 + 0))) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div hden (by norm_num : (1 : ℝ) + 0 ≠ 0)
    simpa using hlim
  · unfold glauberLogistic
    have hden : Tendsto (fun x : ℝ => (1 : ℝ) + Real.exp x) atBot (nhds (1 + 0)) :=
      tendsto_const_nhds.add Real.tendsto_exp_atBot
    have hlim : Tendsto (fun x : ℝ => A / (1 + Real.exp x)) atBot (nhds (A / (1 + 0))) :=
      (tendsto_const_nhds (x := A)).div hden (by norm_num : (1 : ℝ) + 0 ≠ 0)
    simpa using hlim
  · intro x hx
    refine ⟨?_, glauberLogistic_lt hA x⟩
    unfold glauberLogistic
    have hexp_lt : Real.exp x < 1 := Real.exp_lt_one_iff.mpr hx
    have hden_pos : 0 < 1 + Real.exp x := by linarith [Real.exp_pos x]
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hden_pos]
    nlinarith
  · intro G β H s i j
    have hanti : freeEnergyDiff β H s j i = -freeEnergyDiff β H s i j := by
      unfold freeEnergyDiff deltaH deltaS; ring
    have hsum : glauberRate A β H s i j + glauberRate A β H s j i = A := by
      unfold glauberRate
      rw [hanti]
      exact glauberLogistic_add_neg A _
    refine ⟨hsum, ?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      have h1 : glauberRate A β H s i j < A / 2 := lt_of_le_of_lt (le_max_left _ _) hlt
      have h2 : glauberRate A β H s j i < A / 2 := lt_of_le_of_lt (le_max_right _ _) hlt
      linarith
    · intro h0
      unfold glauberRate glauberLogistic
      rw [hanti, h0]
      norm_num

/-- **Theorem 5 (Jump Markov Chain: CTMC vs Embedded Chain Stationary Distribution & Hamming-1 Cube)**:
    For any finite nonempty state space `G` with symmetric, irreflexive, nonempty neighborhoods `adj`
    and collision frequency `A > 0`:
    1. Uniform exit-rate and holding-time bounds: `0 < R_{i+} < A * |N_i|` and
       `1 / (A * |N_i|) < 1 / R_{i+}`.
    2. Stochasticity of the embedded jump matrix `P_{ij} = r_{ij} / R_{i+}`: `0 ≤ P_{ij}` and
       `∑_j P_{ij} = 1`.
    3. CTMC balance: `∑_j Q_{ij} = 0` and exact global balance `∑_i P_i Q_{ij} = 0` for the
       Boltzmann equilibrium `P`.
    4. Embedded jump chain reversibility & exact stationary distribution `π_i ∝ R_{i+} P_i`:
       `π_i P_{ij} = π_j P_{ji}`, `∑_i π_i = 1`, and `∑_i π_i P_{ij} = π_j`.
    5. **Exact CTMC-vs-Embedded Discrepancy Audit**:
       - `π = P` on all states iff `R_{i+}` is constant across `G`.
       - Holding-time reweighting `(π_i / R_{i+}) / ∑_k (π_k / R_{k+}) = P_i` recovers the exact
         Boltzmann distribution.
       - Concrete two-state dimerization counterexample (`Bool`, `dimerAdj`): whenever
         `ΔF_{01} ≠ 0`, `π = (1/2, 1/2)` strictly disagrees with the Boltzmann distribution `P`.
    6. Single-Hamming-step hypercube regularity: on binary edge configurations `Fin E → Bool`,
       `hamming1Adj` is symmetric, irreflexive, and every state has exact neighborhood size `E`. -/
theorem solution_jump_markov_chain_ctmc_vs_embedded_stationary
    {G : Type*} [Fintype G] [Nonempty G] [DecidableEq G]
    (adj : G → G → Prop) [DecidableRel adj]
    (hsymm : ∀ i j, adj i j → adj j i)
    (hirr : ∀ i, ¬ adj i i)
    (hnonempty : ∀ i, (neighborSet adj i).Nonempty)
    {A : ℝ} (hA : 0 < A) (β : ℝ) (H s : G → ℝ) :
    (∀ i, 0 < exitRate adj A β H s i ∧
      exitRate adj A β H s i < A * ((neighborSet adj i).card : ℝ) ∧
      1 / (A * ((neighborSet adj i).card : ℝ)) < 1 / exitRate adj A β H s i) ∧
    (∀ i j, 0 ≤ jumpProb adj A β H s i j) ∧
    (∀ i, ∑ j : G, jumpProb adj A β H s i j = 1) ∧
    (∀ i, ∑ j : G, ctmcGenerator adj A β H s i j = 0) ∧
    (∀ j, ∑ i : G, boltzmannProb β H s i * ctmcGenerator adj A β H s i j = 0) ∧
    (∀ i j, embeddedStationary adj A β H s i * jumpProb adj A β H s i j =
      embeddedStationary adj A β H s j * jumpProb adj A β H s j i) ∧
    (∑ i : G, embeddedStationary adj A β H s i = 1) ∧
    (∀ j, ∑ i : G, embeddedStationary adj A β H s i * jumpProb adj A β H s i j =
      embeddedStationary adj A β H s j) ∧
    ((∀ i, embeddedStationary adj A β H s i = boltzmannProb β H s i) ↔
      ∀ i j, exitRate adj A β H s i = exitRate adj A β H s j) ∧
    (∀ i, (embeddedStationary adj A β H s i / exitRate adj A β H s i) /
      (∑ k : G, embeddedStationary adj A β H s k / exitRate adj A β H s k) =
        boltzmannProb β H s i) ∧
    (∀ (Hd sd : Bool → ℝ), freeEnergyDiff β Hd sd false true ≠ 0 →
      embeddedStationary dimerAdj A β Hd sd false = 1 / 2 ∧
      embeddedStationary dimerAdj A β Hd sd true = 1 / 2 ∧
      embeddedStationary dimerAdj A β Hd sd false ≠ boltzmannProb β Hd sd false) ∧
    (∀ (E : ℕ) (x : Fin E → Bool),
      (∀ y, hamming1Adj x y → hamming1Adj y x) ∧
      ¬ hamming1Adj x x ∧
      (neighborSet (@hamming1Adj E) x).card = E) := by
  have hExitPos : ∀ i, 0 < exitRate adj A β H s i := fun i => by
    unfold exitRate
    exact Finset.sum_pos (fun j _ => glauberLogistic_pos hA _) (hnonempty i)
  have hExitLt : ∀ i, exitRate adj A β H s i < A * ((neighborSet adj i).card : ℝ) := fun i => by
    unfold exitRate glauberRate
    have hlt := Finset.sum_lt_sum_of_nonempty (hnonempty i)
      (fun j _ => glauberLogistic_lt hA (freeEnergyDiff β H s i j))
    simpa [nsmul_eq_mul, mul_comm] using hlt
  have hZemb_pos : 0 < ∑ k : G, exitRate adj A β H s k * boltzmannProb β H s k := by
    exact Finset.sum_pos
      (fun k _ => mul_pos (hExitPos k) (boltzmannProb_pos β H s k)) Finset.univ_nonempty
  have hZemb_ne : ∑ k : G, exitRate adj A β H s k * boltzmannProb β H s k ≠ 0 := ne_of_gt hZemb_pos
  have hdb : ∀ i j, boltzmannProb β H s i * glauberRate A β H s i j =
      boltzmannProb β H s j * glauberRate A β H s j i := fun i j => by
    rw [glauberRate_eq_boltzmann_ratio A β H s i j, glauberRate_eq_boltzmann_ratio A β H s j i,
      add_comm (boltzmannProb β H s j)]
    ring
  have hJumpSum : ∀ i, ∑ j : G, jumpProb adj A β H s i j = 1 := fun i => by
    unfold jumpProb
    rw [← Finset.sum_filter]
    change ∑ j ∈ neighborSet adj i, glauberRate A β H s i j / exitRate adj A β H s i = 1
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt (hExitPos i))
  have hEmbDB : ∀ i j, embeddedStationary adj A β H s i * jumpProb adj A β H s i j =
      embeddedStationary adj A β H s j * jumpProb adj A β H s j i := fun i j => by
    unfold embeddedStationary jumpProb
    by_cases hij : adj i j
    · have hji : adj j i := hsymm i j hij
      simp only [hij, hji, ↓reduceIte]
      have hRi : exitRate adj A β H s i ≠ 0 := ne_of_gt (hExitPos i)
      have hRj : exitRate adj A β H s j ≠ 0 := ne_of_gt (hExitPos j)
      have hL : (exitRate adj A β H s i * boltzmannProb β H s i) /
          (∑ k : G, exitRate adj A β H s k * boltzmannProb β H s k) *
          (glauberRate A β H s i j / exitRate adj A β H s i) =
          (boltzmannProb β H s i * glauberRate A β H s i j) /
          (∑ k : G, exitRate adj A β H s k * boltzmannProb β H s k) := by
        field_simp [hRi, hZemb_ne]
      have hR : (exitRate adj A β H s j * boltzmannProb β H s j) /
          (∑ k : G, exitRate adj A β H s k * boltzmannProb β H s k) *
          (glauberRate A β H s j i / exitRate adj A β H s j) =
          (boltzmannProb β H s j * glauberRate A β H s j i) /
          (∑ k : G, exitRate adj A β H s k * boltzmannProb β H s k) := by
        field_simp [hRj, hZemb_ne]
      rw [hL, hR, hdb i j]
    · have hji : ¬ adj j i := fun h => hij (hsymm j i h)
      simp [hij, hji]
  refine ⟨?_, ?_, hJumpSum, ?_, ?_, hEmbDB, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨hExitPos i, hExitLt i, ?_⟩
    exact one_div_lt_one_div_of_lt (hExitPos i) (hExitLt i)
  · intro i j
    unfold jumpProb
    split_ifs
    · exact le_of_lt (div_pos (glauberLogistic_pos hA _) (hExitPos i))
    · exact le_rfl
  · intro i
    unfold ctmcGenerator
    have hsplit : ∑ j : G, (if adj i j then glauberRate A β H s i j
        else if i = j then -exitRate adj A β H s i else 0) =
      (∑ j : G, if adj i j then glauberRate A β H s i j else 0) +
      (∑ j : G, if i = j then -exitRate adj A β H s i else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases hij : adj i j
      · have hne : i ≠ j := fun h => hirr i (h ▸ hij)
        simp [hij, hne]
      · simp [hij]
    rw [hsplit, ← Finset.sum_filter]
    have hdiag : (∑ j : G, if i = j then -exitRate adj A β H s i else 0) =
        -exitRate adj A β H s i := by
      simp
    rw [hdiag]
    change exitRate adj A β H s i + (-exitRate adj A β H s i) = 0
    ring
  · intro j
    unfold ctmcGenerator
    have hsplit : ∑ i : G, boltzmannProb β H s i *
        (if adj i j then glauberRate A β H s i j
          else if i = j then -exitRate adj A β H s i else 0) =
      (∑ i : G, if adj j i then boltzmannProb β H s i * glauberRate A β H s i j else 0) +
      (∑ i : G, if i = j then boltzmannProb β H s i * (-exitRate adj A β H s i) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      by_cases hij : adj i j
      · have hji : adj j i := hsymm i j hij
        have hne : i ≠ j := fun h => hirr j (h ▸ hij)
        simp [hij, hji, hne]
      · have hji : ¬ adj j i := fun h => hij (hsymm j i h)
        simp [hij, hji]
    rw [hsplit]
    have hterm1 : (∑ i : G, if adj j i then boltzmannProb β H s i * glauberRate A β H s i j else 0) =
        boltzmannProb β H s j * exitRate adj A β H s j := by
      rw [← Finset.sum_filter]
      change ∑ i ∈ neighborSet adj j, boltzmannProb β H s i * glauberRate A β H s i j = _
      simp_rw [hdb _ j]
      rw [← Finset.mul_sum]
      rfl
    have hterm2 : (∑ i : G, if i = j then boltzmannProb β H s i * (-exitRate adj A β H s i) else 0) =
        -(boltzmannProb β H s j * exitRate adj A β H s j) := by
      simp
    rw [hterm1, hterm2]
    ring
  · unfold embeddedStationary
    rw [← Finset.sum_div]
    exact div_self hZemb_ne
  · intro j
    calc ∑ i : G, embeddedStationary adj A β H s i * jumpProb adj A β H s i j
        = ∑ i : G, embeddedStationary adj A β H s j * jumpProb adj A β H s j i :=
          Finset.sum_congr rfl (fun i _ => hEmbDB i j)
      _ = embeddedStationary adj A β H s j * ∑ i : G, jumpProb adj A β H s j i := by
          rw [← Finset.mul_sum]
      _ = embeddedStationary adj A β H s j := by rw [hJumpSum j, mul_one]
  · constructor
    · intro heq i j
      have hi := heq i
      have hj := heq j
      unfold embeddedStationary at hi hj
      have hpi : boltzmannProb β H s i ≠ 0 := ne_of_gt (boltzmannProb_pos β H s i)
      have hpj : boltzmannProb β H s j ≠ 0 := ne_of_gt (boltzmannProb_pos β H s j)
      have hRi : exitRate adj A β H s i =
          ∑ k : G, exitRate adj A β H s k * boltzmannProb β H s k := by
        have hmul := (div_eq_iff hZemb_ne).mp hi
        exact mul_right_cancel₀ hpi (by linarith)
      have hRj : exitRate adj A β H s j =
          ∑ k : G, exitRate adj A β H s k * boltzmannProb β H s k := by
        have hmul := (div_eq_iff hZemb_ne).mp hj
        exact mul_right_cancel₀ hpj (by linarith)
      exact hRi.trans hRj.symm
    · intro hconst i
      unfold embeddedStationary
      have hZ : ∑ k : G, exitRate adj A β H s k * boltzmannProb β H s k =
          exitRate adj A β H s i := by
        calc ∑ k : G, exitRate adj A β H s k * boltzmannProb β H s k
            = ∑ k : G, exitRate adj A β H s i * boltzmannProb β H s k :=
              Finset.sum_congr rfl (fun k _ => by rw [hconst k i])
          _ = exitRate adj A β H s i * ∑ k : G, boltzmannProb β H s k := by
              rw [← Finset.mul_sum]
          _ = exitRate adj A β H s i := by rw [boltzmannProb_sum_one β H s, mul_one]
      rw [hZ]
      have hRi : exitRate adj A β H s i ≠ 0 := ne_of_gt (hExitPos i)
      field_simp [hRi]
  · intro i
    have hsimp : ∀ k : G,
        embeddedStationary adj A β H s k / exitRate adj A β H s k =
          boltzmannProb β H s k /
            ∑ m : G, exitRate adj A β H s m * boltzmannProb β H s m := fun k => by
      unfold embeddedStationary
      have hRk : exitRate adj A β H s k ≠ 0 := ne_of_gt (hExitPos k)
      field_simp [hRk, hZemb_ne]
    simp_rw [hsimp]
    rw [← Finset.sum_div, boltzmannProb_sum_one β H s]
    field_simp [hZemb_ne]
  · intro Hd sd hne0
    have hNf : neighborSet dimerAdj false = {true} := by decide
    have hNt : neighborSet dimerAdj true = {false} := by decide
    have hRf : exitRate dimerAdj A β Hd sd false = glauberRate A β Hd sd false true := by
      unfold exitRate; rw [hNf, Finset.sum_singleton]
    have hRt : exitRate dimerAdj A β Hd sd true = glauberRate A β Hd sd true false := by
      unfold exitRate; rw [hNt, Finset.sum_singleton]
    have hdb_d : boltzmannProb β Hd sd false * glauberRate A β Hd sd false true =
        boltzmannProb β Hd sd true * glauberRate A β Hd sd true false := by
      rw [glauberRate_eq_boltzmann_ratio A β Hd sd false true,
        glauberRate_eq_boltzmann_ratio A β Hd sd true false,
        add_comm (boltzmannProb β Hd sd true)]
      ring
    set c := glauberRate A β Hd sd false true * boltzmannProb β Hd sd false
    have hcpos : 0 < c := mul_pos (glauberLogistic_pos hA _) (boltzmannProb_pos β Hd sd false)
    have hcne : c ≠ 0 := ne_of_gt hcpos
    have hZ2 : (∑ k : Bool, exitRate dimerAdj A β Hd sd k * boltzmannProb β Hd sd k) = 2 * c := by
      rw [Fintype.sum_bool, hRf, hRt]
      linarith [hdb_d]
    have hpi_f : embeddedStationary dimerAdj A β Hd sd false = 1 / 2 := by
      unfold embeddedStationary
      rw [hZ2, hRf]
      change c / (2 * c) = 1 / 2
      field_simp [hcne]
    have hpi_t : embeddedStationary dimerAdj A β Hd sd true = 1 / 2 := by
      unfold embeddedStationary
      rw [hZ2, hRt]
      have ht : glauberRate A β Hd sd true false * boltzmannProb β Hd sd true = c := by
        linarith [hdb_d]
      rw [ht]
      field_simp [hcne]
    refine ⟨hpi_f, hpi_t, ?_⟩
    rw [hpi_f]
    intro heq
    have hsum2 : boltzmannProb β Hd sd false + boltzmannProb β Hd sd true = 1 := by
      have := boltzmannProb_sum_one β Hd sd
      rw [Fintype.sum_bool] at this
      linarith
    have hpt : boltzmannProb β Hd sd true = 1 / 2 := by linarith
    have hratio : boltzmannProb β Hd sd true /
        (boltzmannProb β Hd sd false + boltzmannProb β Hd sd true) = 1 / 2 := by
      rw [← heq, hpt]
      norm_num
    have htwo := glauberRate_eq_boltzmann_ratio 1 β Hd sd false true
    unfold glauberRate glauberLogistic at htwo
    rw [hratio] at htwo
    have hexp1 : Real.exp (freeEnergyDiff β Hd sd false true) = 1 := by
      have hpos : 0 < 1 + Real.exp (freeEnergyDiff β Hd sd false true) := by
        linarith [Real.exp_pos (freeEnergyDiff β Hd sd false true)]
      rw [div_eq_iff (ne_of_gt hpos)] at htwo
      linarith
    exact hne0 (Real.exp_injective (by simpa [Real.exp_zero] using hexp1))
  · intro E x
    refine ⟨?_, ?_, ?_⟩
    · intro y hxy
      unfold hamming1Adj at hxy ⊢
      have hEq : Finset.univ.filter (fun e : Fin E => y e ≠ x e) =
          Finset.univ.filter (fun e : Fin E => x e ≠ y e) := by
        ext e; simp [ne_comm]
      rw [hEq]
      exact hxy
    · unfold hamming1Adj
      simp
    · set flip : Fin E → (Fin E → Bool) := fun e => Function.update x e (!x e)
      have hinj : Function.Injective flip := by
        intro e₁ e₂ hEq
        by_contra hne
        have hval := congrFun hEq e₁
        simp only [flip, Function.update_self, Function.update_of_ne hne] at hval
        cases hxe : x e₁ <;> simp [hxe] at hval
      have himg : neighborSet (@hamming1Adj E) x = Finset.univ.image flip := by
        ext y
        simp only [neighborSet, hamming1Adj, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image]
        constructor
        · intro hcard
          rcases Finset.card_eq_one.mp hcard with ⟨e, he⟩
          refine ⟨e, ?_⟩
          ext i
          by_cases hie : i = e
          · subst hie
            have hmem : i ∈ Finset.univ.filter (fun j : Fin E => x j ≠ y j) := by
              rw [he]; exact Finset.mem_singleton_self i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            simp only [flip, Function.update_self]
            cases hxi : x i <;> cases hyi : y i <;> simp [hxi, hyi] at hmem ⊢
          · have hnot : i ∉ Finset.univ.filter (fun j : Fin E => x j ≠ y j) := by
              rw [he]; simp [hie]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
            simp [flip, Function.update_of_ne hie, hnot]
        · rintro ⟨e, rfl⟩
          have hfilt : Finset.univ.filter (fun i : Fin E => x i ≠ flip e i) = {e} := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            by_cases hie : i = e
            · subst hie
              simp only [flip, Function.update_self, iff_true]
              cases x i <;> decide
            · simp [flip, hie]
          rw [hfilt, Finset.card_singleton]
      rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- **Theorem 6 (Fibril-vs-Amorphous Barrier Monotonicity & Downhill Kinetic-Trapping Ceiling)**:
    Analyzes competing fibrillar (`f`) vs amorphous/defect (`a`) transitions from state `i` under
    Eq. (3) Glauber kinetics (`A > 0`):
    1. Strict antitone barrier monotonicity and negative derivative
       `d/dx [A / (1 + exp x)] = -A exp(x) / (1 + exp x)^2 < 0`.
    2. Exact four-way equivalence between lower free-energy barrier, faster Glauber rate, higher
       jump probability (for `f, a ∈ N_i`), and higher equilibrium Boltzmann probability.
    3. **Universal Kinetic-vs-Thermodynamic Selectivity Compression**: whenever `ΔF_{if} < ΔF_{ia}`,
       `1 < r_{if} / r_{ia} < P_f / P_a` strictly (the kinetic branching ratio always understates
       the thermodynamic Boltzmann preference!).
    4. **Downhill Kinetic-Trapping Ceiling (Condensate Annealing Mechanism)**: whenever both moves
       are downhill (`ΔF_{if} < ΔF_{ia} ≤ 0`), `r_{if} / r_{ia} < 1 + exp(ΔF_{ia}) ≤ 2`,
       regardless of how arbitrarily large `P_f / P_a = exp(ΔF_{ia} - ΔF_{if})` is!
    5. Exact inverse-temperature (`β`) derivative sign: cooling (`β ↑`) strictly slows uphill moves
       (`ΔH > 0`) and strictly accelerates downhill moves (`ΔH < 0`). -/
theorem solution_fibril_vs_amorphous_barrier_monotonicity_and_trapping
    {G : Type*} [Fintype G] [Nonempty G]
    (adj : G → G → Prop) [DecidableRel adj]
    {A : ℝ} (hA : 0 < A) (β : ℝ) (H s : G → ℝ) :
    StrictAnti (glauberLogistic A) ∧
    (∀ x : ℝ, HasDerivAt (glauberLogistic A)
        (-A * Real.exp x / (1 + Real.exp x) ^ 2) x ∧
      -A * Real.exp x / (1 + Real.exp x) ^ 2 < 0) ∧
    (∀ i f a : G,
      (freeEnergyDiff β H s i f < freeEnergyDiff β H s i a ↔
        glauberRate A β H s i a < glauberRate A β H s i f) ∧
      (freeEnergyDiff β H s i f < freeEnergyDiff β H s i a ↔
        boltzmannProb β H s a < boltzmannProb β H s f) ∧
      (adj i f → adj i a →
        (freeEnergyDiff β H s i f < freeEnergyDiff β H s i a ↔
          jumpProb adj A β H s i a < jumpProb adj A β H s i f))) ∧
    (∀ i f a : G, freeEnergyDiff β H s i f < freeEnergyDiff β H s i a →
      1 < glauberRate A β H s i f / glauberRate A β H s i a ∧
      glauberRate A β H s i f / glauberRate A β H s i a <
        boltzmannProb β H s f / boltzmannProb β H s a) ∧
    (∀ i f a : G, freeEnergyDiff β H s i f < freeEnergyDiff β H s i a →
      freeEnergyDiff β H s i a ≤ 0 →
      glauberRate A β H s i f / glauberRate A β H s i a <
        1 + Real.exp (freeEnergyDiff β H s i a) ∧
      glauberRate A β H s i f / glauberRate A β H s i a < 2) ∧
    (∀ (ΔH ΔS b : ℝ),
      HasDerivAt (fun beta => glauberLogistic A (beta * ΔH - ΔS))
        (-A * ΔH * Real.exp (b * ΔH - ΔS) / (1 + Real.exp (b * ΔH - ΔS)) ^ 2) b ∧
      (0 < ΔH → -A * ΔH * Real.exp (b * ΔH - ΔS) / (1 + Real.exp (b * ΔH - ΔS)) ^ 2 < 0) ∧
      (ΔH < 0 → 0 < -A * ΔH * Real.exp (b * ΔH - ΔS) / (1 + Real.exp (b * ΔH - ΔS)) ^ 2)) := by
  have hAnti : StrictAnti (glauberLogistic A) := by
    intro x y hxy
    unfold glauberLogistic
    have hdenx : 0 < 1 + Real.exp x := by linarith [Real.exp_pos x]
    have hdeny : 0 < 1 + Real.exp y := by linarith [Real.exp_pos y]
    have hexp : Real.exp x < Real.exp y := Real.exp_lt_exp.mpr hxy
    exact div_lt_div_of_pos_left hA hdenx (by linarith)
  have hProbRatio : ∀ i f a : G,
      boltzmannProb β H s f / boltzmannProb β H s a =
        Real.exp (freeEnergyDiff β H s i a - freeEnergyDiff β H s i f) := by
    intro i f a
    unfold boltzmannProb boltzmannWeight freeEnergyDiff deltaH deltaS
    have hZ : ∑ g' : G, Real.exp (-β * H g' + s g') ≠ 0 := ne_of_gt (boltzmannSum_pos β H s)
    rw [div_div_div_cancel_right₀ hZ, ← Real.exp_sub]
    congr 1
    ring
  have hRateRatio : ∀ i f a : G,
      glauberRate A β H s i f / glauberRate A β H s i a =
        (1 + Real.exp (freeEnergyDiff β H s i a)) /
          (1 + Real.exp (freeEnergyDiff β H s i f)) := by
    intro i f a
    unfold glauberRate glauberLogistic
    have hAne : A ≠ 0 := ne_of_gt hA
    have h1 : (1 : ℝ) + Real.exp (freeEnergyDiff β H s i f) ≠ 0 := by
      linarith [Real.exp_pos (freeEnergyDiff β H s i f)]
    have h2 : (1 : ℝ) + Real.exp (freeEnergyDiff β H s i a) ≠ 0 := by
      linarith [Real.exp_pos (freeEnergyDiff β H s i a)]
    field_simp [hAne, h1, h2]
  have hDerivGl : ∀ x : ℝ, HasDerivAt (glauberLogistic A)
      (-A * Real.exp x / (1 + Real.exp x) ^ 2) x := fun x => by
    unfold glauberLogistic
    have hden : HasDerivAt (fun y => (1 : ℝ) + Real.exp y) (Real.exp x) x := by
      have h := (hasDerivAt_const x (1 : ℝ)).add (Real.hasDerivAt_exp x)
      exact h.congr_deriv (by ring)
    have hne : (1 : ℝ) + Real.exp x ≠ 0 := by linarith [Real.exp_pos x]
    have hdiv := (hasDerivAt_const x A).div hden hne
    exact hdiv.congr_deriv (by ring)
  refine ⟨hAnti, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    refine ⟨hDerivGl x, ?_⟩
    have hnum : -A * Real.exp x < 0 := by nlinarith [Real.exp_pos x]
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (by linarith [Real.exp_pos x]))
  · intro i f a
    have hiff1 : freeEnergyDiff β H s i f < freeEnergyDiff β H s i a ↔
        glauberRate A β H s i a < glauberRate A β H s i f := hAnti.lt_iff_gt.symm
    have hiff2 : freeEnergyDiff β H s i f < freeEnergyDiff β H s i a ↔
        boltzmannProb β H s a < boltzmannProb β H s f := by
      have hpa : 0 < boltzmannProb β H s a := boltzmannProb_pos β H s a
      rw [← one_lt_div hpa, hProbRatio i f a, Real.one_lt_exp_iff, sub_pos]
    refine ⟨hiff1, hiff2, fun hif hia => ?_⟩
    have hRi : 0 < exitRate adj A β H s i := by
      unfold exitRate
      exact Finset.sum_pos (fun j _ => glauberLogistic_pos hA _)
        ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, hif⟩⟩
    unfold jumpProb
    simp only [hif, hia, ↓reduceIte]
    rw [div_lt_div_iff_of_pos_right hRi]
    exact hiff1
  · intro i f a hlt
    rw [hRateRatio i f a, hProbRatio i f a]
    set u := freeEnergyDiff β H s i f
    set v := freeEnergyDiff β H s i a
    have heu : 0 < Real.exp u := Real.exp_pos u
    have hev : 0 < Real.exp v := Real.exp_pos v
    have heuv : Real.exp u < Real.exp v := Real.exp_lt_exp.mpr hlt
    have hdu : 0 < 1 + Real.exp u := by linarith
    constructor
    · rw [one_lt_div hdu]
      linarith
    · rw [Real.exp_sub, div_lt_div_iff₀ hdu heu]
      nlinarith
  · intro i f a _ hva
    rw [hRateRatio i f a]
    set u := freeEnergyDiff β H s i f
    set v := freeEnergyDiff β H s i a
    have heu : 0 < Real.exp u := Real.exp_pos u
    have hev : Real.exp v ≤ 1 := Real.exp_le_one_iff.mpr hva
    have hnum_pos : 0 < 1 + Real.exp v := by linarith [Real.exp_pos v]
    have hlt1 : (1 + Real.exp v) / (1 + Real.exp u) < 1 + Real.exp v :=
      div_lt_self hnum_pos (by linarith)
    exact ⟨hlt1, by linarith⟩
  · intro ΔH ΔS b
    have hlin : HasDerivAt (fun beta => beta * ΔH - ΔS) ΔH b := by
      have h := ((hasDerivAt_id' b).mul_const ΔH).sub (hasDerivAt_const b ΔS)
      exact h.congr_deriv (by ring)
    have hcomp := (hDerivGl (b * ΔH - ΔS)).comp b hlin
    have hden_pos : 0 < (1 + Real.exp (b * ΔH - ΔS)) ^ 2 :=
      sq_pos_of_pos (by linarith [Real.exp_pos (b * ΔH - ΔS)])
    refine ⟨hcomp.congr_deriv (by ring), ?_, ?_⟩
    · intro hpos
      have hnum : -A * ΔH * Real.exp (b * ΔH - ΔS) < 0 := by
        have := mul_pos (mul_pos hA hpos) (Real.exp_pos (b * ΔH - ΔS))
        linarith
      exact div_neg_of_neg_of_pos hnum hden_pos
    · intro hneg
      have hnum : 0 < -A * ΔH * Real.exp (b * ΔH - ΔS) := by
        have := mul_pos (mul_pos hA (neg_pos.mpr hneg)) (Real.exp_pos (b * ΔH - ΔS))
        linarith
      exact div_pos hnum hden_pos

/-- **Theorem 7 (Topological Motif Identities & Amyloid Fibril Hamiltonian Landscape)**:
    Establishes exact finite-graph combinatorial identities among the Eq. (1) topological motifs
    and closed-form energy-gap criteria distinguishing canonical amyloid fibril and defect classes:
    1. For ANY finite aggregation graph `g : AggregationGraph n`:
       - `t_{ESP0}(g) + t_{ESP1}(g) ≤ t_e(g)`, and if `g` is triangle-free then
         `t_{ESP0}(g) = t_e(g)` and `t_{ESP1}(g) = 0` (exact collinearity of `t_{ESP0}` and `t_e`
         on 1-ribbons, 2-ribbons, and all acyclic aggregates).
       - `t_{NSP1}(g) + 2 t_{NSP2}(g) + t_{ESP1}(g) ≤ t_{2s}(g)` (via `∑ c(u,v) = t_{2s}(g)`).
       - Cauchy-Schwarz 2-star lower bound `2 (t_e(g))^2 ≤ n * (t_{2s}(g) + t_e(g))`.
    2. **Exact Tree Branching-Defect Decomposition**: for any connected tree (`2 ≤ n`,
       `edgeCount g = n - 1`, `∀ u, 1 ≤ degree g u`),
       `t_{2s}(g) = (n - 2) + ∑ u, (deg u - 1)(deg u - 2)/2 ≥ n - 2`,
       with exact equality `t_{2s}(g) = n - 2` iff `∀ u, deg u ≤ 2` (unbranched 1-ribbon `P_n`).
    3. Exact Eq. (1) motif counts directly verified on concrete 4-monomer `AggregationGraph 4`
       instances: 1-ribbon `path4Graph`, branched defect `star4Graph`, 2-ribbon cell `cycle4Graph`,
       3-prism subunit `triIso4Graph`, and amorphous clump `complete4Graph`.
    4. Exact Eq. (1) Hamiltonian energy gaps:
       - `H(K_{1,n-1}) - H(P_n) = (φ_{2s} + φ_{NSP1}) * (n - 2)(n - 3) / 2` (for `n ≥ 4`, linear
         1-ribbon strictly beats equally-bonded branched star iff `φ_{2s} + φ_{NSP1} > 0`).
       - `H(C_4) - H(P_4) = (φ_e + k_B T) + 2 φ_{2s} - 2 φ_{NSP1} + 2 φ_{NSP2} + φ_{ESP0}`.
       - `H(K_3 ⊔ K_1) - H(P_4) = φ_{2s} - 2 φ_{NSP1} - 3 φ_{ESP0} + 3 φ_{ESP1}`.
       - `H(K_4) - H(P_4) = 3(φ_e + k_B T) + 10 φ_{2s} - 2 φ_{NSP1} - 3 φ_{ESP0}`. -/
theorem solution_topological_motif_identities_and_fibril_landscape :
    (∀ {n : ℕ} (g : AggregationGraph n),
      espCount g 0 + espCount g 1 ≤ edgeCount g ∧
      (isTriangleFree g → espCount g 0 = edgeCount g ∧ espCount g 1 = 0) ∧
      nspCount g 1 + 2 * nspCount g 2 + espCount g 1 ≤ twoStarCount g ∧
      2 * (edgeCount g) ^ 2 ≤ n * (twoStarCount g + edgeCount g)) ∧
    (∀ {n : ℕ} (g : AggregationGraph n), 2 ≤ n → edgeCount g = n - 1 →
      (∀ u : Fin n, 1 ≤ degree g u) →
      twoStarCount g = (n - 2) + ∑ u : Fin n, (degree g u - 1) * (degree g u - 2) / 2 ∧
      n - 2 ≤ twoStarCount g ∧
      (twoStarCount g = n - 2 ↔ ∀ u : Fin n, degree g u ≤ 2)) ∧
    (edgeCount path4Graph = 3 ∧ twoStarCount path4Graph = 2 ∧
      nspCount path4Graph 1 = 2 ∧ nspCount path4Graph 2 = 0 ∧
      espCount path4Graph 0 = 3 ∧ espCount path4Graph 1 = 0 ∧
     edgeCount star4Graph = 3 ∧ twoStarCount star4Graph = 3 ∧
      nspCount star4Graph 1 = 3 ∧ espCount star4Graph 0 = 3 ∧
     edgeCount cycle4Graph = 4 ∧ twoStarCount cycle4Graph = 4 ∧
      nspCount cycle4Graph 1 = 0 ∧ nspCount cycle4Graph 2 = 2 ∧
      espCount cycle4Graph 0 = 4 ∧
     edgeCount triIso4Graph = 3 ∧ twoStarCount triIso4Graph = 3 ∧
      espCount triIso4Graph 0 = 0 ∧ espCount triIso4Graph 1 = 3 ∧
     edgeCount complete4Graph = 6 ∧ twoStarCount complete4Graph = 12 ∧
      espCount complete4Graph 0 = 0 ∧ espCount complete4Graph 1 = 0) ∧
    (∀ (φ : Fin 9 → ℝ) (kBT : ℝ) (n : ℕ),
      networkHamiltonian φ kBT (starMotifVec n) - networkHamiltonian φ kBT (pathMotifVec n) =
        (φ idxTwoStar + φ idxNSP1) * (((n : ℝ) - 2) * ((n : ℝ) - 3) / 2) ∧
      (4 ≤ n →
        (networkHamiltonian φ kBT (pathMotifVec n) < networkHamiltonian φ kBT (starMotifVec n) ↔
          0 < φ idxTwoStar + φ idxNSP1))) ∧
    (∀ (φ : Fin 9 → ℝ) (kBT : ℝ),
      networkHamiltonian φ kBT cycle4MotifVec - networkHamiltonian φ kBT (pathMotifVec 4) =
        (φ idxEdge + kBT) + 2 * φ idxTwoStar - 2 * φ idxNSP1 + 2 * φ idxNSP2 + φ idxESP0 ∧
      networkHamiltonian φ kBT triIso4MotifVec - networkHamiltonian φ kBT (pathMotifVec 4) =
        φ idxTwoStar - 2 * φ idxNSP1 - 3 * φ idxESP0 + 3 * φ idxESP1 ∧
      networkHamiltonian φ kBT complete4MotifVec - networkHamiltonian φ kBT (pathMotifVec 4) =
        3 * (φ idxEdge + kBT) + 10 * φ idxTwoStar - 2 * φ idxNSP1 - 3 * φ idxESP0) := by
  refine ⟨?_, ?_, by decide, ?_, ?_⟩
  · intro n g
    -- 1. ESP0 + ESP1 <= edgeCount
    have hEspLe : espCount g 0 + espCount g 1 ≤ edgeCount g := by
      unfold espCount edgeCount
      set S0 := (orderedPairs n).filter (fun p => g.adj p.1 p.2 = true ∧ commonNeighbors g p.1 p.2 = 0)
      set S1 := (orderedPairs n).filter (fun p => g.adj p.1 p.2 = true ∧ commonNeighbors g p.1 p.2 = 1)
      have hdisj : Disjoint S0 S1 := by
        rw [Finset.disjoint_left]
        intro p h0 h1
        simp only [S0, S1, Finset.mem_filter] at h0 h1
        omega
      have hsub : S0 ∪ S1 ⊆ (orderedPairs n).filter (fun p => g.adj p.1 p.2 = true) := by
        intro p hp
        simp only [S0, S1, Finset.mem_union, Finset.mem_filter] at hp ⊢
        rcases hp with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> exact ⟨h1, h2⟩
      calc S0.card + S1.card = (S0 ∪ S1).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ ((orderedPairs n).filter (fun p => g.adj p.1 p.2 = true)).card := Finset.card_le_card hsub
    -- 2. Triangle-free collinearity
    have hTriFree : isTriangleFree g → espCount g 0 = edgeCount g ∧ espCount g 1 = 0 := by
      intro htf
      have hcn0 : ∀ p : Fin n × Fin n, g.adj p.1 p.2 = true → commonNeighbors g p.1 p.2 = 0 :=
        fun p hadj => by
        unfold commonNeighbors
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w _ hboth
        have hfalse := htf p.1 p.2 w hadj hboth.1
        rw [hboth.2] at hfalse
        cases hfalse
      constructor
      · unfold espCount edgeCount
        congr 1
        ext p
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hp, hadj, _⟩; exact ⟨hp, hadj⟩
        · rintro ⟨hp, hadj⟩; exact ⟨hp, hadj, hcn0 p hadj⟩
      · unfold espCount
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p _ hcond
        have hc := hcn0 p hcond.1
        omega
    -- 3. NSP1 + 2*NSP2 + ESP1 <= twoStarCount
    have hSharedLe : nspCount g 1 + 2 * nspCount g 2 + espCount g 1 ≤ twoStarCount g := by
      rw [twoStarCount_eq_sum_commonNeighbors g]
      set A1 := (orderedPairs n).filter (fun p => g.adj p.1 p.2 = false ∧ commonNeighbors g p.1 p.2 = 1)
      set A2 := (orderedPairs n).filter (fun p => g.adj p.1 p.2 = false ∧ commonNeighbors g p.1 p.2 = 2)
      set B1 := (orderedPairs n).filter (fun p => g.adj p.1 p.2 = true ∧ commonNeighbors g p.1 p.2 = 1)
      have hd12 : Disjoint A1 A2 := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [A1, A2, Finset.mem_filter] at h1 h2; omega
      have hd1b : Disjoint A1 B1 := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [A1, B1, Finset.mem_filter] at h1 h2
        rw [h1.2.1] at h2; exact Bool.false_ne_true h2.2.1
      have hd2b : Disjoint A2 B1 := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [A2, B1, Finset.mem_filter] at h1 h2
        rw [h1.2.1] at h2; exact Bool.false_ne_true h2.2.1
      have hsub : A1 ∪ A2 ∪ B1 ⊆ orderedPairs n := by
        intro p hp
        simp only [A1, A2, B1, Finset.mem_union, Finset.mem_filter] at hp
        rcases hp with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h
      have hsumA1 : ∑ p ∈ A1, commonNeighbors g p.1 p.2 = A1.card := by
        calc ∑ p ∈ A1, commonNeighbors g p.1 p.2 = ∑ _ ∈ A1, (1 : ℕ) :=
              Finset.sum_congr rfl (fun p hp => (Finset.mem_filter.mp hp).2.2)
          _ = A1.card := by simp
      have hsumA2 : ∑ p ∈ A2, commonNeighbors g p.1 p.2 = 2 * A2.card := by
        calc ∑ p ∈ A2, commonNeighbors g p.1 p.2 = ∑ _ ∈ A2, (2 : ℕ) :=
              Finset.sum_congr rfl (fun p hp => (Finset.mem_filter.mp hp).2.2)
          _ = 2 * A2.card := by simp [mul_comm]
      have hsumB1 : ∑ p ∈ B1, commonNeighbors g p.1 p.2 = B1.card := by
        calc ∑ p ∈ B1, commonNeighbors g p.1 p.2 = ∑ _ ∈ B1, (1 : ℕ) :=
              Finset.sum_congr rfl (fun p hp => (Finset.mem_filter.mp hp).2.2)
          _ = B1.card := by simp
      have hle := Finset.sum_le_sum_of_subset hsub (f := fun p => commonNeighbors g p.1 p.2)
      rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd1b, hd2b⟩),
        Finset.sum_union hd12, hsumA1, hsumA2, hsumB1] at hle
      exact hle
    -- 4. Cauchy-Schwarz 2-star lower bound
    have hCS : 2 * (edgeCount g) ^ 2 ≤ n * (twoStarCount g + edgeCount g) := by
      by_cases hn0 : n = 0
      · subst hn0
        have he0 : edgeCount g = 0 := by
          unfold edgeCount orderedPairs
          simp
        rw [he0]
        simp
      · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
        have hsum_deg : ∑ u : Fin n, (degree g u : ℝ) = 2 * (edgeCount g : ℝ) := by
          exact_mod_cast handshaking_eq g
        have hsum_sq : ∑ u : Fin n, (degree g u : ℝ) ^ 2 =
            2 * (twoStarCount g : ℝ) + 2 * (edgeCount g : ℝ) := by
          have hnat : ∑ u : Fin n, (degree g u) ^ 2 = 2 * twoStarCount g + 2 * edgeCount g := by
            rw [← handshaking_eq g]
            unfold twoStarCount
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun u _ => ?_)
            rw [two_mul_choose2 (degree g u)]
            cases hdu : degree g u with
            | zero => simp
            | succ k => simp [sq]; ring
          exact_mod_cast hnat
        have hsq_nonneg : (0 : ℝ) ≤
            ∑ u : Fin n, ((n : ℝ) * (degree g u : ℝ) - 2 * (edgeCount g : ℝ)) ^ 2 :=
          Finset.sum_nonneg (fun _ _ => sq_nonneg _)
        have hexpand :
            ∑ u : Fin n, ((n : ℝ) * (degree g u : ℝ) - 2 * (edgeCount g : ℝ)) ^ 2 =
              (n : ℝ) ^ 2 * (∑ u : Fin n, (degree g u : ℝ) ^ 2) -
              4 * (n : ℝ) * (edgeCount g : ℝ) * (∑ u : Fin n, (degree g u : ℝ)) +
              (n : ℝ) * (4 * (edgeCount g : ℝ) ^ 2) := by
          have hterm : ∀ u : Fin n,
              ((n : ℝ) * (degree g u : ℝ) - 2 * (edgeCount g : ℝ)) ^ 2 =
                (n : ℝ) ^ 2 * (degree g u : ℝ) ^ 2 -
                (4 * (n : ℝ) * (edgeCount g : ℝ)) * (degree g u : ℝ) +
                4 * (edgeCount g : ℝ) ^ 2 := fun u => by ring
          simp_rw [hterm]
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          simp [Finset.card_univ, Fintype.card_fin]
        rw [hexpand, hsum_deg, hsum_sq] at hsq_nonneg
        have hreal : (2 * (edgeCount g) ^ 2 : ℝ) ≤ (n * (twoStarCount g + edgeCount g) : ℝ) := by
          nlinarith
        exact_mod_cast hreal
    exact ⟨hEspLe, hTriFree, hSharedLe, hCS⟩
  · intro n g hn hedge hdeg1
    have hstep : ∀ d : ℕ, 1 ≤ d → d * (d - 1) / 2 = (d - 1) + (d - 1) * (d - 2) / 2 := by
      intro d hd
      have h1 := two_mul_choose2 d
      have h2 := two_mul_choose2 (d - 1)
      have halg : d * (d - 1) = 2 * (d - 1) + (d - 1) * (d - 2) := by
        cases d with
        | zero => omega
        | succ k =>
          cases k with
          | zero => simp
          | succ m =>
            simp only [Nat.add_sub_cancel]
            have hsub2 : m + 1 + 1 - 2 = m := by omega
            rw [hsub2]
            ring
      omega
    have hsum_pred : ∑ u : Fin n, (degree g u - 1) = n - 2 := by
      have h1 : (∑ u : Fin n, (degree g u - 1)) + n = ∑ u : Fin n, degree g u := by
        have : ∑ u : Fin n, ((degree g u - 1) + 1) = ∑ u : Fin n, degree g u :=
          Finset.sum_congr rfl (fun u _ => Nat.sub_add_cancel (hdeg1 u))
        rw [Finset.sum_add_distrib] at this
        simpa [Finset.card_univ, Fintype.card_fin] using this
      rw [handshaking_eq g, hedge] at h1
      omega
    have hdecomp : twoStarCount g =
        (n - 2) + ∑ u : Fin n, (degree g u - 1) * (degree g u - 2) / 2 := by
      unfold twoStarCount
      have hrw : ∑ u : Fin n, degree g u * (degree g u - 1) / 2 =
          ∑ u : Fin n, ((degree g u - 1) + (degree g u - 1) * (degree g u - 2) / 2) :=
        Finset.sum_congr rfl (fun u _ => hstep (degree g u) (hdeg1 u))
      rw [hrw, Finset.sum_add_distrib, hsum_pred]
    refine ⟨hdecomp, by omega, ?_⟩
    rw [hdecomp]
    constructor
    · intro heq u
      have hzero : ∑ v : Fin n, (degree g v - 1) * (degree g v - 2) / 2 = 0 := by omega
      have hu0 := (Finset.sum_eq_zero_iff.mp hzero) u (Finset.mem_univ u)
      have h2 := two_mul_choose2 (degree g u - 1)
      have hsub : degree g u - 1 - 1 = degree g u - 2 := by omega
      rw [hsub] at h2
      have hprod0 : (degree g u - 1) * (degree g u - 2) = 0 := by omega
      rcases mul_eq_zero.mp hprod0 with h1 | h2 <;> omega
    · intro hle2
      have hzero : ∑ u : Fin n, (degree g u - 1) * (degree g u - 2) / 2 = 0 := by
        refine Finset.sum_eq_zero (fun u _ => ?_)
        have h := hle2 u
        have hsub : degree g u - 2 = 0 := by omega
        simp [hsub]
      rw [hzero, add_zero]
  · intro φ kBT n
    have hgap : networkHamiltonian φ kBT (starMotifVec n) -
        networkHamiltonian φ kBT (pathMotifVec n) =
        (φ idxTwoStar + φ idxNSP1) * (((n : ℝ) - 2) * ((n : ℝ) - 3) / 2) := by
      unfold networkHamiltonian starMotifVec pathMotifVec mkMotifVec
      norm_num
      ring
    refine ⟨hgap, fun hn4 => ?_⟩
    have hfac : 0 < ((n : ℝ) - 2) * ((n : ℝ) - 3) / 2 := by
      have hn : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      nlinarith
    constructor
    · intro hlt
      have hpos : 0 < (φ idxTwoStar + φ idxNSP1) * (((n : ℝ) - 2) * ((n : ℝ) - 3) / 2) := by
        linarith
      exact pos_of_mul_pos_left hpos (le_of_lt hfac)
    · intro hpos
      have hmul : 0 < (φ idxTwoStar + φ idxNSP1) * (((n : ℝ) - 2) * ((n : ℝ) - 3) / 2) :=
        mul_pos hpos hfac
      linarith
  · intro φ kBT
    refine ⟨?_, ?_, ?_⟩
    · unfold networkHamiltonian cycle4MotifVec pathMotifVec mkMotifVec
      norm_num
      ring
    · unfold networkHamiltonian triIso4MotifVec pathMotifVec mkMotifVec
      norm_num
      ring
    · unfold networkHamiltonian complete4MotifVec pathMotifVec mkMotifVec
      norm_num
      ring

end

end BioProblems.AmyloidFibrilNetworkHamiltonian
