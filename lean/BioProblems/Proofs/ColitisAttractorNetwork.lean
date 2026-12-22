import BioProblems.Statements.ColitisAttractorNetwork

noncomputable section
namespace BioProblems.Proofs.ColitisAttractorNetwork
open BioProblems.Statements.ColitisAttractorNetwork

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem solution_transition : ∀ f h k j o s : Bool,
    step (pack f h k j o s) = pack f k (h != f) (!o) s j := by decide
theorem solution_no_fixed (x : Cell) : step x ≠ x := by
  intro h
  have h1 : (!x.socs)=x.jak := congrArg Cell.jak h
  have h2 : x.stat=x.socs := congrArg Cell.socs h
  have h3 : x.jak=x.stat := congrArg Cell.stat h
  rw [h3,h2] at h1
  cases x.socs <;> simp_all
theorem solution_negative_loop : ∀ j o s : Bool,
    ringStep (ringStep (ringStep (j,o,s))) = (!j,!o,!s) := by decide
theorem solution_two_or_six : ∀ j o s : Bool,
    (ringStep (ringStep (j,o,s)) = (j,o,s) ↔ o=j ∧ s=(!j)) := by decide
theorem solution_period_counts : (2+2+2+2+2+2:ℕ)=12 ∧ (12:ℕ)≠28 ∧
    2*1+2*1+2*2+2*2=12 ∧ 3*2+3*6+2*4+2*12+2+6=64 := by norm_num
theorem solution_feedback (f h k : Bool) :
    (pack f h k false false false).prol =
    (if f then h else !k && !h) := by rfl
theorem solution_tnf (x : Cell) (hf : x.ifng=true) (hl : x.il=false) :
    (step x).mac=true := by simp [step,hf,hl]
theorem solution_constant_ifng : ∀ c f l : Bool,
    let update := fun z : Bool × Bool × Bool => (z.2.1 && !z.2.2,z.1,!z.2.1)
    let x := update (update (update (update (update (update (c,f,l))))))
    update x=x := by decide
theorem solution_two_step {x : Cell} (hs : x.tnfr=false) :
    (step (step x)).p53=true → x.p53=true := by
  simp [step,hs]
  grind
theorem solution_on_case {x : Cell} (ht : x.jnk=true) (ha : x.akt=true)
    (hg : x.gsk=false) :
    (step x).p53=(!x.mdm) ∧ (step x).mdm=x.p53 := by simp [step,ht,ha,hg]
theorem solution_injective {f h k j o s f' h' k' j' o' s' : Bool}
    (eq : pack f h k j o s=pack f' h' k' j' o' s') :
    f=f' ∧ h=h' ∧ k=k' ∧ j=j' ∧ o=o' ∧ s=s' := by
  have next := congrArg step eq
  rw [solution_transition,solution_transition] at next
  exact ⟨congrArg Cell.ifng eq,congrArg Cell.p53 eq,congrArg Cell.p53 next,
         congrArg Cell.jak eq,congrArg Cell.socs eq,congrArg Cell.stat eq⟩
theorem solution_forced_on (h k : Bool) :
    (k, h != true) ≠ (h,k) ∧ ((h != true),(k != true)) ≠ (h,k) := by
  cases h <;> cases k <;> decide
theorem solution_forced_off : ∀ h k : Bool,
    ((k,h != false)=(h,k) ↔ h=k) := by decide
def phaseSize (f h k j o s : Bool) : ℕ :=
  Nat.lcm (if f then 4 else if h=k then 1 else 2)
    (if o=j ∧ s=(!j) then 2 else 6)
def binSum (g : Bool → ℕ) : ℕ := g false+g true
def weightedCount (fate : ℕ) : ℕ :=
  binSum fun f => binSum fun h => binSum fun k => binSum fun j =>
    binSum fun o => binSum fun s =>
      if (if f then 1 else if h=false ∧ k=false then 2 else 0) = fate
      then 12 / phaseSize f h k j o s else 0
set_option maxHeartbeats 1000000 in
theorem solution_census : weightedCount 0=72 ∧ weightedCount 1=48 ∧ weightedCount 2=24 ∧
    (weightedCount 0+weightedCount 1+weightedCount 2)/12=12 ∧
    (weightedCount 0+weightedCount 1+weightedCount 2)/12≠28 := by decide

theorem solution_backward_propagation (h : ℕ → Bool) (n : ℕ)
    (fall : ∀ i, h (i+2)=true → h i=true) (per : ∀ i, h (i+(n+1))=h i) :
    ∀ i, h (i+2)=h i := by
  have chain : ∀ j i, h (i+2*j)=true → h i=true := by
    intro j
    induction j with
    | zero => intro i; simp
    | succ j ih =>
      intro i hj
      apply ih i
      apply fall
      rwa [show i+2*j+2=i+2*(j+1) by omega]
  intro i
  have rev : h i=true → h (i+2)=true := by
    intro hi
    apply chain n
    rw [show i+2+2*n=i+(n+1)+(n+1) by omega,per,per,hi]
  exact Bool.eq_iff_iff.mpr ⟨fall i, rev⟩

end BioProblems.Proofs.ColitisAttractorNetwork
