import BioProblems.Statements.BloodMarrowModes
open BioProblems.Statements.BloodMarrowModes

/- Equations 1–3 and STAR Methods, explicit solutions and sensitivity equations for models 1–3.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC10690559.1/PMC10690559.1.xml -/
namespace BioProblems.Proofs.BloodMarrowModes
noncomputable section

theorem solution_identifiable (x y u v g h b c k l : ℝ)
    (hx : observed x g u b k) (hy : observed y h v b k)
    (hx' : observed x g u c l) (hy' : observed y h v c l)
    (hu : 0 < u) (det : x*v-y*u ≠ 0) : b=c ∧ k=l := by
  unfold observed at *
  have eq : (b-c)*(x*v-y*u)=0 := by
    linear_combination v*hx - u*hy - v*hx' + u*hy'
  have bc := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right det)
  subst c
  exact ⟨rfl,mul_right_cancel₀ hu.ne' (by linarith)⟩

theorem solution_exception (x u d b k : ℝ) (e : x=k*u) :
    observed x (-d*x) u b ((b-d)*k) := by
  unfold observed
  rw [e]
  ring

-- Distinct transfer rates, same fixed clearance, same two observables.
theorem solution_two_fits (B y : ℝ) :
    -B = 1*B-2*B ∧ -B/2=1*B-3*(B/2) ∧
    (1/2:ℝ)*(2*B-33*(2*y))=B-33*y ∧
    (2/3:ℝ)*(3*(B/2)-33*(3*y/2))=B-33*y := by
  refine ⟨by ring,by ring,by ring,by ring⟩

theorem solution_same_rate (m p B t g : ℝ) :
    g*m+g^2*B*t-g*(p+g*m*t+g^2*B*t^2/2) =
    g*(m+g*B*t)-g*(p+g*m*t+g^2*B*t^2/2) ∧
    ((0:ℝ)-33*1 ≠ 33*1-33*1) := by
  exact ⟨by ring,by norm_num⟩

theorem solution_sensitivity (a x t e : ℝ)
    (ha : 0 < a) (hx : 0 < x) (ht : 0 < t) (he : 0 < e) :
    a*x*(-t*e) = -(a*x*t*e) ∧ a*x*(-t*e) ≠ a*x*t*e := by
  exact ⟨by ring,by nlinarith [show 0 < a*x*t*e by positivity]⟩

-- At all coalescences the transformed equation has the same inverse.
theorem solution_resolvent (z d b c X M Y : ℝ) (hd : z+d ≠ 0)
    (hb : z+b ≠ 0) (hc : z+c ≠ 0) :
    let B := X/(z+d)
    let U := (M+d*B)/(z+b)
    let V := (Y+b*U)/(z+c)
    (z+d)*B = X ∧ (z+b)*U = M+d*B ∧ (z+c)*V = Y+b*U ∧
      (z+c)*(z+b)*(z+d)*V = Y*(z+b)*(z+d)+b*M*(z+d)+b*d*X := by
  dsimp
  refine ⟨mul_div_cancel₀ _ hd, mul_div_cancel₀ _ hb, mul_div_cancel₀ _ hc, ?_⟩
  field_simp
  ring

-- Differentiate each transformed balance BEFORE imposing any rate equalities.
theorem solution_tangent (z r X D F : ℝ) (h : 0 < z+r) (v : ℝ) :
    (z+r)*v+D*X=F ↔ v=(F-D*X)/(z+r) := by
  rw [eq_div_iff h.ne',mul_comm v]
  constructor <;> intro hh <;> linarith

theorem solution_initial_mismatch :
    let printed := fun t : ℝ => (1+(33:ℝ)^2*t^2/2)*Real.exp (-33*t)
    HasDerivAt printed (-33) 0 ∧ (-33:ℝ) ≠ 33*1-33*1 := by
  constructor
  swap
  · norm_num
  have deriv := ((((hasDerivAt_id' (0:ℝ)).pow 2 |>.const_mul (33^2 : ℝ)).div_const 2
    |>.const_add 1).mul ((hasDerivAt_id' (0:ℝ)).const_mul (-33)).exp)
  simpa [Pi.pow_apply, Pi.mul_def] using deriv


end
end BioProblems.Proofs.BloodMarrowModes
