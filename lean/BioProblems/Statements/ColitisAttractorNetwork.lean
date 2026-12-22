import Mathlib

/-! PMC4597205 · Fig. 3b, Boolean model and Supplementary Tables S5–S7
종양 촉진 조건에서 21개 이진 변수의 동기 갱신, 모든 초기 상태의 주기·유역 크기·증식 분류 및 다른 갱신법과 면역 환경의 효과를 구분한다. -/
noncomputable section
namespace BioProblems.Statements.ColitisAttractorNetwork

structure Cell where
  akt : Bool
  beta : Bool
  ctl : Bool
  cyclin : Bool
  gsk : Bool
  ifng : Bool
  ikk : Bool
  il : Bool
  jak : Bool
  jnk : Bool
  jun : Bool
  mac : Bool
  mdm : Bool
  nf : Bool
  p21 : Bool
  p53 : Bool
  pten : Bool
  socs : Bool
  stat : Bool
  tnfr : Bool
  prol : Bool
  deriving DecidableEq

def step (x : Cell) : Cell :=
  ⟨!x.pten, !(x.p53 && x.gsk), x.ifng && !x.il, (x.beta || x.stat || x.jun) && !x.gsk,
   !(x.tnfr || x.akt), x.ctl, x.akt || x.tnfr, !x.ifng, !x.socs, x.tnfr,
   x.jnk && !x.gsk, (x.ifng || x.nf) && !x.il, (x.p53 && x.akt) && !x.gsk,
   x.ikk, x.p53 && !x.gsk, (x.pten || x.jnk) && !x.mdm, x.p53 && !(x.nf || x.jun),
   x.stat, x.jak, x.mac, x.cyclin && !x.p21⟩

def pack (f h k j o s : Bool) : Cell :=
  ⟨f || !h, f || !(k && h), f, f || !h, !f && k, f, f || !k, !f, j, f, f, f,
   f && !k, f || !h, if f then !k else k && !h, h, !f && k, o, s, f,
   if f then h else !k && !h⟩

def ringStep (x : Bool × Bool × Bool) := (!x.2.1,x.2.2,x.1)
theorem nonvacuous : (pack true true false false false false).prol = true := by rfl

end BioProblems.Statements.ColitisAttractorNetwork
