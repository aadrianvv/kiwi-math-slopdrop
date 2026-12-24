import KiwiLean.R007.MarkedDyadicPath
import Mathlib.Data.Nat.Log
/-! An arbitrary terminal window needs no separate path CLT. Add
fictitious independent geometric letters only beyond its upper end,
couple one dyadic block of less than twice the window length, then
retain the true physical marginals of the original window and of the
entire externally marked white-noise experiment. The same envelope
controls all intermediate prefixes, for every even p≥96. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open MeasureTheory ProbabilityTheory Filter Real Finset KiwiLean.R007.BlockFourier KiwiLean.R033
open scoped ENNReal MeasureTheory ProbabilityTheory
def windowLevel (n:ℕ):ℕ:=Nat.log 2 n+1
theorem padded_shape {n:ℕ}(hn:0<n):
    n≤fullLength (windowLevel n) ∧ fullLength (windowLevel n)≤2*n:=by
  constructor
  · exact (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le
  · change 2^(Nat.log 2 n+1)≤2*n
    rw [pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hn.ne')
def windowScale (n:ℕ)(h:ℕ→ℝ)(j:ℕ):ℝ:=if j<n then h j else 1
theorem scale_pos {n:ℕ}{h:ℕ→ℝ}(hp:∀i,0<h i)(i:ℕ):0<windowScale n h i:=by
  unfold windowScale;split;exact hp i;norm_num
theorem scale_cap {n:ℕ}{h:ℕ→ℝ}(cap:∀i<n,h i≤1)(i:ℕ):windowScale n h i≤1:=by
  unfold windowScale;split
  next hi=>exact cap i hi
  next=>exact le_rfl


theorem true_kept_geom {n d:ℕ}(hn:n≤d)(h:ℕ→ℝ)(hp:∀i,0<h i):
    let H:=windowScale n h;let P0:=fun i=>scale_pos hp i
    MeasurePreserving (keepPrefix (E:=ℕ) hn) (blockLaw (fun i:Fin d=>expSuccess (H i.val) (P0 i.val)))
       (blockLaw (fun i:Fin n=>expSuccess (h i.val) (hp i.val))):=by
  intro H P0
  let μ:=fun i:Fin d=>geometricMeasure (expSuccess (H i.val) (P0 i.val))
  let ν:=fun i:Fin n=>geometricMeasure (expSuccess (h i.val) (hp i.val))
  have E:(fun i:Fin n=>μ (i.castLE hn))=ν:=by
    funext i;dsimp only [μ,ν,Fin.val_castLE]
    congr 1;apply Subtype.ext;change 1-exp (-(H i.val))=1-exp (-(h i.val))
    rw [show H i.val=h i.val from ite_eq_left i.isLt]
  change MeasurePreserving _ (Measure.pi μ) (Measure.pi ν)
  rw [←E];exact keep_prefix_law hn μ

theorem true_kept_normal {n d:ℕ}(hn:n≤d)(h:ℕ→ℝ)(hp:∀i,0<h i):
    let H:=windowScale n h;let P0:=fun i=>scale_pos hp i
    MeasurePreserving (keepPrefix (E:=ℝ) hn)
     (normalCells (fun i=>letterVariance (expSuccess (H i) (P0 i)) (H i)) d)
     (normalCells (fun i=>letterVariance (expSuccess (h i) (hp i)) (h i)) n):=by
  intro H P0
  let μ:=fun i:Fin d=>gaussianReal 0 (letterVariance (expSuccess (H i.val) (P0 i.val)) (H i.val))
  let ν:=fun i:Fin n=>gaussianReal 0 (letterVariance (expSuccess (h i.val) (hp i.val)) (h i.val))
  have E:(fun i:Fin n=>μ (i.castLE hn))=ν:=by
    funext i;dsimp only [μ,ν,Fin.val_castLE]
    have eq:expSuccess (H i.val) (P0 i.val)=expSuccess (h i.val) (hp i.val):=by
      apply Subtype.ext;change 1-exp (-(H i.val))=1-exp (-(h i.val));rw [show H i.val=h i.val from ite_eq_left i.isLt]
    rw [eq,show H i.val=h i.val from ite_eq_left i.isLt]
  change MeasurePreserving _ (Measure.pi μ) (Measure.pi ν)
  rw [←E];exact keep_prefix_law hn μ

theorem kept_prefix_error {n d:ℕ}(nd:n≤d)(h:ℕ→ℝ)(hp:∀i,0<h i)
    (x:Fin d→ℕ)(v:Fin d→ℝ)(t:ℕ)(ht:t≤n):
    pref (observedError h hp (keepPrefix nd x) (keepPrefix nd v)) t=
      pref (observedError (windowScale n h) (fun i=>scale_pos hp i) x v) t:=by
  apply sum_congr rfl
  intro i hi
  have a:i<n:=(mem_range.mp hi).trans_le ht
  have b:i<d:=a.trans_le nd
  have e:windowScale n h i=h i:=ite_eq_left a
  have F:(⟨i,a⟩:Fin n).castLE nd=⟨i,b⟩:=Fin.ext rfl
  simp only [observedError,dite_eq_left a,dite_eq_left b,keepPrefix,e,F]

#print axioms true_kept_geom
#print axioms kept_prefix_error
end KiwiLean.R007.BlockApprox
