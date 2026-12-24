import KiwiLean.R412.SearchTapeCapsCommon
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Bump.Exact
variable {X I E L:Type} {N m:ℕ} {n:E→ℕ}
theorem sized_strip_bills [DecidableEq X] (p:FacePage X I E N m n)
    (T:Tables X I L E N m n) (r:E→ℕ×ℕ) (M:ℕ) (y:TapeRow m) (ok:y.ok) (H:p.Reads T y)
    (w k deg ids rank v:ℕ) (size:p.source.length=v) (C:p.RawCaps y w k) (R:∀e,n e≤deg ∧ (r e).2≤rank)
    (S:∀e,(p.labels e).length ≤ ids) (j:Fin (N+1)) (e:E) (u:Bool) (x z:X):
    let U:=(deg+ids+v+m+M+w+k+2)^stripExponent
    (⟨w,faceProbeFee m k⟩:QueryCap).Holds (p.rawDistance y j e x z) ∧
    (allStripCap U rank).Holds (p.paidPart r M y j e u x) ∧
    (allStripCap U rank).Holds (p.paidMetric r M y j e x z):=by
  subst v
  exact uniform_strip_bills p T r M y ok H w k deg ids rank C R S j e u x z

end KiwiLean.R412.BitWork
