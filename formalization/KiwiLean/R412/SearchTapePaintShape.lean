import KiwiLean.R412.SearchTapeGuardedPaint
import KiwiLean.R412.SearchTapeSplitDimensions
/-! All fresh colour maps in the terminal verifier are bounded by the
actual successful sampled batch, including names and region flags for
every stored row. No bound on a fabricated callback is used. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open PrivateGrid
variable {X:Type} {l M t:ℕ}
theorem checkedPaint_shape (hm:0<M) (xs:List X) (root:X) (eq:X→X→Bool×ℕ) (tag:Fin M×X→Fin M×X→Bool×ℕ)
    (coins:Fin (l+4)→Fin t→Fin M→X→Word×ℕ) (d:X→X→Fraction×ℕ)
    (rows:List (Fin (l+4)×SplitRows X M)) (live:(checkedPaint hm xs root eq tag coins d).1=some (some rows)):
    rows.length=l+4 ∧ ∀p∈rows,p.2.names.length≤M*xs.length ∧ p.2.pads.length≤xs.length:=by
  let f:=paintBatch hm xs root eq tag coins d
  let v:=metricWords xs d
  let r:=storedPaint hm xs root eq tag coins d
  have H:r.1=some rows:=by
    by_cases ok:v.1=true
    · change (if v.1 then (r.1.map some,v.2+r.2+4) else (some none,v.2+3)).1=some (some rows) at live
      rw [ite_eq_left ok] at live
      obtain ⟨p,hp,e⟩:=Option.map_eq_some_iff.mp live
      exact hp.trans e
    unfold checkedPaint at live;rw [ite_eq_right ok] at live;simp at live
  have E:=collectPages_present f (List.finRange (l+4)) rows H
  refine ⟨by simpa only [List.length_map,List.length_finRange] using congrArg List.length E.1,?_⟩
  intro p hp
  exact firstBatch_dim hm xs root eq tag (resolutionTape p.1) (coins p.1) d p.2 (E.2 p hp)
#print axioms checkedPaint_shape
end KiwiLean.R412.BitWork
