import KiwiLean.S0047.EnlargedTwistedCutFamily
import KiwiLean.S0047.EnlargedTwistedLayout
import KiwiLean.S0047.EnlargedTwistedSlimUpper
/-! Unrestricted three-block physical join specialized to a two-column top,
where the middle interval ends exactly at m−2. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns ShortTail Shape Contraction

theorem slim_join {w D m b s h u:ℕ} (hm:6≤m) (hs:1≤s)
    (room:(enlarged m b s (by omega) hs).colLen 0≤D)
    (x y z:Fin w→ℕ)
    (T:Within D (m+b-1-1) u (ShortColumns.shape (m+b-1) s).transpose (layout x))
    (M:Within D 2 (m-2) (middleSource (columnShape []) 2 (m-4)) (layout y))
    (p:Bool) (B:Masked (bottomLetters 2 D) (hAdd (staircase 2) (armShape b s)) (layout z) p)
    (small:(layout x).colLen 0<h) (large:h≤(layout z).colLen 0):
    Both (enlarged m b s (by omega) hs) (layout (fun j=>x j+y j+z j)).transpose:=by
  obtain ⟨col,cols,number,stop⟩:=k_ordered_columns (k:=2) (m:=m) (b:=b) (s:=s) (by decide) (by omega) hs
  have E:cutTop 2 m b s=(ShortColumns.shape (m+b-1) s).transpose:=by
    change hAdd (columnShape []) _=_
    apply eq_of_rows;intro i;simp [hAdd_row,columnShape_rowLen]
  rw [←E] at T
  obtain ⟨t,tm⟩:=T;obtain ⟨v,vm⟩:=M
  change Masked _ (cutMid 2 m) (layout y) v at vm
  change Masked _ (cutBottom 2 b s) (layout z) p at B
  exact twisted_layout (k:=2) (h:=h) (L:=2) (U:=m-2) col cols (enlarged_self_transpose ..)
      (hAdd_bounded tm.2.choose vm.2.choose) room stop number x y z small large t v p _ _ _ (by omega)
      (fun i hi=>(by omega:m-2≤m+b-1-1).trans_lt hi.1) (fun _ hi=>hi.2) (fun _ hi=>hi.1) (fun _ hi=>hi)
      tm vm B

#print axioms slim_join
end
end KiwiLean.S0047.ColumnLR
