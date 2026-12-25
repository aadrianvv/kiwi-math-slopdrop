import KiwiLean.S0047.EnlargedTwistedCutFamily
import KiwiLean.S0047.EnlargedTwistedMiddle
import KiwiLean.S0047.EnlargedTwistedSlimUpper
/-! In the even-index edge chamber, the first two members of the top band
are adjacent and the last two are separate rectangular factors. Their
six genuine colour slots have output height at most six. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns ShortTail Shape Contraction IntervalPacket Finset
open scoped BigOperators

theorem edge_real_top {w D m b s:ℕ} (hm:22≤m) (sp:0<s) (room:m+b-1+s≤D)
    (V:ℕ→Fin w→ℕ) (bits:∀c i,V c i≤1) (A:(∑j,V 0 j)=m+b-1) (B:(∑j,V 1 j)=m+b-1+s)
    (cols:Counts V 2 (Demand.middle (m-4) 2)):
    Within D (m-4) (m+b-1+s) (cutTop 4 m b s) (layout (blockLoad V 0 6)):=by
  let e:=m+b-1
  let k:=m-4
  let low:=blockLoad V 2 4
  let high:=fun j=>V 0 j+V 1 j
  let L:=joint low high
  have K:Within D k (k+2) (middleSource (columnShape []) k 2) (inn L):=by
    rw [show inn L=layout low from joint_left ..]
    exact standalone_middle (D:=D) (by dsimp only [k];omega) V bits 2 2 (by decide)
      (by dsimp only [k];omega) cols
  have T:Within D (e-1) (e+s) (ShortColumns.shape e s).transpose (wt L):=by
    rw [show wt L=layout high from joint_right ..]
    exact (top_pair_two_rows (D:=D) (e:=e) (by dsimp only [e];omega) sp room (V 0) (V 1) (bits 0) (bits 1) A B).2
  have Z:=band_join (by dsimp only [k,e];omega:k+2≤e-1) (by dsimp only [k,e];omega:k≤e-1)
    (by dsimp only [k,e];omega:k+2≤e+s) L (hAdd_bounded K.choose_spec.2.choose T.choose_spec.2.choose) K T
  have E:out L=layout (blockLoad V 0 6):=by
    rw [show out L=layout (fun j=>low j+high j) from joint_out ..]
    apply congrArg layout;funext j
    rw [show 6=2+4 by decide,block_append]
    simp only [low,high,blockLoad,sum_range_succ,sum_range_zero,Nat.zero_add,Nat.add_zero]
    omega
  rw [E] at Z
  exact Z
#print axioms edge_real_top
end
end KiwiLean.S0047.ColumnLR
