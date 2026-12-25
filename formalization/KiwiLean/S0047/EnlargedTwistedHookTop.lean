import KiwiLean.S0047.EnlargedTwistedCutFamily
import KiwiLean.S0047.EnlargedTwistedMiddle
import KiwiLean.S0047.EnlargedTwistedSlimUpper
/-! An arbitrary even cut's physical upper band, assembled from the
adjacent staircase factors and two genuine unrestricted rectangular
factors. Only the common columnwise LR lift is used. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns ShortTail Shape Contraction IntervalPacket Finset
open scoped BigOperators

theorem hook_real_top {w D k m b s:ℕ} (hk:4≤k) (hm:2*k+2≤m) (sp:0<s) (room:m+b-1+s≤D)
    (V:ℕ→Fin w→ℕ) (bits:∀c i,V c i≤1) (A:(∑j,V 0 j)=m+b-1) (B:(∑j,V 1 j)=m+b-1+s)
    (cols:Counts V 2 (Demand.middle (m-k) (k-2))):
    Within D (m-k) (m+b-1+s) (cutTop k m b s)
      (layout (blockLoad V 0 (2+(Demand.middle (m-k) (k-2)).length))):=by
  let e:=m+b-1;let u:=m-k;let v:=k-2;let d:=(Demand.middle u v).length
  let low:=blockLoad V 2 d
  let high:=fun j=>V 0 j+V 1 j
  let L:=joint low high
  have K:Within D u (u+v) (middleSource (columnShape []) u v) (inn L):=by
    rw [show inn L=layout low from joint_left ..]
    exact standalone_middle (D:=D) (by dsimp only [u];omega) V bits v 2 (by dsimp only [v];omega)
      (by dsimp only [u,v];omega) cols
  have T:Within D (e-1) (e+s) (ShortColumns.shape e s).transpose (wt L):=by
    rw [show wt L=layout high from joint_right ..]
    exact (top_pair_two_rows (D:=D) (e:=e) (by dsimp only [e];omega) sp room (V 0) (V 1) (bits 0) (bits 1) A B).2
  have Z:=band_join (by dsimp only [u,v,e];omega:u+v≤e-1) (by dsimp only [u,e];omega:u≤e-1)
    (by dsimp only [u,v,e];omega:u+v≤e+s) L (hAdd_bounded K.choose_spec.2.choose T.choose_spec.2.choose) K T
  have E:out L=layout (blockLoad V 0 (2+d)):=by
    rw [show out L=layout (fun j=>low j+high j) from joint_out ..]
    apply congrArg layout;funext j;rw [block_append]
    change blockLoad V 2 d j+(V 0 j+V 1 j)=blockLoad V 0 2 j+blockLoad V 2 d j
    have H:blockLoad V 0 2 j=V 0 j+V 1 j:=by simp [blockLoad,sum_range_succ]
    omega
  rw [E] at Z
  exact Z
#print axioms hook_real_top
end
end KiwiLean.S0047.ColumnLR
