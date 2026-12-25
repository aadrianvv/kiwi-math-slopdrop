import KiwiLean.S0047.EnlargedTwistedSlimReserve
import KiwiLean.S0047.EnlargedBoundaryBottom
import KiwiLean.S0047.EnlargedArmTransfer
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Contraction Shape

theorem thin_column_bottom_type {k D w r a b:ℕ} (hk:2≤k) (big:k≤D) (rpos:0<r) (rfit:r≤w)
    (boxes:a+b=(staircase k).card) (ap:0<a):
    a≤(layout (slimBottom (w:=w) a b r)).colLen 0 ∧
    ∃p,Masked (bottomLetters k D) (hAdd (staircase k) (armShape (r/2) (1+r%2)))
      (layout (slimBottom (w:=w) a b r)) p:=by
  let τ:=columnShape [a,b]
  let σ:=armShape (r/2) (1+r%2)
  have st:(staircase k).colLen 0≤D:=by simpa only [staircase_colLen,Nat.sub_zero] using big
  have tt:τ.card=(staircase k).card:=by
    simpa only [τ,columnShape_card,List.sum_cons,List.sum_nil,Nat.add_zero] using boxes
  let t:Tableau (staircase k).card τ:=canonicalTableau τ tt
  have sr:σ.card=r:=by
    dsimp only [σ,armShape]
    rw [twoRow_card (by omega:2*(r/2)≤2*(r/2)+(1+r%2)-1)]
    omega
  have hh:σ.colLen 0≤2:=twoRow_height ..
  rw [slim_bottom_split rfit a b]
  constructor
  · have row:0<(hAdd τ (rect 1 r)).rowLen (a-1):=by
      rw [hAdd_row]
      have h:(a-1)<a:=by omega
      simp only [τ,columnShape_rowLen,List.countP_cons,decide_eq_true_eq,ite_eq_left h,List.countP_nil]
      omega
    have co: a-1 < (hAdd τ (rect 1 r)).colLen 0:=YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr row)
    change a≤(hAdd τ (rect 1 r)).colLen 0
    omega
  · obtain ⟨p,hp⟩:=bottom_with_trivial (m:=k) (k:=k) (D:=D) (σ:=σ) (by omega) (by omega) st t (by omega) (hh.trans hk) (hh.trans (hk.trans big)) (hAdd_bounded st (hh.trans (hk.trans big)))
    rw [sr] at hp
    exact ⟨p,hp⟩
theorem slim_bottom_type {D w r a b:ℕ} (big:2≤D) (rpos:0<r) (rfit:r≤w)
    (boxes:a+b=3) (ap:0<a):
    a≤(layout (slimBottom (w:=w) a b r)).colLen 0 ∧
    ∃p,Masked (bottomLetters 2 D) (hAdd (staircase 2) (armShape (r/2) (1+r%2)))
      (layout (slimBottom (w:=w) a b r)) p:=
  thin_column_bottom_type (k:=2) (by decide) big rpos rfit
    (by simpa only [staircase_card] using boxes) ap

#print axioms slim_bottom_type
end
end KiwiLean.S0047.ColumnLR
