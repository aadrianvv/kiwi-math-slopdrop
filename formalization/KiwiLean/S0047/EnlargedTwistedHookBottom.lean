import KiwiLean.S0047.EnlargedTwistedSlimBottom
/-! Allocate one tall staircase column and put the rest of that bottom
tableau in singleton columns distinct from the r short-arm cells. The
ordinary cyclic theorem supplies its actual sign; no choice of that
sign is assumed. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Contraction Shape

theorem hook_bottom_type {k D w a t r:ℕ} (hk:2≤k) (big:k≤D) (rpos:0<r)
    (fit:t+r≤w) (total:a+t=(staircase k).card) (ap:0<a):
    a≤(layout (slimBottom (w:=w) a 0 (t+r))).colLen 0 ∧
    ∃p,Masked (bottomLetters k D) (hAdd (staircase k) (armShape (r/2) (1+r%2)))
      (layout (slimBottom (w:=w) a 0 (t+r))) p:=by
  let base:=columnShape [a,0]
  let τ:=hAdd base (rect 1 t)
  let σ:=armShape (r/2) (1+r%2)
  have st:(staircase k).colLen 0≤D:=by simpa only [staircase_colLen,Nat.sub_zero] using big
  have tt:τ.card=(staircase k).card:=by
    simpa [τ,base,hAdd_card,columnShape_card,rect_card] using total
  let T:Tableau (staircase k).card τ:=canonicalTableau τ tt
  have sr:σ.card=r:=by
    dsimp only [σ,armShape]
    rw [twoRow_card (by omega:2*(r/2)≤2*(r/2)+(1+r%2)-1)]
    omega
  have hh:σ.colLen 0≤2:=twoRow_height ..
  rw [slim_bottom_split fit]
  have E:hAdd base (rect 1 (t+r))=hAdd τ (rect 1 r):=by
    apply eq_of_rows;intro j;simp only [τ,hAdd_row,rect_row];split_ifs <;>omega
  constructor
  · have row:0<(hAdd base (rect 1 (t+r))).rowLen (a-1):=by
      rw [hAdd_row];have h:a-1<a:=by omega
      simp only [base,columnShape_rowLen,List.countP_cons,decide_eq_true_eq,ite_eq_left h,List.countP_nil]
      omega
    have mem:a-1<(hAdd base (rect 1 (t+r))).colLen 0:=YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr row)
    change a≤(hAdd base (rect 1 (t+r))).colLen 0
    omega
  · change ∃p,Masked _ _ (hAdd base (rect 1 (t+r))) p
    rw [E]
    obtain ⟨p,hp⟩:=bottom_with_trivial (m:=k) (k:=k) (D:=D) (σ:=σ) (by omega) (by omega) st T (by omega) (hh.trans hk) (hh.trans (hk.trans big)) (hAdd_bounded st (hh.trans (hk.trans big)))
    rw [sr] at hp
    exact ⟨p,hp⟩
#print axioms hook_bottom_type
end
end KiwiLean.S0047.ColumnLR
