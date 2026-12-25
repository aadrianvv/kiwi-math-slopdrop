import KiwiLean.S0047.EnlargedTwistedBottom
import KiwiLean.S0047.EnlargedTwistedTop

/-! Literal k=3 packet providers for the remaining width-five witnesses:
the bottom has type with column heights five and one, and the large
odd pair uses only three ordinary colours plus one exact odd token. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Contraction IntervalPacket Shape ShortTail Finset
open scoped BigOperators

theorem standalone_bottom_five {D b s:ℕ}(big:3≤D){ν:YoungDiagram}
    (S:SomeSign (armShape b s) ν):
    5≤(hAdd (columnShape [5,1]) ν).colLen 0 ∧
    ∃p,Masked (bottomLetters 3 D) (hAdd (staircase 3) (armShape b s))
      (hAdd (columnShape [5,1]) ν) p:=by
  constructor
  · have H:0<(hAdd (columnShape [5,1]) ν).rowLen 4:=by
      rw [hAdd_row,columnShape_rowLen];simp
    exact YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr H)
  · have h:(staircase 3).colLen 0≤D:=by simpa only [staircase_colLen,Nat.sub_zero] using big
    let t:Tableau (staircase 3).card (columnShape [5,1]):=canonicalTableau _ (by rw [columnShape_card,staircase_card];decide)
    obtain ⟨p,hp⟩:=bottom_cyclic_some (by decide:1≤3) (show 3≤3 by decide) h t
    obtain ⟨q,sz,Q⟩:=S
    have low:(armShape b s).colLen 0≤2:=twoRow_height ..
    have hs:(armShape b s).colLen 0≤D:=by omega
    have arm:Masked (bottomLetters 3 D) (armShape b s) ν q:=by
      refine ⟨sz,hs,?_⟩
      intro n a v
      exact compressed_of_injective a v q _ (bottom_short_injective hs (by omega)) (Q n a v)
    exact ⟨_,hp.horizontal arm (hAdd_bounded h hs)⟩

theorem standalone_top_three {w D r:ℕ} (rr:r=15∨r=17)
    (room:10+r/2+r%2≤D) (a:Fin w→ℕ)
    (aBits:∀i,a i≤1) (aMass:(∑i,a i)=8)
    (V:ℕ→Fin w→ℕ) (bits:∀c i,V c i≤1) (z:Fin w)
    (empty:∀i,i<4→V (0+i) z=0)(zero4:∀i,V 3 i=0)
    (mass:(∑j,capLoad V 0 r z j)=19+r):
    let e:=10+r/2-1
    let x:=fun i=>a i+capLoad V 0 r z i
    (layout x).colLen 0≤4 ∧
      ∃u, Within D 7 u
        (hAdd (rect 8 1) (ShortColumns.shape e (1+r%2)).transpose) (layout x):=by
  dsimp only
  let c:=capLoad V 0 r z
  let L:=joint a c
  let e:=10+r/2-1
  have p:r%2=1:=by omega
  have sz:(layout c).card=19+r:=by rw [layout_size];exact mass
  have heightBound(i:Fin w):c i≤3:=by
    by_cases h:i=z
    · subst i;change capLoad V 0 r z z≤3;rw [cap_token _ _ empty];omega
    · have H:=block_bounded V 0 3 bits i
      have E:blockLoad V 0 4 i=blockLoad V 0 3 i:=by
        rw [show (4:ℕ)=3+1 by decide,block_append]
        simp [blockLoad,zero4]
      simp only [c,capLoad,extra,ite_eq_right h,Nat.add_zero,E]
      exact H
  have height:(layout c).colLen 0≤4:=(layout_height c heightBound).trans (by decide)
  have Xroom:(rect 8 1).colLen 0≤D:=by rw [rect_col];simp;omega
  have X:Within D 7 8 (rect 8 1) (inn L):=by
    rw [show inn L=layout a from joint_left ..,layout_ones _ aBits,aMass]
    simpa only [Nat.sub_sub,Nat.reduceAdd,Nat.mul_one] using
      band_rectangle (u:=8) (b:=1) (by omega) Xroom
  have ePos:2≤e:=by dsimp [e];omega
  constructor
  · apply layout_height;intro i;change a i+c i≤4;have A:=aBits i;have B:=heightBound i;omega
  · rw [p,show 1+1=2 by decide]
    have Yroom:(ShortColumns.shape e 2).transpose.colLen 0≤D:=by
      rw [YoungDiagram.colLen_transpose,Balance.short_rowLen];simp;dsimp [e];omega
    have Y:Within D (e-1) (2*e+3) (ShortColumns.shape e 2).transpose (wt L):=by
      rw [show wt L=layout c from joint_right ..]
      exact band_gap_two (by omega) (by dsimp [e];omega) height (cap_odd V z empty p) Yroom
    refine ⟨2*e+3,?_⟩
    have A:=band_join (by dsimp [e];omega:8≤e-1) (by dsimp [e];omega:7≤e-1)
      (by dsimp [e];omega:8≤2*e+3) L (hAdd_bounded Xroom Yroom) X Y
    simpa only [L,joint_out,c,e] using A

#print axioms standalone_bottom_five
#print axioms standalone_top_three
end
end KiwiLean.S0047.ColumnLR
