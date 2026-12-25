import KiwiLean.S0047.EnlargedAdaptiveActualCorner
import KiwiLean.S0047.EnlargedAdaptiveExactCorner
import KiwiLean.S0047.EnlargedAdaptiveFourteenNumbers
/-! Classify the literal obstruction after the exact area identity,
without enumerating output partitions. The first low-area test
forces two tall leading columns; the second isolates the single
six-branch m=14, d=3 marked-packet construction. -/
namespace KiwiLean.S0047.Adaptive
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Marked

theorem fourteen_classify (small:Bool) (n:ℕ) (hn:65≤n) (hm:parityIndex n=14)
    {d:ℕ} (dp:0<d) (du:d≤4) (μ:YoungDiagram) (V:Tableau n μ)
    (H:(2,0)∈μ) (N:(1,1)∈μ) (rp:0<armRadius n) (ru:armRadius n≤23)
    (head:rowPrefix μ.transpose (chosenDepth 14 d)≤boundCols 14 (armRadius n) d)
    (previous:d=1 ∨ rowPrefix μ (d-1)≤capFourteen small):
    (∀p,0<signedMultiplicity (largeTableau n hn) V p) ∨
      allowFourteen small (armRadius n) d (μ.colLen (chosenDepth 14 d-1))=true:=by
  let r:=armRadius n;let j:=chosenDepth 14 d;let S:=boundCols 14 r d;let q:=μ.colLen (j-1)
  have size:μ.card=n:=by simpa using (Fintype.card_congr V).symm
  have E:degree 14 r=n:=by
    have X:=index_decomposition hn;rw [hm] at X;exact X.symm
  obtain ⟨jp,more,choice⟩:=fourteen_data small rp ru dp du
  change 2≤j at jp
  change S<degree 14 r at more
  change rowPrefix μ.transpose j≤S at head
  obtain ⟨v,u,id,qp,qr,_⟩:=actual_prefix_break_at μ jp head (by omega:S<μ.card) H N
  change v=q at id
  subst v
  have Q:q≤S/j:=(Nat.le_div_iff_mul_le (by omega)).mpr (by simpa only [Nat.mul_comm q j] using qr)
  rcases choice q qp Q with O|A|good
  · have ob:=of_decide_eq_true O
    change 0<d-1 ∧ ((S+capFourteen small<degree 14 r ∧ capFourteen small*S<(d-1)*j*degree 14 r) ∨
      S+capFourteen small+(q-(d-1))*(capFourteen small/(d-1))<degree 14 r+j*q) at ob
    rcases previous with prev|prev
    · omega
    obtain cut|cut:=ob.2
    · obtain a|a:=linked_prefix_area μ (d-1) j
      · have val:=a.trans (Nat.add_le_add prev head);omega
      · have val:=a.trans (Nat.mul_le_mul prev head);rw [size,←E] at val;omega
    · have a:=exact_corner_budget ob.1 (by omega:0<j) prev head
      change μ.card+j*q≤S+capFourteen small+(q-(d-1))*(capFourteen small/(d-1)) at a
      omega
  · exact Or.inr A
  · left
    apply signed_at_actual_prefix n hn d μ V H N
    · simpa only [hm] using jp
    · simpa only [hm] using head
    · simpa only [hm] using more
    · simpa only [hm] using good
#print axioms fourteen_classify
end
end KiwiLean.S0047.Adaptive
