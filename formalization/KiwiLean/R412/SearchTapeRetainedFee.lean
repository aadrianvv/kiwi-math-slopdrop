import KiwiLean.R412.SearchTapeRetained

/-! A polynomial budget for the complete signed profile computation on
each attempted coordinate, including unreduced input and arbitrary ordering
of equal endpoints. A mesh is built once, then reused for its cells. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Threshold
variable {I : Type}

def keptFee (L g w : ℕ) :=
  sumVisit L w (2*compareFee w+4)+compareFee (sumCap L w)+predCap g w+cmpCap w+cmpCap w+qUnit w+8

theorem keptCell_fee (rows:List (I×MarkRecord)) (grid:List Fraction) (a B x t:Fraction)
    (w:ℕ) (W:1≤w) (A:a.valid ∧ a.width≤w) (B':B.valid ∧ B.width≤w)
    (X:x.valid ∧ x.width≤w) (T:t.valid ∧ t.width≤w)
    (G:∀z∈grid,z.valid ∧ z.width≤w) (R:∀p∈rows,p.2.ok ∧ p.2.fits w) :
    (keptCell grid a B rows x t).1.width≤3*w+2 ∧
    (keptCell grid a B rows x t).2≤keptFee rows.length grid.length w := by
  let v:=markLoad t rows;let c:=leQ v.1 B;let p:=predWord grid a t
  let u:=lowQ x t;let z:=lowQ x p.1
  obtain ⟨vw,vc⟩:=markLoad_fee t w W T R
  have wc : w≤sumCap rows.length w := by unfold sumCap;omega
  have cc : c.2≤compareFee (sumCap rows.length w) := leQ_work v.1 B vw (B'.2.trans wc)
  have vw' : v.2≤sumVisit rows.length w (2*compareFee w+4) := vc
  have eq (q:ℚ) : q∈grid.map Fraction.read ↔ q∈(grid.map Fraction.read).toFinset := by simp
  have m:=(predWord_spec eq A.1 T.1 (fun z hz=>(G z hz).1)).1
  have pv : p.1.valid ∧ p.1.width≤w := (List.mem_cons.mp m).elim (fun h=>h ▸ A) (G _)
  have pc : p.2≤predCap grid.length w := predWord_work grid a t w A T.2 G
  have uw : u.1.width≤w := lowQ_holds (fun v:Fraction=>v.width≤w) X.1 T.1 X.2 T.2
  have zw : z.1.width≤w := lowQ_holds (fun v:Fraction=>v.width≤w) X.1 pv.1 X.2 pv.2
  have uc : u.2≤cmpCap w := (select_cost X.2 T.2).1
  have zc : z.2≤cmpCap w := (select_cost X.2 pv.2).1
  have rc : (minusQ u.1 z.1).2≤qUnit w := addQ_work u.1 (flipQ z.1) uw zw
  have rw' : (minusQ u.1 z.1).1.width≤3*w+2 := raw_sum_width uw (show (flipQ z.1).width≤w from zw)
  unfold keptCell;dsimp only
  by_cases C:c.1=true
  · rw [ite_eq_left C];exact ⟨rw',Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add vw' cc) pc) uc) zc) rc) 8⟩
  rw [ite_eq_right C];refine ⟨zeroTape_ok.2.2 ▸ (by omega),?_⟩
  change v.2+c.2+3≤_
  unfold keptFee;omega

def trimCap (g w : ℕ) := sumCap g (3*w+2)
def trimFee (L g w : ℕ) := 1+2*L+meshCap L w+sumVisit g (3*w+2) (keptFee L g w)+3

theorem retainedWord_fee {rows:List (I×MarkRecord)} {D:Marking I ℚ} (H:MarkInputs rows D)
    (a b B x:Fraction) (w:ℕ) (W:1≤w) (A:a.valid ∧ a.width≤w) (B':b.valid ∧ b.width≤w)
    (C:B.valid ∧ B.width≤w) (X:x.valid ∧ x.width≤w) (R:∀p∈rows,p.2.fits w) :
    let g:=(markGrid a b (rows.map Prod.snd)).1.length
    g≤2*rows.length+1 ∧ (retainedWord rows a b B x).1.width≤trimCap g w ∧
      (retainedWord rows a b B x).2≤trimFee rows.length g w := by
  let l:=rows.map Prod.snd
  let q:=markGrid a b l
  let g:=q.1
  have E:=mesh_read H A.1 B'.1
  have ML (p) (hp:p∈l):p.fits w := by obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hp;exact R z hz
  have Q:=mesh_fee l A.2 B'.2 ML
  have L:l.length=rows.length:=List.length_map _
  rw [L] at Q
  have F (z) (hz:z∈g) : z.valid ∧ z.width≤w := mesh_holds rows a b (fun v:Fraction=>v.valid ∧ v.width≤w) B' (fun p hp=>by
    obtain ⟨U,V,_⟩:=(H.records p hp).1;obtain ⟨K,J,_⟩:=R p hp;exact ⟨⟨U,K⟩,V,J⟩) _ hz
  let f:=keptCell g a B rows x
  have M (t) (ht:t∈g) := keptCell_fee rows g a B x t w W A C X (F _ ht) F
    (fun p hp=>⟨(H.records p hp).1,R p hp⟩)
  have O (t) (ht:t∈g) := (keptCell_read H E.2 (fun z hz=>(F z hz).1) a B x t A.1 C.1 X.1 (F _ ht).1).1.1
  have S:=sumValues_spec f g (3*w+2) (keptFee rows.length g.length w) (fun t ht=>⟨O t ht,M t ht⟩)
  refine ⟨Q.2,S.2.1,?_⟩
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left Q.1 _) S.2.2) 3

#print axioms keptCell_fee
#print axioms retainedWord_fee
end KiwiLean.R412.BitWork
