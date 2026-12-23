import KiwiLean.R412.SearchStaticTags
/-! All finite tape labels recovered at polynomial cost even if this
candidate will be rejected. The seam dictionary is fixed by the host. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open ForestMeter
def seamShelf (h:ℕ) := Finset.univ.sup (fun b:Shape h=>(Executable.rawSeams b).length)
def colourCap (h n:ℕ) :=
  let m:=n+4*h;let c:=edgeToll m
  2+m*tagStep c (rankCost m c) (seamToll h) m (seamShelf h)
def tableCap (h n:ℕ) := 1+(n+4*h)*(colourCap h n+4)+(n+4*h)*4+5
theorem colourCap_growth (h:ℕ) : VisitGrowth id (colourCap h) := by
  let k:=fun c:ℕ=>VisitGrowth.const (r:=(id:ℕ→ℕ)) c
  have n:=VisitGrowth.self (id:ℕ→ℕ);have m:=n.add (k (4*h))
  have a:=(((k 4).mul (m.pow 2)).add ((k 5).mul m)).add (k 12)
  have c:=((k 4).mul ((m.add (k 2)).pow 4)).mul (a.add (k 1))
  have p:=k (seamToll h);have s:=(((k 2).mul c).add ((k 3).mul p)).add (k 5)
  have f:=(((((k 2).mul c).add ((k 2).mul s)).add ((k 2).mul p)).add (k 8))
  have cross:=((((k 1).add ((k (seamShelf h)).mul (f.add (k 4)))).add s).add p).add (k 5)
  have par:=((a.add ((k 2).mul c)).add (k 5)).add (k 4)
  exact (k 2).add (m.mul ((((k 1).add (m.mul par)).add cross).add (k 7)))
theorem tableCap_growth (h:ℕ) : VisitGrowth id (tableCap h) := by
  have n:=VisitGrowth.self (id:ℕ→ℕ);have m:=n.add (VisitGrowth.const (4*h))
  exact (((VisitGrowth.const 1).add (m.mul ((colourCap_growth h).add (VisitGrowth.const 4)))).add (m.mul (VisitGrowth.const 4))).add (VisitGrowth.const 5)
theorem peg_and_seam_reads {h n:ℕ} (o:Fin n) (z:SerialCell h (Fin n)) (hz:z∈(storedSerial h (List.finRange n)).1) :
    (∀ e,(pegRead o e z.2.sample).2≤seamToll h) ∧ (∀e,(pegRead o e z.2.probe).2≤seamToll h) := by
  obtain ⟨_,hs,hp⟩:=true_word_sizes h _ z hz
  have s:=z.2.key.sizes.2
  constructor
  · intro e;have A:=pegRead_work o e z.2.sample;unfold seamToll;omega
  · intro e;have A:=pegRead_work o e z.2.probe;unfold seamToll;omega
theorem tagCells_cost {h n:ℕ} (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n))
    (hr:rows.length≤n^2) (hz:z∈(storedSerial h (List.finRange n)).1) :
    (tagCells rows o z).2≤tableCap h n := by
  let b:=z.2.key;let m:=Fintype.card (b.Points (X:=Fin n));let xs:=b.points (List.finRange n)
  have hl:xs.length=m:=listing_size _ (b.points_complete List.mem_finRange) (points_unique b _ (List.nodup_finRange n))
  have M:m≤n+4*h:=by simpa only [Fintype.card_fin] using augmented_size b (Fin n)
  have S:(Executable.rawSeams b).length≤seamShelf h:=Finset.le_sup (f:=fun a:Shape h=>(Executable.rawSeams a).length) (Finset.mem_univ _)
  have hp: z.2.pegs.length≤Fintype.card b.Nodes:=(true_word_sizes h _ z hz).1.le
  cases e:(Executable.rawNodes z.2.key).head? with
  | none =>simp only [tagCells,e];unfold tableCap;omega
  | some root =>
    simp only [tagCells,e]
    have work (x:b.Points (X:=Fin n)) : (readColour rows o z.2 z.1.val root x).2≤colourCap h n := by
      apply (readColour_work rows o z.2 _ root hr hp x).trans
      dsimp only [colourCap,tagStep,StaticMeter.crossCost,flagCost,signCost,rankCost,edgeToll];gcongr
    have H:=wholeList_work (readColour rows o z.2 z.1.val root) xs _ (fun x _=>work x)
    change (wholeList _ xs).2+xs.length*4+5≤_;rw [hl] at H ⊢
    exact Nat.add_le_add_right (Nat.add_le_add (H.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ M) 1)) (Nat.mul_le_mul_right _ M)) 5
theorem tape_tags_cost (h:ℕ) : ∃L:ℕ,∀ (n:ℕ) (bits:List Bool) (o:Fin n) (z:SerialCell h (Fin n)),
    bits.length=n^2→z∈(storedSerial h (List.finRange n)).1→
    (tagCells (tapeCells n bits).1 o z).2≤(n+2)^L := by
  obtain ⟨L,hL⟩:=tableCap_growth h
  exact ⟨L,fun n bits o z len hz=>(tagCells_cost _ o z (tapeCells_work n bits len.le).1.le hz).trans (hL n)⟩
#print axioms tape_tags_cost
#print axioms peg_and_seam_reads
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
