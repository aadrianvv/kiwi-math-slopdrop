import KiwiLean.R412.SearchStaticCash
import KiwiLean.R412.SearchStaticNameGrowth
import KiwiLean.R412.SearchStaticSeedCap
set_option autoImplicit false
set_option maxHeartbeats 270000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Spread Stretch.Cone.Run ForestMeter
variable {h n:ℕ}
theorem actual_name_cap (h:ℕ) : ∃k,∀ (n:ℕ) (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)),
    rows.length≤n^2→z∈(storedSerial h (List.finRange n)).1→
    ∀ (w:z.2.key.PreparedRow (edgeVal (rowEdge rows)) (List.finRange n) (clues o z.2) z.1.val),
    z.2.key.prepareRow (edgeVal (rowEdge rows)) (List.finRange n) (clues o z.2) z.1.val=some w→
    ∃ r t,(Executable.rawNodes z.2.key).head?=some r ∧ (tagCells rows o z).1=some t ∧
      ∃ (tag:∀x,(readTagAt z.2.key t (z.2.key.pegTag r) x).1=w.tag x),
      w.GroundCaps (readNameCounts rows o z w t (z.2.key.pegTag r) tag) ((n+2)^k) := by
  obtain ⟨a,CA⟩:=countSeedCaps h
  let nt:=Growing.source (id:ℕ→ℕ);let c:=fun t:ℕ=>Growing.constant (s:=(id:ℕ→ℕ)) t
  let ax:Growing id:=⟨localFee h,localFee_growth h⟩
  let res:=(nt+2)^a+(nt+c (4*h)+2)+ax+c (shelfRays h)+c (shelfAxes h)+6
  obtain ⟨k,K⟩:=res.bound;refine ⟨k,?_⟩
  intro n rows o z hr hz w hp;obtain ⟨r,t,root,hit,tag⟩:=accepted_tags rows o z w hp
  refine ⟨r,t,root,hit,tag,?_⟩
  let b:=z.2.key;let M:=n+4*h;let d:=(n+2)^k
  have UM:Fintype.card (b.Points (X:=Fin n))≤M:=by simpa only [Fintype.card_fin] using augmented_size b (Fin n)
  have VE:(b.points (List.finRange n)).length=Fintype.card (b.Points (X:=Fin n)):=
    listing_size _ (b.points_complete List.mem_finRange) (points_unique b _ (List.nodup_finRange n))
  have H:=K n;change (n+2)^a+(M+2)+localFee h n+shelfRays h+shelfAxes h+6≤d at H
  have TB:t.length≤M:=by
    have T:=tagCells_val rows o z;rw [hit,emitted_colour b _ _ _ _ w hp] at T
    exact (congrArg List.length (Option.some.inj T)).le.trans (by simpa only [List.length_map] using VE.le.trans UM)
  have A:=CA n b
  have Fnodes:(Executable.rawNodes b).length≤M:=by simp only [Shape.points,List.length_append,List.length_map,List.length_finRange] at VE;omega
  have EX:b.standardWords.edges.length≤shelfAxes h:=Finset.le_sup (f:=fun a:Shape h=>a.standardWords.edges.length) (Finset.mem_univ _)
  have RX:b.standardPrint.rays.names.length≤shelfRays h:=Finset.le_sup (f:=fun a:Shape h=>a.standardPrint.rays.names.length) (Finset.mem_univ _)
  have hnm:n≤M:=Nat.le_add_right ..
  constructor
  · change n≤d ∧ n+1≤d;omega
  · change (cardinalSeeds b n).1.1≤d ∧ (cardinalSeeds b n).1.2≤d;omega
  · intro e;have F:=fieldBudget rows o z hr hz t (b.pegTag r) e TB
    let row:=rowAxis rows o z t (b.pegTag r) e
    have V:row.2≤localFee h n:=(Nat.le_add_right row.2 _).trans ((Nat.le_add_right _ _).trans F)
    have S:row.1.1≤M+1:=(rowAxis_count ..).le.trans (by simpa only [Fintype.card_fin] using ruler_cap b (edgeVal (rowEdge rows)) (clues o z.2) z.1.val (fun x=>(readTagAt b t (b.pegTag r) x).1) e)
    change row.1.1+1≤d ∧ row.2+3≤d;omega
  · change (cardinalSeeds b n).2.1≤d ∧ (cardinalSeeds b n).2.2≤d;omega
  · exact Fnodes.trans (show M≤d by omega)
  · exact EX.trans (show shelfAxes h≤d by omega)
  · exact RX.trans (show shelfRays h≤d by omega)
#print axioms actual_name_cap
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
