import KiwiLean.R412.SearchForestRoundCore
import KiwiLean.R412.SearchForestGrowth

/-! Uniform polynomial complexity of the entire stored forest generation,
including an addressable input-table variant and an explicit Fin n codec. -/
set_option autoImplicit false
open Finset SimpleGraph
namespace KiwiLean.R412.Routing.Diagram.Search.ForestMeter
open Stretch.Cone Stretch.Cone.Run Stretch
section
variable {D:Type} {s n k M j b c t: D→ℕ}
local syntax "forest_poly" : tactic
local macro_rules
  | `(tactic| forest_poly) => `(tactic| first
    | assumption | exact VisitGrowth.self _ | exact VisitGrowth.const _
    | apply VisitGrowth.add <;> forest_poly | apply VisitGrowth.mul <;> forest_poly | apply VisitGrowth.pow <;> forest_poly)
theorem cut_growth (hn:VisitGrowth s n) (hL:VisitGrowth s k) (hj:VisitGrowth s j) (hm:VisitGrowth s M) :
    VisitGrowth s (fun i=>cutCost (n i) (k i) (j i) (M i)) := by unfold cutCost; forest_poly
theorem mask_growth (hn:VisitGrowth s n) (hb:VisitGrowth s b) :
    VisitGrowth s (fun i=>maskCost (n i) (b i)) := by unfold maskCost; forest_poly
theorem rank_growth (hn:VisitGrowth s n) (hc:VisitGrowth s c) :
    VisitGrowth s (fun i=>rankCost (n i) (c i)) := by unfold rankCost; forest_poly
theorem select_growth (hn:VisitGrowth s n) (hb:VisitGrowth s b) (hc:VisitGrowth s c) :
    VisitGrowth s (fun i=>selectWork (n i) (b i) (c i)) := by unfold selectWork selectCell; forest_poly
theorem wedge_growth (hn:VisitGrowth s n) (hb:VisitGrowth s b) (hc:VisitGrowth s c) :
    VisitGrowth s (fun i=>wedgeCost (n i) (b i) (c i)) := by
  have hr:=rank_growth hn (show VisitGrowth s (fun i=>c i+2*n i+4) by forest_poly)
  have hm:=mask_growth hn (show VisitGrowth s (fun i=>n i+1+rankCost (n i) (c i+2*n i+4)+b i+6) by forest_poly)
  unfold wedgeCost BFSWork.layerUnit; forest_poly
theorem node_growth (hn:VisitGrowth s n) (hk:VisitGrowth s k) (hM:VisitGrowth s M) (hj:VisitGrowth s j) (hc:VisitGrowth s c) :
    VisitGrowth s (fun i=>nodeWork (n i) (k i) (M i) (j i) (c i)) := by
  let rb:=fun i=>rankLimit (n i) (c i)
  have hb:VisitGrowth s rb := rank_growth hn (show VisitGrowth s (fun i=>c i+2*n i+4) by forest_poly)
  have hw:=wedge_growth hn hb hc; have hL:=hk.mul hM; have hcw:=cut_growth hn hL hj hw
  have hm:=mask_growth hn (hb.add (VisitGrowth.const 1))
  have hcm:=cut_growth hn hL hj (hm.add (VisitGrowth.const 4))
  have hs:=select_growth hn hb hc
  have hd:VisitGrowth s (fun i=>diffLimit (n i)) := ((((hn.add hn).add (VisitGrowth.const 3)).pow 2).add (VisitGrowth.const 4))
  have hbase:VisitGrowth s (fun i=>baseWork (n i) (rb i) (c i)) := ((((VisitGrowth.const 2).mul hs).add hn).add (VisitGrowth.const 10))
  have hwe:VisitGrowth s (fun i=>wedgeStepCost (n i) (k i*M i) (j i) (rb i) (c i)) := ((((((VisitGrowth.const 2).mul hs).add hcw).add hw).add hb).add (VisitGrowth.const 8))
  have hce:VisitGrowth s (fun i=>centerStepCost (n i) (k i*M i) (j i) (rb i)) := ((((hcm.add hm).add hd).add hn).add (VisitGrowth.const 12))
  exact (((((hbase.add hwe).add hce).add hd).add ((VisitGrowth.const 6).mul hn)).add (VisitGrowth.const 50))
theorem depth_growth (hn:VisitGrowth s n) : VisitGrowth s (fun i=>depth (n i)) := by
  unfold depth
  exact (VisitGrowth.const 6).mul (((VisitGrowth.const 2).mul hn).clog _)
theorem picker_growth (hn:VisitGrowth s n) (hc:VisitGrowth s c) (ht:VisitGrowth s t) :
    VisitGrowth s (fun i=>pickerCost (n i) (c i) (t i)) := by
  have hm:VisitGrowth s (fun i=>radiusMax (n i)) := by unfold radiusMax; forest_poly
  have hj:VisitGrowth s (fun i=>2*n i^2) := by forest_poly
  have hq:=node_growth hn (depth_growth hn) hm hj hc
  have hdc:VisitGrowth s (fun i=>depthCost (n i)) := ((((((VisitGrowth.const 2).mul hn).add (VisitGrowth.const 1)).mul (((((VisitGrowth.const 4).mul hn).add (VisitGrowth.const 3)).add (((VisitGrowth.const 2).mul hn).add (VisitGrowth.const 1))).add (VisitGrowth.const 3))).add (((VisitGrowth.const 2).mul hn).add (VisitGrowth.const 1))).add (VisitGrowth.const 6))
  exact ((((((((VisitGrowth.const 2).mul hj).add ((VisitGrowth.const 12).mul (hn.pow 2))).add (VisitGrowth.const 5)).add hdc).add (ht.mul hq)).add hn).add (VisitGrowth.const 7))
theorem total_growth (hn:VisitGrowth s n) (hc:VisitGrowth s c) : VisitGrowth s (fun i=>forestCost (n i) (c i)) := by
  have hlog:VisitGrowth s (fun i=>Perturbation.levels (n i)) := ((VisitGrowth.const 2).mul hn).clog _
  have ht:VisitGrowth s (fun i=>treeCap (n i)) := by unfold treeCap; forest_poly
  have hp:=picker_growth hn hc ht
  have hd:VisitGrowth s (fun i=>distanceCharge (n i) (treeCap (n i))) := (((VisitGrowth.const 4).mul ((hn.add (VisitGrowth.const 2)).pow 4)).mul (((VisitGrowth.const 10).mul ht).add (VisitGrowth.const 1)))
  have hr:VisitGrowth s (fun i=>roundCost (n i) (c i)) := (((hp.add ((hn.pow 2).mul (hd.add (VisitGrowth.const 6)))).add (hn.pow 2)).add (VisitGrowth.const 9))
  have he:VisitGrowth s (fun i=>arcEntryCost (n i) (c i)) := (((((hn.add (VisitGrowth.const 1)).pow 2).mul (hc.add (VisitGrowth.const 10))).add hn).add (VisitGrowth.const 3))
  exact ((he.add ((((VisitGrowth.const 4).mul (hn.pow 2)).add (VisitGrowth.const 1)).add ((hn.pow 2).mul hr))).add (VisitGrowth.const 5))
end
theorem listing_size {X:Type} [DecidableEq X] [Fintype X] (xs:List X) (hv:∀u,u∈xs) (hx:xs.Nodup) :
    xs.length=Fintype.card X := by
  have he:xs.toFinset=univ:=eq_univ_of_forall (fun u=>List.mem_toFinset.mpr (hv u))
  have h:=List.toFinset_card_of_nodup hx
  rwa [he,card_univ,eq_comm] at h
theorem metered_forest_polynomial : ∃K:ℕ,∀ {X:Type} [Fintype X] [DecidableEq X] (g:Adj X)
    (xs:List X) (o:X) (G:SimpleGraph X), (∀u,u∈xs) → xs.Nodup → Represents g G → G.Connected → 2≤Fintype.card X →
    (meteredForest g xs o).1=forest g xs o ∧ (meteredForest g xs o).2≤(Fintype.card X+2)^K := by
  obtain ⟨K,hK⟩:=total_growth (VisitGrowth.self (id:ℕ→ℕ)) (VisitGrowth.const 1)
  refine ⟨K,?_⟩
  intro X _ _ g xs o G hv hx H hg hn
  exact ⟨meteredForest_val g xs hv hx o,(meteredForest_work g xs hv (listing_size xs hv hx) hx o H hg hn).trans (hK _)⟩
theorem scanned_forest_polynomial : ∃K:ℕ,∀ {X:Type} [Fintype X] [DecidableEq X] (rows:List ((X×X)×Bool))
    (xs:List X) (o:X) (G:SimpleGraph X), (∀u,u∈xs) → xs.Nodup → rows.length≤Fintype.card X^2 →
    Represents (edgeVal (rowEdge rows)) G → G.Connected → 2≤Fintype.card X →
    let a:=graphForest (rowEdge rows) (4*Fintype.card X^2+1) xs o
    a.1=forest (edgeVal (rowEdge rows)) xs o ∧ a.2≤(Fintype.card X+2)^K := by
  have hnG:=VisitGrowth.self (id:ℕ→ℕ)
  obtain ⟨K,hK⟩:=total_growth hnG (((VisitGrowth.const 4).mul (hnG.pow 2)).add (VisitGrowth.const 1))
  refine ⟨K,?_⟩
  intro X _ _ rows xs o G hv hx hrows H hg hn
  have hw (x y:X) := (rowEdge_charge rows x y).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hrows) 1)
  exact ⟨graphForest_val _ _ xs hv hx o,(graphForest_work _ _ hw xs hv (listing_size xs hv hx) hx o H hg hn).trans (hK _)⟩
theorem indexed_forest_polynomial : ∃K:ℕ,∀ (n:ℕ) (rows:List (((Fin n)×(Fin n))×Bool)) (o:Fin n) (G:SimpleGraph (Fin n)),
    rows.length≤n^2 → Represents (edgeVal (rowEdge rows)) G → G.Connected → 2≤n →
    let a:=graphForest (rowEdge rows) (4*n^2+1) (List.finRange n) o
    a.1=forest (edgeVal (rowEdge rows)) (List.finRange n) o ∧ a.2≤(n+2)^K := by
  obtain ⟨K,hK⟩:=scanned_forest_polynomial
  refine ⟨K,?_⟩
  intro n rows o G hl H hg hn
  have h:=hK rows (List.finRange n) o G List.mem_finRange (List.nodup_finRange n)
  simpa only [Fintype.card_fin] using (h (by simpa only [Fintype.card_fin] using hl) H hg (by simpa only [Fintype.card_fin] using hn))
#print axioms total_growth
#print axioms metered_forest_polynomial
#print axioms scanned_forest_polynomial
#print axioms indexed_forest_polynomial
end KiwiLean.R412.Routing.Diagram.Search.ForestMeter
