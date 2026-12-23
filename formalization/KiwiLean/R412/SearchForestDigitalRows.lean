import KiwiLean.R412.SearchForestDigitalCost
import KiwiLean.R412.SearchForestPreparedBits
/-! Full finite-word preprocessing of the actual emitted low-stretch forest
for every shape/peg record, with a uniform input-size polynomial. -/
set_option autoImplicit false
open SimpleGraph
namespace KiwiLean.R412.Routing.Diagram.Search.ForestMeter
open Stretch.Cone.Run Stretch
section
variable {D:Type} {s n c w l a:D→ℕ}
local syntax "digi_bound" : tactic
local macro_rules
  | `(tactic| digi_bound) => `(tactic| first
    | assumption | exact VisitGrowth.self _ | exact VisitGrowth.const _
    | apply VisitGrowth.add <;> digi_bound | apply VisitGrowth.mul <;> digi_bound | apply VisitGrowth.pow <;> digi_bound)
theorem price_count_growth (hw:VisitGrowth s w) (hl:VisitGrowth s l) :
    VisitGrowth s (fun i=>bankBitCost (w i) (l i)) := by
  have he:VisitGrowth s (fun i=>entryWork (w i) (l i)) := ((((((VisitGrowth.const 660).mul ((hw.add (VisitGrowth.const 2)).pow 2)).add (VisitGrowth.const 3)).add ((VisitGrowth.const 1).add (hw.mul (((VisitGrowth.const 2).mul (hl.add (VisitGrowth.const 1))).add (VisitGrowth.const 4))))).add ((VisitGrowth.const 2).mul (hl.add (VisitGrowth.const 1)))).add (VisitGrowth.const 4))
  have p:VisitGrowth s (fun i=>1+l i*(220*(w i+2)^2+3)) := ((VisitGrowth.const 1).add (hl.mul (((VisitGrowth.const 220).mul ((hw.add (VisitGrowth.const 2)).pow 2)).add (VisitGrowth.const 3))))
  exact (((p.add p).add ((VisitGrowth.const 1).add (hl.mul he))).add (VisitGrowth.const 4))
theorem update_count_growth (hn:VisitGrowth s n) (ha:VisitGrowth s a) (hl:VisitGrowth s l) (hw:VisitGrowth s w) :
    VisitGrowth s (fun i=>updateCost (n i) (a i) (l i) (w i)) := by
  have hd:VisitGrowth s (fun i=>distanceCharge (n i) (a i)) := (((VisitGrowth.const 4).mul ((hn.add (VisitGrowth.const 2)).pow 4)).mul (((VisitGrowth.const 10).mul ha).add (VisitGrowth.const 1)))
  have q:VisitGrowth s (fun i=>220*(w i+2)^2) := ((VisitGrowth.const 220).mul ((hw.add (VisitGrowth.const 2)).pow 2))
  have p:VisitGrowth s (fun i=>1+n i*(220*(w i+2)^2+2)) := ((VisitGrowth.const 1).add (hn.mul (q.add (VisitGrowth.const 2))))
  have hf:VisitGrowth s (fun i=>factorCost (n i) (a i) (w i)) := (((hd.add p).add q).add (VisitGrowth.const 3))
  exact ((p.add ((VisitGrowth.const 1).add (hl.mul ((hf.add q).add (VisitGrowth.const 4))))).add (VisitGrowth.const 3))
theorem digital_count_growth (hn:VisitGrowth s n) (hc:VisitGrowth s c) :
    VisitGrowth s (fun i=>digitalCost (n i) (c i)) := by
  have hw:VisitGrowth s (fun i=>binaryWidth (n i)) := (hn.trans (storage_width_growth.pull n)).add (VisitGrowth.const 1)
  have ht:VisitGrowth s (fun i=>treeCap (n i)) := by
    have hh:VisitGrowth s (fun i=>Perturbation.levels (n i)):=((VisitGrowth.const 2).mul hn).clog _
    unfold treeCap; digi_bound
  have hs:=price_count_growth hw (hn.pow 2)
  have hu:=update_count_growth hn ht (hn.pow 2) hw
  have hf:=total_growth hn hc
  have cost:VisitGrowth s (fun i=>digitalStepCost (n i) (c i)) := ((((hs.add hf).add hu).add (hn.pow 2)).add (VisitGrowth.const 9))
  have he:VisitGrowth s (fun i=>arcEntryCost (n i) (c i)) := (((((hn.add (VisitGrowth.const 1)).pow 2).mul (hc.add (VisitGrowth.const 10))).add hn).add (VisitGrowth.const 3))
  exact ((he.add ((((VisitGrowth.const 4).mul (hn.pow 2)).add (VisitGrowth.const 1)).add ((hn.pow 2).mul cost))).add (VisitGrowth.const 5))
end

def physicalDigitalForest {h:ℕ} {X:Type} [Fintype X] [DecidableEq X] (b:Shape h) (rows:List ((X×X)×Bool))
    (ps:List (b.Nodes×X)) (xs:List X) (o:X) :=
  let m:=Fintype.card (b.Points (X:=X))
  let a:=digitalForest (hairProbe rows ps o) (4*m^2+5*m+12) (b.points xs) (.inl o)
  (a.1,a.2*(220*(rowWidth h m+2)^2))
theorem all_physical_row_forests (h:ℕ) : ∃K:ℕ,∀ {X:Type} [Fintype X] [DecidableEq X] (b:Shape h)
    (rows:List ((X×X)×Bool)) (xs:List X) (o:X) (G:SimpleGraph X) (ps:List (b.Nodes×X)) (u v:b.Seams→X),
    ps∈(writtenWords xs ((Executable.stock h).nodes b)).1 → (∀x,x∈xs)→xs.Nodup → rows.length≤Fintype.card X^2→
    Represents (edgeVal (rowEdge rows)) G→G.Connected→2≤Fintype.card X→
    let a:=physicalDigitalForest b rows ps xs o; let c:b.Clues X:=(pegFun o ps,u,v)
    a.1=Shape.PreparedRow.rowRecords (b:=b) (g:=edgeVal (rowEdge rows)) (xs:=xs) (c:=c) o ∧
    a.2≤(Fintype.card X+2)^K := by
  have hnG:=VisitGrowth.self (id:ℕ→ℕ)
  have hc:=(((VisitGrowth.const 4).mul (hnG.pow 2)).add ((VisitGrowth.const 5).mul hnG)).add (VisitGrowth.const 12)
  obtain ⟨k,hk⟩:=(digital_count_growth hnG hc).mul ((VisitGrowth.const 220).mul (((row_width_growth h).add (VisitGrowth.const 2)).pow 2))
  obtain ⟨_,hkP⟩:=compiled_owner_words h
  refine ⟨(4*h+2)*k,?_⟩
  intro X _ _ b rows xs o G ps u v hp hv hx hrows H hg hn
  let c:b.Clues X:=(pegFun o ps,u,v); let n:=Fintype.card X; let m:=Fintype.card (b.Points (X:=X))
  let e:=hairProbe rows ps o; let r:=4*m^2+5*m+12
  have hm:m=n+Fintype.card b.Nodes:=Fintype.card_sum; have hn':2≤m:=by omega
  have hps:ps.length=Fintype.card b.Nodes:=(hkP b o xs).2.2 ps hp
  have HE:edgeVal e=b.augmented (edgeVal (rowEdge rows)) c:=hairProbe_actual b c o rows ps (fun _=>rfl)
  have HG:Represents (edgeVal e) (Hair.graph G c.1):=by rw [HE]; exact every_augmented b _ G H c
  have HN:n≤m:=by omega
  have ew:=hairProbe_work rows ps o m (hrows.trans (Nat.pow_le_pow_left HN 2)) (by omega)
  have y:=digitalForest_eq e r (b.points xs) (b.points_complete hv) (points_unique b xs hx) (.inl o) HG (Hair.connected G c.1 hg) hn'
  have yc:=digitalForest_work e r ew (b.points xs) (b.points_complete hv) (listing_size _ (b.points_complete hv) (points_unique b xs hx))
    (points_unique b xs hx) (.inl o) HG (Hair.connected G c.1 hg) hn'
  have hm':m+2≤(n+2)^(4*h+2) := (Nat.add_le_add_right (augmented_size b X) 2).trans (add_independent_size _ _)
  refine ⟨y.trans (by rw [HE]; rfl),?_⟩
  rw [pow_mul]
  exact ((Nat.mul_le_mul_right (220*(rowWidth h m+2)^2) yc).trans (hk m)).trans (Nat.pow_le_pow_left hm' k)
#print axioms digital_count_growth
#print axioms all_physical_row_forests
end KiwiLean.R412.Routing.Diagram.Search.ForestMeter
