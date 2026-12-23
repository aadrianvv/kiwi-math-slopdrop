import KiwiLean.R412.SearchForestWordBounds

/-! Composition with any fixed polynomial-schoolbook cost per word operation.
All input vertex addresses, price multipliers/accumulators, active cut probes,
binary-ceiling powers and recursive radii of the addressed program fit the
same polynomial word budget. -/
set_option autoImplicit false
open Finset SimpleGraph
namespace KiwiLean.R412.Routing.Diagram.Search.ForestMeter
open Stretch.Cone Stretch.Cone.Run Stretch

theorem reprice_word {X:Type} [Fintype X] [DecidableEq X] (g:Adj X) (x y:X) (P:ℕ)
    (hp:P≤2^priceWidth (Fintype.card X)) :
    P*(Fintype.card X+rank g x y)≤2^storageWidth (Fintype.card X) := by
  let n:=Fintype.card X
  have hr:=rank_cap g x y
  have ha:n+rank g x y≤2^ (2*n) := (show n+rank g x y≤2*n by change rank g x y≤n at hr; omega).trans Nat.lt_two_pow_self.le
  calc
    _ ≤ 2^priceWidth n*2^(2*n) := Nat.mul_le_mul hp ha
    _ = 2^(priceWidth n+2*n) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by change priceWidth n+2*n≤storageWidth n; unfold storageWidth; omega)

theorem shape_addresses (n:ℕ) (rows:List (((Fin n)×(Fin n))×Bool)) (h:rows.length≤n^2)
    (U A:Finset (Fin n)) (x:Fin n) :
    x.val≤2^storageWidth n ∧ U.card≤2^storageWidth n ∧ A.card≤2^storageWidth n ∧
    rows.length≤2^storageWidth n ∧ 4*rows.length+1≤2^storageWidth n ∧ block (depth n)≤2^storageWidth n := by
  let s:=shapeSize n
  obtain ⟨hn,hk,_,_,hm,_⟩:=shape_scope n
  have hs:8≤s:=by unfold s shapeSize; omega
  have hu:U.card≤n:=by simpa only [Fintype.card_fin] using U.card_le_univ
  have hv:A.card≤n:=by simpa only [Fintype.card_fin] using A.card_le_univ
  have hr:rows.length≤s := h.trans (by change n^2≤shapeSize n; omega)
  have h2:depth n*depth n≤s*s := Nat.mul_le_mul hk hk
  have hb:block (depth n)≤8*(s*s) := by
    unfold block; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 8 h2
  have hpoly: 8*(s*s)+4*s+3≤(s+2)^4 := by
    nlinarith [Nat.zero_le (s^4),Nat.zero_le (s^3),Nat.zero_le (s^2)]
  have he:8*(s*s)+4*s+3≤2^storageWidth n := shape_cover n _ hpoly
  have hx:=x.isLt; change n≤s at hn
  omega

def bitWork (d n:ℕ) := forestCost n (4*n^2+1)*(storageWidth n+2)^d
theorem bit_work_growth (d:ℕ) : VisitGrowth (id:ℕ→ℕ) (bitWork d) :=
  (total_growth (VisitGrowth.self _) (((VisitGrowth.const 4).mul ((VisitGrowth.self _).pow 2)).add (VisitGrowth.const 1))).mul
    ((storage_width_growth.add (VisitGrowth.const 2)).pow d)

theorem indexed_bit_charge (d:ℕ) : ∃K:ℕ,∀ (n:ℕ) (rows:List (((Fin n)×(Fin n))×Bool))
    (o:Fin n) (G:SimpleGraph (Fin n)), rows.length≤n^2 →
    Represents (edgeVal (rowEdge rows)) G → G.Connected → 2≤n →
    let a:=graphForest (rowEdge rows) (4*n^2+1) (List.finRange n) o
    a.1=forest (edgeVal (rowEdge rows)) (List.finRange n) o ∧
      a.2*(storageWidth n+2)^d≤(n+2)^K := by
  obtain ⟨K,hK⟩:=bit_work_growth d
  refine ⟨K,?_⟩
  intro n rows o G hl H hg hn
  have he (x y:Fin n) := (rowEdge_charge rows x y).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hl) 1)
  have hf:=graphForest_work (rowEdge rows) (4*n^2+1) he (List.finRange n) List.mem_finRange
    (by simp) (List.nodup_finRange n) o H hg (by simpa only [Fintype.card_fin] using hn)
  rw [Fintype.card_fin] at hf
  exact ⟨graphForest_val _ _ _ List.mem_finRange (List.nodup_finRange n) o,
    (Nat.mul_le_mul_right _ hf).trans (hK n)⟩
#print axioms reprice_word
#print axioms shape_addresses
#print axioms bit_work_growth
#print axioms indexed_bit_charge
end KiwiLean.R412.Routing.Diagram.Search.ForestMeter

