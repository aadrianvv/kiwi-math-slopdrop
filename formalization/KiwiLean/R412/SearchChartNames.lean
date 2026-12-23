import KiwiLean.R412.SearchRawAtlas
import KiwiLean.R412.SuppressionQuotient

/-! The finite row names every actual chart, including every bounded
multi-edge route. Relabeling preserves endpoints, forbidden immediate
returns, intermediate links, lengths, and the entire set of legal choices. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 850000
open Finset
namespace KiwiLean.R412.Route
variable {L K : Type*}
def rename (j : L → K) : Route L → Route K
  | .stay => .stay
  | .single e => .single (j e)
  | .many e p f => .many (j e) (p.map j) (j f)

def renamed (j : L ≃ K) : Route L ≃ Route K where
  toFun := rename j
  invFun := rename j.symm
  left_inv := by intro p; cases p <;> simp [rename,List.map_map]
  right_inv := by intro p; cases p <;> simp [rename,List.map_map]

theorem rename_length (j : L → K) (p : Route L) : (rename j p).length = p.length := by
  cases p <;> simp [length,rename]

theorem rename_candidate [Fintype L] [Fintype K] [DecidableEq L] [DecidableEq K]
    (j : L ≃ K) (p : Route L) : rename j p ∈ candidates K ↔ p ∈ candidates L := by
  rw [mem_candidates,mem_candidates,rename_length,Fintype.card_congr j]

variable {B C : Type*} (F : Links B L) (T : Links C K) (j : L → K) (i : C ↪ B)
  (hs : ∀ l, F.src l = i (T.src (j l))) (hd : ∀ l, F.dst l = i (T.dst (j l)))
include hs hd in
theorem rename_next (l m : L) : F.next l m ↔ T.next (j l) (j m) := by
  simp only [Links.next,hs,hd,ne_eq,i.injective.eq_iff]

include hs hd in
theorem rename_legal (l : L) (v : List L) (m : L) :
    Interior.legal F.next l v m ↔ Interior.legal T.next (j l) (v.map j) (j m) := by
  induction v generalizing l with
  | nil => exact rename_next F T j i hs hd l m
  | cons a v ih => exact and_congr (rename_next F T j i hs hd l a) (ih a)

include hs hd in
theorem rename_valid (a b : C) (p : Route L) :
    p.valid F (i a) (i b) ↔ (rename j p).valid T a b := by
  cases p with
  | stay => exact i.injective.eq_iff
  | single l => simp only [rename,valid,hs,hd,i.injective.eq_iff]
  | many l v m => simp only [rename,valid,hs,hd,i.injective.eq_iff,rename_legal F T j i hs hd]
end KiwiLean.R412.Route

noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search
open Adaptive
namespace Shape
variable {h : ℕ} (b : Shape h)
theorem paint_onto : Function.Surjective b.paint := by
  intro c
  obtain ⟨x,_,hx⟩ := Finset.mem_image.mp (show c.val ∈ univ.image b.componentsAt from c.property)
  exact ⟨x,Subtype.ext hx⟩
end Shape
namespace Physical
variable {X V₀ E₀ : Type} {H₀ : Diagram V₀ E₀} {G : SimpleGraph X} {D h : ℕ}
  (P : Physical H₀ G D h)
theorem colourName_onto : Function.Surjective P.colourName := by
  rintro (c|c)
  · obtain ⟨x,hx⟩ := P.shape.paint_onto c
    exact ⟨.inl ((P.diagram.shades P.short).paint x),congrArg Sum.inl ((P.baseName_paint x).trans hx)⟩
  exact ⟨.inr c,rfl⟩

def colourEquiv := Equiv.ofBijective P.colourName ⟨P.colourName_inj,P.colourName_onto⟩

variable (tag : P.shape.Points (X := X) → P.shape.Palette)
  (ht : ∀ z, tag z=P.targetTag z)

theorem chart_iff (x y : P.shape.Points (X := X)) (p : Route P.shape.RawRays) :
    (P.shape.makeAtlas tag (P.checks_exact ht)).path x y p ↔
    P.run.oriented.atlas.path x y (Route.rename P.rayEquiv p) := by
  change p.valid P.shape.ends (tag x) (tag y) ↔ _
  rw [ht,ht]
  exact Route.rename_valid P.shape.ends P.run.oriented.atlas.graph P.rayEquiv P.colourEquiv.toEmbedding
    P.raw_src P.raw_dst _ _ _

theorem chart_choices (x y : P.shape.Points (X := X)) (p : Route P.shape.RawRays) :
    p ∈ (P.shape.makeAtlas tag (P.checks_exact ht)).choices x y ↔
    Route.rename P.rayEquiv p ∈ P.run.oriented.atlas.choices x y := by
  simp only [Atlas.choices,mem_filter,Route.rename_candidate,P.chart_iff tag ht]

#print axioms colourName_onto
#print axioms chart_choices
end Physical
end KiwiLean.R412.Routing.Diagram.Search
