import KiwiLean.R412.SearchRawSigns
import KiwiLean.R412.SearchCalibratedTrace
import KiwiLean.R412.AxisRows

/-! # Rejecting invalid projection rows before constructing a ruler
Finite natural and rational comparisons, not hidden reals, determine whether
the input has the endpoint, gap, range, and adjacency properties required by
the LP. A true row recovers the *entire* ruler, including its paired graph and
the forced-zero relation. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1536
open Finset
namespace KiwiLean.R412.Routing.Diagram.Search
open Adaptive
structure RulerRow (X : Type) (n D : ℕ) where
  left : X
  right : X
  radial : X → ℚ
  sites : Fin (n+1) → X
  pair : X → X → Bool
  tie : X → X → Bool
  norm : ℕ

namespace RulerRow
variable {X : Type} {n D : ℕ} (a : RulerRow X n D)

def Valid : Prop :=
  1 ≤ a.norm ∧ 0 < D ∧ a.sites 0 = a.left ∧ a.sites (Fin.last n) = a.right ∧
  a.radial a.left = 0 ∧ (∀ x, 0 ≤ a.radial x ∧ a.radial x ≤ a.radial a.right) ∧
  (∀ i : Fin n, 0 ≤ a.radial (a.sites i.succ) - a.radial (a.sites i.castSucc) ∧
    a.radial (a.sites i.succ) - a.radial (a.sites i.castSucc) ≤ 64*D) ∧
  (n ≤ 1 ∨ ∀ i : Fin n, 32*(D:ℚ) ≤ a.radial (a.sites i.succ) - a.radial (a.sites i.castSucc)) ∧
  (∀ x y, a.pair x y = true → a.pair y x = true) ∧ (∀ x, a.pair x x = false)

instance [Fintype X] [DecidableEq X] : Decidable a.Valid := by
  unfold Valid
  infer_instance

noncomputable def ruler (v : a.Valid) : Ruler X n D where
  left := a.left
  right := a.right
  ρ x := a.radial x
  site := a.sites
  paired := { Adj x y := a.pair x y = true, symm := ⟨v.2.2.2.2.2.2.2.2.1⟩,
              loopless := ⟨fun x h => Bool.false_ne_true <| (v.2.2.2.2.2.2.2.2.2 x).symm.trans h⟩ }
  tied x y := a.tie x y = true
  norm := a.norm
  norm_ge := by exact_mod_cast v.1
  hd := by exact_mod_cast v.2.1
  first := v.2.2.1
  last := v.2.2.2.1
  origin := by exact_mod_cast v.2.2.2.2.1
  bounds x := by exact_mod_cast v.2.2.2.2.2.1 x
  steps i := by exact_mod_cast v.2.2.2.2.2.2.1 i
  gaps := v.2.2.2.2.2.2.2.1.imp_right fun h i => by exact_mod_cast h i

/-- Executable finite validation; only this bit is needed on a rejected guess. -/
def accepts [Fintype X] [DecidableEq X] : Bool := decide a.Valid

noncomputable def decode [Fintype X] [DecidableEq X] : Option (Ruler X n D) :=
  if v : a.Valid then some (a.ruler v) else none

/-- Extensional comparison to a true ruler. Its numerical and relational
premises are the exact quantities recovered from the printed row. -/
structure Reads (b : Ruler X n D) : Prop where
  left : a.left = b.left
  right : a.right = b.right
  ρ : ∀ x, (a.radial x : ℝ) = b.ρ x
  site : a.sites = b.site
  paired : ∀ x y, a.pair x y = true ↔ b.paired.Adj x y
  tied : ∀ x y, a.tie x y = true ↔ b.tied x y
  norm : (a.norm:ℝ) = b.norm

theorem Reads.valid {a : RulerRow X n D} {b : Ruler X n D} (h : a.Reads b) : a.Valid := by
  refine ⟨?_,by exact_mod_cast b.hd,by rw [h.site,h.left,b.first],
    by rw [h.site,h.right,b.last],?_,?_,?_,?_,?_,?_⟩
  · exact_mod_cast (b.norm_ge.trans_eq h.norm.symm)
  · have hh : (a.radial a.left:ℝ) = 0 := by rw [h.ρ,h.left,b.origin]
    exact_mod_cast hh
  · intro x
    have hh := b.bounds x
    rw [← h.ρ,← h.right,← h.ρ] at hh
    exact_mod_cast hh
  · intro i
    have hh := b.steps i
    simp only [←h.site,←h.ρ] at hh
    exact_mod_cast hh
  · exact b.gaps.imp_right fun ht i => by
      have hh := ht i
      simp only [←h.site,←h.ρ] at hh
      exact_mod_cast hh
  · exact fun x y ha => (h.paired y x).mpr ((h.paired x y).mp ha).symm
  intro x
  cases hd : a.pair x x
  · rfl
  exact ((b.paired.loopless.irrefl x) ((h.paired x x).mp hd)).elim

theorem Reads.decode [Fintype X] [DecidableEq X] {a : RulerRow X n D} {b : Ruler X n D}
    (h : a.Reads b) : a.decode = some b := by
  rw [RulerRow.decode,dite_eq_left h.valid]
  apply congrArg some
  have pairEq : (a.ruler h.valid).paired = b.paired := by
    ext x y
    exact h.paired x y
  have tieEq : (a.ruler h.valid).tied = b.tied :=
    funext fun x => funext fun y => propext (h.tied x y)
  have agree (u v : Ruler X n D) (hl : u.left=v.left) (hr : u.right=v.right)
      (hρ : u.ρ=v.ρ) (hs : u.site=v.site) (hp : u.paired=v.paired) (ht : u.tied=v.tied)
      (hn : u.norm=v.norm) : u=v := by
    cases u
    cases v
    cases hl; cases hr; cases hρ; cases hs; cases hp; cases ht; cases hn
    rfl
  exact agree _ _ h.left h.right (funext h.ρ) h.site pairEq tieEq h.norm

theorem decode_cast [Fintype X] [DecidableEq X] {m : ℕ} (b : Ruler X m D) (hn : n=m)
    (hl : a.left=b.left) (hr : a.right=b.right) (hρ : ∀ x, (a.radial x:ℝ)=b.ρ x)
    (hs : ∀ i, a.sites i = b.site (i.cast (congrArg (·+1) hn)))
    (hp : ∀ x y, a.pair x y=true ↔ b.paired.Adj x y)
    (ht : ∀ x y, a.tie x y=true ↔ b.tied x y) (hnorm : (a.norm:ℝ)=b.norm) :
    a.decode = some (hn.symm ▸ b) := by
  cases hn
  exact Reads.decode ⟨hl,hr,hρ,funext hs,hp,ht,hnorm⟩

end RulerRow

namespace Shape
open Stretch.Cone.Run Spread
variable {X : Type} [Fintype X] [DecidableEq X] {h : ℕ} (b : Shape h)

def rowSteps (g : Adj X) (c : b.Clues X) (D : ℕ) (tag : b.Points (X := X) → b.Palette)
    (e : b.Cells) := ProjectionAxis.intervals (distanceUnit h b.level.val D)
      (b.routeLength g c (searchRadius h b.level.val D) tag e)

def rowRuler (g : Adj X) (xs : List X) (c : b.Clues X) (D : ℕ)
    (tag : b.Points (X := X) → b.Palette) (e : b.Cells) :
    RulerRow (b.Points (X := X)) (b.rowSteps g c D tag e) (distanceUnit h b.level.val D) where
  left := Sum.inr (b.ruledFrom e)
  right := Sum.inr (b.ruledTo e)
  radial := b.ruledAt g c (searchRadius h b.level.val D) tag e
  sites i := b.siteAt g xs c (searchRadius h b.level.val D) (distanceUnit h b.level.val D) tag e i.val
  pair x y := b.augmented g c x y && decide (b.active (tag x) e ∧ b.active (tag y) e)
  tie := b.localTied (distanceUnit h b.level.val D) tag
    (b.ruledAt g c (searchRadius h b.level.val D) tag) e
  norm := 1000000*extent h

end Shape

#print axioms RulerRow.Reads.decode
end KiwiLean.R412.Routing.Diagram.Search
