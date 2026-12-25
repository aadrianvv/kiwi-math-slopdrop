import KiwiLean.R404.Dec25CorridorSeamOracle

/-! Vertices where a cutting rail meets an exterior wall, hole, or bank
may all be discarded at one ordinary one-arm cost per vertex, not one
cost per gate. This remains true if one of the observation banks itself
meets that wall: use whichever of the two ends of the crossing is far. -/
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Set
variable {ι κ : Type*}

def BankGap (P Q : Set Site) (wide : κ → Set Site) : Prop :=
  ∀ c a, a∈P → ∀z, z∈Q → a∉wide c ∨ z∉wide c

def CornerClear (W : Set Site) (small wide : κ → Set Site) : Prop :=
  ∀ c, ¬across W (small c) (wide c)ᶜ

theorem avoids_corner {W P Q : Set Site} {small wide : κ → Set Site}
    (gap : BankGap P Q wide) (clear : CornerClear W small wide)
    {a y z : Site} (ap : a∈P) (zq : z∈Q) (left : Walk W a y) (right : Walk W y z) :
    ∀ c,y∉small c := by
  intro c yc
  rcases gap c a ap z zq with far|far
  · exact clear c ⟨y,yc,a,far,left.symm⟩
  · exact clear c ⟨y,yc,z,far,right⟩

theorem covered_away_from_corners {D W P Q : Set Site} {small near : κ→Set Site}
    {patch : ι→Set Site} {side : ι→Bool} {lo hi : ℤ}
    (all : ∀ b x,x∈D → x.1=rail lo hi b →
      (∃j,side j=b ∧ x∈patch j) ∨ ∃ c,x∈small c)
    (gap : BankGap P Q near) (clear : CornerClear W small near) :
    ∀a∈P,∀z∈Q,∀b x,Walk (D∩W) a x → Walk (D∩W) x z →
      x.1=rail lo hi b → ∃j,side j=b ∧ x∈patch j := by
  intro a ap z zq b x w v onrail
  rcases all b x w.target_mem.1 onrail with ok|⟨c,bad⟩
  · exact ok
  · exact False.elim ((avoids_corner gap clear ap zq (w.mono inter_subset_right)
      (v.mono inter_subset_right) c) bad)

private theorem shrink_away {D D' W P Q : Set Site} {small near : κ→Set Site}
    (changed : ∀ x∈D,x∉D' → ∃c,x∈small c)
    (gap : BankGap P Q near) (clear : CornerClear W small near)
    (h : across (D∩W) P Q) : across (D'∩W) P Q := by
  obtain ⟨a,ap,z,zq,p⟩:=h
  have stay (y : Site) (w : Walk (D∩W) a y) : y∈D' := by
    by_contra miss
    obtain ⟨c,yc⟩:=changed y w.target_mem.1 miss
    have right:=w.symm.trans p
    exact (avoids_corner gap clear ap zq (w.mono inter_subset_right)
      (right.mono inter_subset_right) c) yc
  exact ⟨a,ap,z,zq,(p.restrict_of_component stay).mono (show ((D∩W)∩D') ⊆ D'∩W from fun _ hx=>⟨hx.2,hx.1.2⟩)⟩

/-- Corners can be rounded, enlarged, deleted, or filled simultaneously;
no assumption of independence between edits or the original paths. -/
theorem corner_edits {D D' W P Q : Set Site} {small near : κ→Set Site}
    (same : ∀ x,(∀c,x∉small c) → (x∈D ↔ x∈D'))
    (gap : BankGap P Q near) (clear : CornerClear W small near) :
    across (D∩W) P Q ↔ across (D'∩W) P Q := by
  classical
  constructor
  · apply shrink_away (gap:=gap) (clear:=clear)
    intro x h bad
    by_contra! no
    exact bad ((same x no).mp h)
  · apply shrink_away (gap:=gap) (clear:=clear)
    intro x h bad
    by_contra! no
    exact bad ((same x no).mpr h)

#print axioms avoids_corner
#print axioms corner_edits
#print axioms covered_away_from_corners
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
