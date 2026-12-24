import KiwiLean.R404.Dec24CanonicalShieldBridgeRSW
import KiwiLean.R398.Dec23CriticalColorReversal

/-! Each finite canonical shield closed test is precisely an ordinary
rectangle crossing in the reflected color law. Horizontal long strips,
vertical joins and end caps all retain their literal supports. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory
open scoped Classical

def shieldRectX (k l : ℕ) (i : ShieldClosedIndex) : ℤ :=
  (shieldClosedCenter k i-shieldClosedHalfWidth i)*(l:ℤ)
def shieldRectY (l : ℕ) (i : ShieldClosedIndex) : ℤ :=
  if i.1=0 ∨ i.1=2 then 4*(l:ℤ) else -6*(l:ℤ)
def shieldRectW (l : ℕ) (i : ShieldClosedIndex) : ℕ := if i.1.val<2 then 4*l else 2*l
def shieldRectH (l : ℕ) (i : ShieldClosedIndex) : ℕ := if i.1.val<4 then 2*l else 12*l

theorem shieldClosedWindow_eq_axis (k l : ℕ) (i : ShieldClosedIndex) :
    shieldClosedWindow k l i = axisRectangle (shieldRectX k l i) (shieldRectY l i)
      (shieldRectW l i) (shieldRectH l i) := by
  rcases i with ⟨i,j⟩
  fin_cases i <;> ext z <;>
    simp [shieldClosedWindow,shieldRectX,shieldRectY,shieldRectW,shieldRectH,shieldClosedCenter,
      shieldClosedHalfWidth,shieldWindow,axisRectangle,Prod.le_def] <;> ring_nf <;> try tauto
  all_goals
    constructor
    · rintro ⟨h1,h2,h3,h4⟩
      exact ⟨⟨h1,h3⟩,h2,by linarith only [h4]⟩
    · rintro ⟨⟨h1,h3⟩,h2,h4⟩
      exact ⟨h1,h2,h3,by linarith only [h4]⟩

theorem closedStart_horizontal {k l : ℕ} {i : ShieldClosedIndex} (hi : i.1.val<2) :
    shieldClosedStart k l i = {x | x.1=shieldRectX k l i} := by
  simp [shieldClosedStart,shieldRectX,hi]

theorem closedEnd_horizontal {k l : ℕ} {i : ShieldClosedIndex} (hi : i.1.val<2) :
    shieldClosedEnd k l i = {x | x.1=shieldRectX k l i+(shieldRectW l i:ℤ)} := by
  simp only [shieldClosedEnd,hi,ite_eq_left,shieldRectW,shieldRectX,shieldClosedHalfWidth,Nat.cast_mul,Nat.cast_ofNat]
  congr 1
  funext z
  ring_nf

theorem closedStart_vertical {k l : ℕ} {i : ShieldClosedIndex} (hi : ¬ i.1.val<2) :
    shieldClosedStart k l i = {x | x.2=shieldRectY l i} := by
  rcases i with ⟨i,j⟩
  fin_cases i <;> simp_all [shieldClosedStart,shieldRectY]

theorem closedEnd_vertical {k l : ℕ} {i : ShieldClosedIndex} (hi : ¬ i.1.val<2) :
    shieldClosedEnd k l i = {x | x.2=shieldRectY l i+(shieldRectH l i:ℤ)} := by
  rcases i with ⟨i,j⟩
  fin_cases i <;> simp_all [shieldClosedEnd,shieldRectY,shieldRectH] <;> ring_nf

theorem literalShieldClosed_horizontal {k l : ℕ} {i : ShieldClosedIndex} (hi : i.1.val<2) :
    R398.flipColors ⁻¹' horizontalRect (shieldRectX k l i) (shieldRectY l i)
      (shieldRectW l i) (shieldRectH l i) = (literalShieldClosedTest k l i).event := by
  ext ω
  change (∃ x y : Site, x.1=shieldRectX k l i ∧ y.1=shieldRectX k l i+(shieldRectW l i:ℤ) ∧
      Walk (openSites (R398.flipColors ω) ∩ axisRectangle (shieldRectX k l i) (shieldRectY l i) (shieldRectW l i) (shieldRectH l i)) x y) ↔ _
  have he : openSites (R398.flipColors ω) ∩ axisRectangle (shieldRectX k l i) (shieldRectY l i) (shieldRectW l i) (shieldRectH l i) =
      {z | ω z=false ∧ z∈shieldClosedWindow k l i} := by
    rw [←shieldClosedWindow_eq_axis]; ext z; simp [openSites,R398.flipColors]
  rw [he]
  change _ ↔ ∃ x ∈ shieldClosedStart k l i, ∃ y ∈ shieldClosedEnd k l i,
    Walk {z | ω z=false ∧ z ∈ (↑(literalShieldClosedTest k l i).sites : Set Site)} x y
  have hw : (↑(literalShieldClosedTest k l i).sites : Set Site) = shieldClosedWindow k l i := by
    unfold literalShieldClosedTest; exact Set.Finite.coe_toFinset _
  rw [hw,closedStart_horizontal hi,closedEnd_horizontal hi]
  exact ⟨fun ⟨x,y,hx,hy,hW⟩ => ⟨x,hx,y,hy,hW⟩,fun ⟨x,hx,y,hy,hW⟩ => ⟨x,y,hx,hy,hW⟩⟩

theorem literalShieldClosed_vertical {k l : ℕ} {i : ShieldClosedIndex} (hi : ¬ i.1.val<2) :
    R398.flipColors ⁻¹' verticalRect (shieldRectX k l i) (shieldRectY l i)
      (shieldRectW l i) (shieldRectH l i) = (literalShieldClosedTest k l i).event := by
  ext ω
  change (∃ x y : Site, x.2=shieldRectY l i ∧ y.2=shieldRectY l i+(shieldRectH l i:ℤ) ∧
      Walk (openSites (R398.flipColors ω) ∩ axisRectangle (shieldRectX k l i) (shieldRectY l i) (shieldRectW l i) (shieldRectH l i)) x y) ↔ _
  have he : openSites (R398.flipColors ω) ∩ axisRectangle (shieldRectX k l i) (shieldRectY l i) (shieldRectW l i) (shieldRectH l i) =
      {z | ω z=false ∧ z∈shieldClosedWindow k l i} := by
    rw [←shieldClosedWindow_eq_axis]; ext z; simp [openSites,R398.flipColors]
  rw [he]
  change _ ↔ ∃ x ∈ shieldClosedStart k l i, ∃ y ∈ shieldClosedEnd k l i,
    Walk {z | ω z=false ∧ z ∈ (↑(literalShieldClosedTest k l i).sites : Set Site)} x y
  have hw : (↑(literalShieldClosedTest k l i).sites : Set Site) = shieldClosedWindow k l i := by
    unfold literalShieldClosedTest; exact Set.Finite.coe_toFinset _
  rw [hw,closedStart_vertical hi,closedEnd_vertical hi]
  exact ⟨fun ⟨x,y,hx,hy,hW⟩ => ⟨x,hx,y,hy,hW⟩,fun ⟨x,hx,y,hy,hW⟩ => ⟨x,y,hx,hy,hW⟩⟩

#print axioms literalShieldClosed_horizontal
#print axioms literalShieldClosed_vertical
end KiwiLean.R404.Triangular
end
