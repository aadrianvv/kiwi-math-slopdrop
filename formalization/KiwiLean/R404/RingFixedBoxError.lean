import KiwiLean.R404.RingTruncatedContacts
import KiwiLean.R398.Dec23CriticalColorReversal
/-! # The loss bound at each individual pair of physical scales
At a fixed pair of radii the actual observation discrepancy of the four-color
panel is at most twice one plain arm probability, uniformly over even nonmeasurable side events. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RimRead
open MeasureTheory Set KiwiLean.R398 KiwiLean.R398.Arm
def axisArmEvent (c:Site) (a b:ℕ) : Set Config :=
 {w|across (openSites w) (boxAround c a) (boxAround c b)ᶜ}
theorem fixed_box_error (c:Site) (a b:ℕ) (sm:MeasurableSet (axisArmEvent c (a+1) b))
    (V C P Q S T:Set Site) (fit:C⊆boxAround c a) (G:Set Config):
    |(siteLaw critical).real (G∩{w|plainContactPanel V (openSites w) C P Q S T}) -
      (siteLaw critical).real (G∩{w|plainContactPanel (V∩boxAround c b) (openSites w) C P Q S T})| ≤
      2*(siteLaw critical).real (axisArmEvent c (a+1) b) := by
  let L:=siteLaw critical
  let Z:=axisArmEvent c (a+1) b
  let B:=Z∪flipColors⁻¹' Z
  let X:={w|plainContactPanel V (openSites w) C P Q S T}
  let Y:={w|plainContactPanel (V∩boxAround c b) (openSites w) C P Q S T}
  have eq (w:Config) (safe:w∉B) : w∈X ↔ w∈Y := by
    have pay {O:Set Site} (h:shoulderEscape O C (boxAround c b)):
        across O (boxAround c (a+1)) (boxAround c b)ᶜ := by
      obtain ⟨i,hi,j,hj,path⟩:=h
      exact ⟨i,shoulder_in_box fit hi,j,hj,path⟩
    apply truncate_plain_panel
    · exact fun h => safe (.inl (pay h))
    intro h
    apply safe; right
    change across (openSites (flipColors w)) _ _
    have flip:openSites (flipColors w)=(openSites w)ᶜ := by
      ext v;change (!w v=true) ↔ ¬w v=true;cases w v <;>decide
    rw [flip];exact pay h
  have cmp (X Y:Set Config) (yes:∀w∉B,w∈X → w∈Y) :
      L.real (G∩X)≤L.real (G∩Y)+L.real B := by
    refine (measureReal_mono (μ:=L) (s₂:=(G∩Y)∪B) ?_).trans (measureReal_union_le ..)
    intro w h
    by_cases hw:w∈B
    · exact .inr hw
    exact .inl ⟨h.1,yes w hw h.2⟩
  have bd:|L.real (G∩X)-L.real (G∩Y)|≤L.real B :=
    abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr (cmp X Y fun w h=>(eq w h).mp),
      sub_le_iff_le_add'.mpr (cmp Y X fun w h=>(eq w h).mpr)⟩
  have mp:MeasurePreserving flipColors L L:=⟨measurable_flipColors,criticalLaw_map_flip⟩
  have prob:=mp.measureReal_preimage sm.nullMeasurableSet
  exact bd.trans ((measureReal_union_le ..).trans_eq (by change L.real Z+L.real (flipColors⁻¹'Z)=2*L.real Z;rw [prob];ring))
#print axioms fixed_box_error
end KiwiLean.R404.Triangular.RimRead
