import KiwiLean.R398.KSHexParity
import KiwiLean.R398.KSHexDomains

/-! # Exact bijection of domain colors and even honeycomb interfaces
The inverse integrates the zero-extended lattice two-color edge form, and
its additive constant is fixed by the actual connected exterior. This is
a cardinality-level statement with no planar curve decomposition premise. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex

open Set KiwiLean.R404.Triangular
open scoped BigOperators Classical
noncomputable section

def extColors {V : Set Site} (χ : V → ZMod 2) (s : Site) : ZMod 2 :=
  if h : s∈V then χ ⟨s,h⟩ else 0

theorem extColors_inside {V : Set Site} (χ : V → ZMod 2) {s : Site} (h : s∈V) :
    extColors χ s=χ ⟨s,h⟩ := by simp [extColors,h]

theorem extColors_outside {V : Set Site} (χ : V → ZMod 2) {s : Site} (h : s∉V) :
    extColors χ s=0 := by simp [extColors,h]

theorem bit_sub_eq_add (a b : ZMod 2) : a-b=a+b := by
  apply (sub_eq_iff_eq_add).mpr
  rw [add_assoc,ZModModule.add_self,add_zero]

def colorDiff {V : Set Site} (χ : V → ZMod 2) (e : Edge V) : ZMod 2 :=
  extColors χ (face₀ e.val.1) + extColors χ (face₁ e.val.1)

theorem colorDiff_full {V : Set Site} (χ : V → ZMod 2) (e : RawEdge) :
    fullBits (colorDiff χ) e = extColors χ (face₀ e.1) + extColors χ (face₁ e.1) := by
  by_cases h : Active V e.1
  · rw [fullBits_active _ h]
    rfl
  · obtain ⟨a,b⟩ := not_or.mp h
    rw [fullBits_inactive _ h,extColors_outside _ a,extColors_outside _ b,add_zero]

private theorem triple_bit_zero (a b c : ZMod 2) : (a+b)+(a+c)+(b+c)=0 := by
  calc
    _ = (a+a)+(b+b)+(c+c) := by abel
    _ = _ := by simp only [ZModModule.add_self]

theorem colorDiff_zero {V : Set Site} [Finite V] (χ : V → ZMod 2) :
    (graph V).boundary (colorDiff χ)=0 := by
  funext x
  cases hx : x.val with
  | inl t =>
    rw [tri_boundary hx,Fin.sum_univ_three]
    simp only [colorDiff_full,Pi.zero_apply]
    obtain ⟨s,o⟩ := t
    cases o
    · simpa [sideAt,face₀,face₁] using
        triple_bit_zero (extColors χ s) (extColors χ (s+east)) (extColors χ (s+north))
    · have h := triple_bit_zero (extColors χ (s+east+north))
        (extColors χ (s+north)) (extColors χ (s+east))
      simpa [sideAt,sideShift,face₀,face₁,add_left_comm,add_comm,add_assoc] using h
  | inr m =>
    have active : Active V m := by
      have hh := x.property
      rw [hx] at hh
      rcases hh with ⟨e,he⟩|⟨e,he⟩
      · cases he
      · have id := Sum.inr.inj he
        exact id ▸ e.property
    have eq : x=middleVertex active := Subtype.ext hx
    rw [eq,mid_boundary,Pi.zero_apply]
    exact ZModModule.add_self _

def colorLoop {V : Set Site} [Finite V] (χ : V → ZMod 2) : LoopFibre (graph V) 0 :=
  ⟨colorDiff χ,colorDiff_zero χ⟩

private theorem bit_cross_cancel (a b c d : ZMod 2) (h : a+b=c+d) : a-c=b-d := by
  simp only [bit_sub_eq_add]
  calc
    _ = a+b+b+c := by rw [add_assoc a b b,ZModModule.add_self,add_zero]
    _ = c+d+b+c := by rw [h]
    _ = (c+c)+(b+d) := by abel
    _ = _ := by rw [ZModModule.add_self,zero_add]

theorem colorDiff_injective {V : Set Site} {r : Site} (hr : r∉V) :
    Function.Injective (colorDiff (V := V)) := by
  intro χ ψ same
  funext x
  let D (z : Site) := extColors χ z-extColors ψ z
  have invariant (p q : Site) (h : adjacent p q) : D q-D p=0 := by
    obtain ⟨m,hm|hm⟩ := adjacent_faces h
    all_goals
      have equal : extColors χ (face₀ m)+extColors χ (face₁ m) =
          extColors ψ (face₀ m)+extColors ψ (face₁ m) := by
        rw [← colorDiff_full χ (m,false),← colorDiff_full ψ (m,false),same]
      apply sub_eq_zero.mpr
      rw [hm.1,hm.2] at equal
      dsimp [D]
      first
      | exact (bit_cross_cancel _ _ _ _ equal).symm
      | exact bit_cross_cancel _ _ _ _ equal
  have eq := eq_of_walk (P := D) (walk_all r x.val) (fun p _ q _ h => invariant p q h)
  dsimp [D] at eq
  rw [extColors_inside _ x.property,extColors_inside _ x.property,
    extColors_outside _ hr,extColors_outside _ hr,sub_zero] at eq
  exact sub_eq_zero.mp eq

def loopColors {V : Set Site} [Finite V] (r : Site) (ξ : LoopFibre (graph V) 0) : V → ZMod 2 :=
  fun x => evenPotential ξ x.val-evenPotential ξ r

theorem loopColors_extend {V : Set Site} [Finite V] {r : Site}
    (outside : ∀ x∉V, Walk Vᶜ x r) (ξ : LoopFibre (graph V) 0) (x : Site) :
    extColors (loopColors r ξ) x = evenPotential ξ x-evenPotential ξ r := by
  by_cases h : x∈V
  · rw [extColors_inside _ h]
    rfl
  · rw [extColors_outside _ h]
    symm
    apply sub_eq_zero.mpr
    symm
    exact eq_of_walk (outside x h) (fun p hp q hq edge => evenPotential_outside_step ξ hp hq edge)

theorem colorLoop_loopColors {V : Set Site} [Finite V] {r : Site} (outside : ∀ x∉V, Walk Vᶜ x r)
    (ξ : LoopFibre (graph V) 0) : colorLoop (loopColors r ξ)=ξ := by
  apply Subtype.ext
  funext e
  have b := fullBits_even ξ e.val.1 e.val.2
  rw [fullBits_active _ e.property] at b
  change colorDiff (loopColors r ξ) e=ξ.val e
  rw [colorDiff,loopColors_extend outside,loopColors_extend outside,b,← evenPotential_side]
  have z := ZModModule.add_self (evenPotential ξ r)
  calc
    _ = evenPotential ξ (face₁ e.val.1)-evenPotential ξ (face₀ e.val.1) := by
      simp only [bit_sub_eq_add]
      linear_combination z

def colorEvenEquiv {V : Set Site} [Finite V] (dom : Domain V) :
    (V → ZMod 2) ≃ LoopFibre (graph V) 0 := by
  let r := Classical.choose (exterior_root dom)
  have facts := Classical.choose_spec (exterior_root dom)
  exact Equiv.ofBijective colorLoop
    ⟨fun χ ψ h => colorDiff_injective facts.1 (congrArg Subtype.val h),
     fun ξ => ⟨loopColors r ξ,colorLoop_loopColors facts.2 ξ⟩⟩

/-- An arbitrary exact exterior coloring can be supplied as half-edge
offsets. The affine translation gives the fibre of its actual disorders,
with no assertion that a particular arc assignment has specified disorders. -/
def colorOffsetEquiv {V : Set Site} [Finite V] (dom : Domain V) (offset : Edge V → ZMod 2) :
    (V → ZMod 2) ≃ LoopFibre (graph V) ((graph V).boundary offset) :=
  (colorEvenEquiv dom).trans (toggleEquiv (graph V) offset (zero_add _))

theorem colorOffsetEquiv_bits {V : Set Site} [Finite V] (dom : Domain V) (offset : Edge V → ZMod 2)
    (χ : V → ZMod 2) : (colorOffsetEquiv dom offset χ).val = colorDiff χ+offset := rfl

#print axioms colorEvenEquiv
#print axioms colorOffsetEquiv_bits

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
