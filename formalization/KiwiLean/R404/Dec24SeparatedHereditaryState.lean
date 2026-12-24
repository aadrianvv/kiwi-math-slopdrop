import KiwiLean.R404.Dec24HereditaryRestriction
import Mathlib.Topology.Inseparable
/-! Passing from parametrized tests to their indistinguishability quotient does
not change the compact hereditary state space, including its hit/miss topology.
This prevents a hidden distinction between raw GPS quads and quads modulo
zero boundary distance. -/
noncomputable section
namespace KiwiLean.R404.GPSHereditary
open Set TopologicalSpace Topology SeparationQuotient
variable {X:Type*} [TopologicalSpace X] {r:X→X→Prop}

def quotientOrder (r:X→X→Prop) (op : IsOpen {p:X×X|r p.1 p.2}) : SeparationQuotient X → SeparationQuotient X → Prop :=
  SeparationQuotient.lift₂ r (fun _ _ _ _ ac bd=>propext ((ac.prod bd).mem_open_iff op))

def projectQuotient (op : IsOpen {p:X×X|r p.1 p.2}) (s:State r) : State (quotientOrder r op) where
  crossed := mk '' s.crossed
  closed := isClosedMap_mk _ s.closed
  lower := by
    rintro a _ h ⟨y,hy,rfl⟩
    obtain ⟨x,rfl⟩ := surjective_mk a
    exact ⟨x,s.lower (show r x y from h) hy,rfl⟩

def liftQuotient (op : IsOpen {p:X×X|r p.1 p.2}) (s:State (quotientOrder r op)) : State r :=
  restrictAlong mk continuous_mk (fun h=>h) s

theorem project_mk_iff (op : IsOpen {p:X×X|r p.1 p.2})(s:State r)(q:X) :
    mk q ∈ (projectQuotient op s).crossed ↔ q∈s.crossed := by
  change q∈mk ⁻¹' mk '' s.crossed ↔ _
  rw [preimage_image_mk_closed s.closed]

def separatedStateHomeomorph (op : IsOpen {p:X×X|r p.1 p.2}) : State r ≃ₜ State (quotientOrder r op) where
  toFun := projectQuotient op
  invFun := liftQuotient op
  left_inv := fun s=>State.ext_crossed (preimage_image_mk_closed s.closed)
  right_inv := fun s=>State.ext_crossed (surjective_mk.image_preimage s.crossed)
  continuous_toFun := by
    apply continuous_generateFrom_iff.mpr
    rintro U (⟨q,rfl⟩|⟨A,oa,rfl⟩)
    · obtain ⟨x,rfl⟩:=surjective_mk q
      have E : projectQuotient op ⁻¹' miss (mk x) = miss x := Set.ext (fun s=> not_congr (project_mk_iff op s x))
      rw [E];exact isOpen_miss _
    · have E : projectQuotient op ⁻¹' hit A = hit (mk ⁻¹' A) := by
        ext s
        constructor
        · rintro ⟨q,h,⟨x,hx,e⟩⟩
          exact ⟨x,(show mk x ∈ A by rw [e];exact h),hx⟩
        · rintro ⟨x,h,hx⟩
          exact ⟨mk x,h,mem_image_of_mem _ hx⟩
      rw [E];exact isOpen_hit (oa.preimage continuous_mk)
  continuous_invFun := by
    apply continuous_generateFrom_iff.mpr
    rintro U (⟨q,rfl⟩|⟨A,oa,rfl⟩)
    · exact isOpen_miss (r:=quotientOrder r op) (mk q)
    · have E : liftQuotient op ⁻¹' hit A = hit (mk '' A) := by
        ext s
        constructor
        · rintro ⟨x,h,c⟩
          exact ⟨mk x,mem_image_of_mem _ h,c⟩
        · rintro ⟨q,⟨x,h,e⟩,c⟩
          exact ⟨x,h,(show mk x ∈ s.crossed by rw [e];exact c)⟩
      rw [E];exact isOpen_hit (isOpenMap_mk A oa)
#print axioms separatedStateHomeomorph
end KiwiLean.R404.GPSHereditary
