import KiwiLean.R412.IntervalCut

/-!
# R412: the continuous coordinate on a finite interval forest

The supported union is compact. A closed value condition on the
chosen coordinate has compact preimage: a finite union of compact
subsets of the parametrizing intervals, even when endpoints
admit more than one representation.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X Y C : Type*} [MetricSpace Y]

namespace Diagram

variable {H : Diagram V E} {O : Host Y E} {p : V → Y} {e f k : E} {A S : Finset E}
  {u v : V} {s t : ℝ} {a b : Y}

def sheetSet (O : Host Y E) (A : Finset E) :=
  {y : Y | ∃ f ∈ A, ∃ t ∈ Set.Icc 0 (O.length f), y = O.atPos f t}

def reading (H : Diagram V E) (O : Host Y E) (A : Finset E) (e : E) (y : Y) :=
  if h : y ∈ sheetSet O A then H.rod A O.length e h.choose h.choose_spec.2.choose else 0

namespace Intrinsic

variable (B : H.Intrinsic O p) (h : H.Forest A) (he : e ∈ A)

include B h he

theorem read_at (hf : f ∈ A) (ht : t ∈ Set.Icc 0 (O.length f)) :
    H.reading O A e (O.atPos f t) = H.rod A O.length e f t := by
  have hh : O.atPos f t ∈ sheetSet O A := ⟨f,hf,t,ht,rfl⟩
  rw [reading,dite_eq_left hh]
  rcases B.aligned _ _ hh.choose_spec.2.choose_spec.1 f t ht
      hh.choose_spec.2.choose_spec.2.symm with ⟨h₁,h₂⟩|⟨u,h₁,h₂⟩
  · exact congrArg₂ (H.rod A O.length e) h₁ h₂
  exact (h.rod_tip he hh.choose_spec.1 h₁).trans (h.rod_tip he hf h₂).symm

theorem read_range (ha : a ∈ sheetSet O A) :
    H.reading O A e a ∈ Set.Icc 0 (O.length e) := by
  obtain ⟨f,hf,t,ht,rfl⟩ := ha
  rw [B.read_at h he hf ht]
  exact rod_valid (B.positive e).le ht

theorem read_inside (ha : a ∈ sheetSet O A)
    (ht : H.reading O A e a ∈ Set.Ioo 0 (O.length e)) :
    O.atPos e (H.reading O A e a) = a := by
  obtain ⟨f,hf,t,hf',rfl⟩ := ha
  rw [B.read_at h he hf hf'] at ht ⊢
  obtain ⟨rfl,h₁⟩ := rod_inside ht
  rw [h₁]

theorem read_continuous : ContinuousOn (H.reading O A e) (sheetSet O A) := by
  rw [continuousOn_iff_isClosed]
  intro U hu
  let T (f : E) := Set.Icc 0 (O.length f) ∩ H.rod A O.length e f ⁻¹' U
  refine ⟨⋃ f ∈ (A : Set E), O.atPos f '' T f,?_,?_⟩
  · apply IsCompact.isClosed
    apply A.finite_toSet.isCompact_biUnion
    intro f _
    exact (isCompact_Icc.inter_right (hu.preimage
      (H.rod_continuous A O.length e f))).image (O.lip f).continuous
  ext y
  simp only [Set.mem_inter_iff,Set.mem_preimage,Set.mem_iUnion,Finset.mem_coe,exists_prop]
  constructor
  · rintro ⟨hy,hq⟩
    refine ⟨?_,hq⟩
    obtain ⟨f,hf,t,ht,rfl⟩ := hq
    exact ⟨f,hf,t,⟨ht,by rwa [B.read_at h he hf ht] at hy⟩,rfl⟩
  rintro ⟨⟨f,hf,t,⟨ht,hv⟩,rfl⟩,hh⟩
  exact ⟨by rwa [B.read_at h he hf ht],hh⟩

end Intrinsic
end Diagram
end KiwiLean.R412.Routing
