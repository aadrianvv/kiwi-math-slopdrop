import KiwiLean.R412.CutRead
import Mathlib.Topology.Order.IntermediateValue

/-!
# R412: actual crossing of a projected subinterval

An adjacent pair strictly increasing in a coordinate traverses
the corresponding physical subinterval, including the endpoints
by closedness. This proves both the legwise length bound and the
geometric inclusion needed by the adaptive witness.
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

namespace Intrinsic

variable (B : H.Intrinsic O p) (h : H.Forest A) (he : e ∈ A)
  {T : Set Y} {G : SimpleGraph X} (F : Interpolation G Y) {x y : X}

include B h he

theorem read_crosses (hT : T ⊆ sheetSet O A) (ha : a ∈ T) (hb : b ∈ T)
    (ht : IsPreconnected T) (hc : IsClosed T)
    (hd : H.reading O A e a < H.reading O A e b) :
    ∀ q ∈ Set.Icc (H.reading O A e a) (H.reading O A e b), O.atPos e q ∈ T := by
  let f := H.reading O A e
  have hh : Set.Ioo (f a) (f b) ⊆ O.atPos e ⁻¹' T := by
    intro q hq
    have hu := ht.intermediate_value ha hb ((B.read_continuous h he).mono hT)
    obtain ⟨z,hz,rfl⟩ := hu (Set.Ioo_subset_Icc_self hq)
    have hl := (B.read_range h he (hT ha)).1.trans_lt hq.1
    have hr := hq.2.trans_le (B.read_range h he (hT hb)).2
    change O.atPos e _ ∈ T
    rwa [B.read_inside h he (hT hz) ⟨hl,hr⟩]
  have hu := closure_minimal hh (hc.preimage (O.lip e).continuous)
  rw [closure_Ioo hd.ne] at hu
  exact fun _ hq => hu hq

theorem arc_crosses (hxy : G.Adj x y) (ha : F.arc x y ⊆ sheetSet O A)
    (hd : H.reading O A e (F.send x) < H.reading O A e (F.send y)) :
    ∀ q ∈ Set.Icc (H.reading O A e (F.send x)) (H.reading O A e (F.send y)),
      O.atPos e q ∈ F.arc x y :=
  B.read_crosses h he ha (F.arc_start x y) (F.arc_end hxy) (F.arc_connected x y)
    (isCompact_Icc.image (F.speed x y).continuous).isClosed hd

end Intrinsic
end Diagram
end KiwiLean.R412.Routing
