import KiwiLean.R412.StubTarget
import KiwiLean.R412.MonotoneTracks

/-!
# R412: the old sample below a new endpoint

If the observed piece belongs to a short edge, keep the old
sample itself in the correct short component. A long piece is
straight, so its closeness to an endpoint can be charged in the
original metric by undoing the uniform change of scale.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X Y Z : Type*} [MetricSpace Y] [MetricSpace Z]

namespace Diagram

theorem Fold.retained {H : Diagram V E} {w : E → ℝ} {S : Finset E} {h : ℕ}
    {T : Host Z E} {p : V → Z} (L : H.Fold w S h T p) {e : E} (he : e ∉ S) :
    T.length e = w e/((h:ℝ)+1) := by
  rw [L.length,ite_eq_right (fun k => he (mem_sdiff.mp k).1)]

theorem unscale {h : ℕ} {a b d : ℝ} (he : |a/((h:ℝ)+1) - b/((h:ℝ)+1)| ≤ d) :
    |a-b| ≤ d*((h:ℝ)+1) := by
  have hh : 0 < (h:ℝ)+1 := by positivity
  rwa [← sub_div,abs_div,abs_of_pos hh,div_le_iff₀ hh] at he

namespace Bent.Slot

variable {H : Diagram V E} {O : Host Y E} {q : V → Y} {S : Finset E} {h : ℕ}
  {T : Host Z E} {p : V → Z} {G : SimpleGraph X}
  {R : Finset E} {F : Interpolation G Y} {B : H.Bent O S h T p} {D : ℝ} {x y : X}
  (u : B.Slot F x) (v : B.Slot F y)
  (A : H.Intrinsic O q) (L : H.Fold O.length S h T p)

theorem touches (hs : u.old ∈ S) : Spread.Touches H O q F S (H.src u.old) x :=
  .inr ⟨_,hs,.inl rfl,u.atOld,u.onOld,by rw [u.before,dist_self]; norm_num⟩

theorem short_tip {c : V ⊕ R} {a : ℝ}
    (hu : (H.stub R).Tip T.length u.face.1 a c) (hs : u.old ∈ S) :
    H.Linked S (H.src u.old) (H.home R c) := by
  obtain ⟨hf,hc⟩ := u.short hs
  rcases hu with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact hc
  rw [H.home_destination]
  split
  · exact hc
  exact hc.trans (.edge hf)

include A L

theorem long_tip {c : V ⊕ R} {a : ℝ} (hr : R ⊆ S)
    (hu : (H.stub R).Tip T.length u.face.1 a c) (hs : u.old ∉ S) :
    ∃ b, H.Tip O.length u.old b (H.home R c) ∧ a = b/((h:ℝ)+1) := by
  rw [(u.long A hs).1] at hu
  rcases hu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨0,.inl ⟨rfl,rfl⟩,(zero_div _).symm⟩
  rw [H.stub_old R (fun h => hs (hr h))]
  exact ⟨_,.inr ⟨rfl,rfl⟩,L.retained hs⟩

theorem approach {c : V ⊕ R} {a : ℝ} (hr : R ⊆ S)
    (hd : 0 ≤ D) (hinv : ∀ i j, gd G i j ≤ D*dist (F.send i) (F.send j))
    (hu : (H.stub R).Tip T.length u.face.1 a c) (ha : |u.atNew-a| ≤ 11) :
    ∃ i j, H.Linked S j (H.home R c) ∧ Spread.Touches H O q F S j i ∧
      gd G x i ≤ D*(11*((h:ℝ)+1)+1) := by
  by_cases hs : u.old ∈ S
  · exact ⟨x,_,u.short_tip hu hs,u.touches hs,by rw [gd_self]; positivity⟩
  obtain ⟨b,hb,hb'⟩ := u.long_tip A L hr hu hs
  rw [(u.long A hs).2,hb'] at ha
  obtain ⟨i,hi⟩ := Spread.sample F (q (H.home R c))
  refine ⟨i,_,.refl _,.inl hi,(hinv _ _).trans (mul_le_mul_of_nonneg_left ?_ hd)⟩
  have hl := lipschitzWith_iff_dist_le_mul.mp (O.lip u.old) u.atOld b
  rw [NNReal.coe_one,one_mul,Real.dist_eq,A.at_tip hb,← u.before] at hl
  rw [dist_comm] at hi
  exact (dist_triangle _ _ _).trans (add_le_add (hl.trans (unscale ha)) hi)

end Bent.Slot
end Diagram
end KiwiLean.R412.Routing
