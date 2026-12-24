import KiwiLean.R412.UsedDouble
import KiwiLean.R412.Submetric

/-! Midpoint refinement in the very same intrinsic metric. The
first cut can therefore enforce at least two used edges without
changing the distortion or discarding parts of the interpolation. -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive
namespace Diagram

variable {V E Z : Type*} {H : Diagram V E}

theorem Whole.bisect [Fintype E] (hH : H.Whole) : H.bisect.Whole := by
  intro u v P stable
  let Q : V → Prop := fun x => P (.inl x)
  have f (e : E) : Q (H.src e) ↔ P (.inr e) := stable (e,false) (mem_univ _)
  have g (e : E) : P (.inr e) ↔ Q (H.dst e) := stable (e,true) (mem_univ _)
  have fixed : H.Stable univ Q := fun e _ => (f e).trans (g e)
  let w : V ⊕ E → V := Sum.elim id H.src
  have eq (x : V ⊕ E) : P x ↔ Q (w x) := by
    rcases x with x|e
    · exact Iff.rfl
    · exact (f e).symm
  exact (eq u).trans ((hH (w u) (w v) Q fixed).trans (eq v).symm)

def halfOffset (w : E → ℝ) (i : E × Bool) :=
  if i.2 then w i.1/2 else 0

def halfArcs (w : E → ℝ) (positive : ∀ i, 0<w i) : Subarcs w (E × Bool) where
  edge := Prod.fst
  offset := halfOffset w
  length i := w i.1/2
  positive i := by linarith [positive i.1]
  low := by
    rintro ⟨e,b⟩
    cases b
    · exact le_rfl
    · change 0 ≤ w e/2
      linarith [positive e]
  high := by
    rintro ⟨e,b⟩
    cases b
    · change 0+w e/2 ≤ w e
      linarith [positive e]
    · change w e/2+w e/2 ≤ w e
      linarith
  cover e s hs := by
    rcases le_total s (w e/2) with h|h
    · refine ⟨(e,false),rfl,?_⟩
      change s-0∈Set.Icc 0 (w e/2)
      rw [sub_zero]
      exact ⟨hs.1,h⟩
    · exact ⟨(e,true),rfl,by
        change s-w e/2∈Set.Icc 0 (w e/2)
        exact ⟨sub_nonneg.mpr h,by linarith [hs.2]⟩⟩

section Metric

variable [MetricSpace Z] {O : Host Z E} {p : V → Z}
    (A : H.Intrinsic O p)

def halfPoint : V ⊕ E → Z
  | .inl v => p v
  | .inr e => O.atPos e (O.length e/2)

theorem half_crosses (e : E) :
    (halfArcs O.length A.positive).Crosses O.atPos e 0 (O.length e) := by
  let L := halfArcs O.length A.positive
  have hl : L.Crosses O.atPos e 0 (O.length e/2) := by
    have H := L.crosses O.atPos (e,false)
    change L.Crosses O.atPos e 0 (0+O.length e/2) at H
    simpa only [zero_add] using H
  have hr : L.Crosses O.atPos e (O.length e/2) (O.length e) := by
    have H := L.crosses O.atPos (e,true)
    change L.Crosses O.atPos e (O.length e/2) (O.length e/2+O.length e/2) at H
    rwa [show O.length e/2+O.length e/2=O.length e by ring] at H
  exact hl.join hr (by linarith [A.positive e]) (by linarith [A.positive e])

theorem half_aligned :
    let L := halfArcs O.length A.positive
    H.bisect.Aligned L.length (L.atPos O.atPos) := by
  let L := halfArcs O.length A.positive
  refine L.aligned (K:=H.bisect) A Sum.inl ?_ ?_
  · rintro ⟨e,b⟩ s hs ⟨f,c⟩ t ht eq he
    change e=f at eq
    subst f
    have I : 0≤s ∧ s≤O.length e/2 := hs
    have J : 0≤t ∧ t≤O.length e/2 := ht
    cases b <;> cases c
    · exact .inl ⟨rfl,by change (0:ℝ)+s=0+t at he; linarith⟩
    · change 0+s=O.length e/2+t at he
      exact .inr ⟨.inr e,.inr ⟨by change s=O.length e/2;linarith [I.2,J.1],rfl⟩,
        .inl ⟨by linarith [he,I.2,J.1],rfl⟩⟩
    · change O.length e/2+s=0+t at he
      exact .inr ⟨.inr e,.inl ⟨by linarith [he,J.2,I.1],rfl⟩,
        .inr ⟨by change t=O.length e/2;linarith [J.2,I.1],rfl⟩⟩
    · exact .inl ⟨rfl,by change O.length e/2+s=O.length e/2+t at he;linarith⟩
  · rintro ⟨e,b⟩ s hs u h
    have I : 0≤s ∧ s≤O.length e/2 := hs
    rcases h with ⟨hz,rfl⟩|⟨hf,rfl⟩
    · cases b
      · exact .inl ⟨by change 0+s=0 at hz;linarith,rfl⟩
      · have p := A.positive e
        change O.length e/2+s=0 at hz
        linarith [I.1]
    · cases b
      · have p := A.positive e
        change 0+s=O.length e at hf
        linarith [I.2]
      · exact .inr ⟨by change O.length e/2+s=O.length e at hf; change s=O.length e/2; linarith,rfl⟩

include A in
theorem Intrinsic.bisect [Fintype E] :
    ∃ B : Host Z (E×Bool), H.bisect.Intrinsic B (halfPoint (O:=O) (p:=p)) := by
  let L := halfArcs O.length A.positive
  obtain ⟨B,_,_,hB⟩ := L.refine_host (K:=H.bisect) A (halfPoint (O:=O) (p:=p))
    (by rintro ⟨e,b⟩; cases b
        · change O.atPos e (0+0)=_
          rw [add_zero]
          exact A.start e
        · change O.atPos e (O.length e/2+0)=O.atPos e (O.length e/2)
          rw [add_zero])
    (by rintro ⟨e,b⟩; cases b
        · change O.atPos e (0+O.length e/2)=O.atPos e (O.length e/2)
          rw [zero_add]
        · change O.atPos e (O.length e/2+O.length e/2)=p (H.dst e)
          rw [show O.length e/2+O.length e/2=O.length e by ring]
          exact A.finish e)
    (half_aligned A) (half_crosses A)
  exact ⟨B,hB⟩

end Metric

#print axioms Whole.bisect
#print axioms Intrinsic.bisect

end Diagram
end KiwiLean.R412.Routing

