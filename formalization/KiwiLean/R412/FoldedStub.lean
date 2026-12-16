import KiwiLean.R412.ForestMarch

/-!
# R412: the stub at a discarded short edge

Retained edges use one straight passage. A deleted edge uses its
half-length stub out and back, followed by a path in the short
forest. The clocks keep both the pre- and post-fold edge names.
Even in a loop the time is positive: only the detour can vanish.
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

structure Fold (H : Diagram V E) (w : E → ℝ) (S : Finset E) (h : ℕ)
    (T : Host Z E) (p : V → Z) : Prop where
  positive : ∀ e, 0 < w e
  size : S.card ≤ h
  start : ∀ e, T.atPos e 0 = p (H.src e)
  finish : ∀ e, e ∉ S \ H.priced w S → T.atPos e (T.length e) = p (H.dst e)
  length : ∀ e,
    T.length e = (if e ∈ S \ H.priced w S then w e / 2 else w e)/((h:ℝ)+1)

structure Passage (H : Diagram V E) (w : E → ℝ) (S : Finset E) (h : ℕ)
    (T : Host Z E) (p : V → Z) (e : E) where
  time : ℝ
  march : March T (p (H.src e)) (p (H.dst e)) time
  lower : w e/((h:ℝ)+1) ≤ time
  upper : time ≤ w e
  onto : march.Onto e
  localize : ∀ i ∈ march.pieces, i.1 = e ∨
    (e ∈ S ∧ i.1 ∈ S ∧ H.Linked S (H.src e) (H.src i.1))
  straight : e ∉ S → time = w e/((h:ℝ)+1) ∧ ∀ i t, march.coord i t = t

namespace Fold

variable {H : Diagram V E} {w : E → ℝ} {S : Finset E} {h : ℕ} {T : Host Z E}
  {p : V → Z} (B : H.Fold w S h T p)

include B

theorem positive_length (e : E) : 0 < T.length e := by
  have := B.positive e
  rw [B.length]
  split <;> positivity

theorem single (e : E) (he : e ∉ S \ H.priced w S) :
    Nonempty (H.Passage w S h T p e) := by
  have ht := B.length e
  rw [ite_eq_right he] at ht
  have hu : T.length e ≤ w e := by
    rw [ht]
    exact div_le_self (B.positive e).le (by simp)
  have hn := (B.positive_length e).le
  have go {x y : Z} (hx : x = T.atPos e 0) (hy : y = T.atPos e (T.length e)) :
      ∃ J : March T x y (T.length e), J.Onto e ∧ J.RunsOn {e} ∧ ∀ i t, J.coord i t = t := by
    subst x y
    exact ⟨_,March.direct_onto e hn,March.direct_support e hn,fun _ _ => rfl⟩
  obtain ⟨J,hJ,hR,ht'⟩ := go (B.start e).symm (B.finish e he).symm
  exact ⟨⟨_,J,ht.ge,hu,hJ,fun i hi => .inl (mem_singleton.mp (hR i hi)),
    fun _ => ⟨ht,ht'⟩⟩⟩

theorem detour (e : E) (he : e ∈ S) :
    ∃ A ⊆ H.priced w S, H.Visits A (H.src e) (H.dst e) ∧
      (∑ f ∈ A, T.length f) ≤ (h:ℝ)*w e/((h:ℝ)+1) := by
  obtain ⟨_,hs,hc⟩ := H.priced_spec w S
  obtain ⟨A,hA,hp,hb⟩ := (hc e he).detour (B.positive e).le
  refine ⟨A,hA,hp,?_⟩
  have hl (f : E) (hf : f ∈ A) : T.length f = w f / ((h:ℝ)+1) := by
    rw [B.length,ite_eq_right (fun h => (mem_sdiff.mp h).2 (hA hf))]
  rw [sum_congr rfl hl,← sum_div]
  exact div_le_div_of_nonneg_right (hb.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (card_le_card hs).trans B.size) (B.positive e).le)) (by positivity)

theorem discarded (e : E) (he : e ∈ S \ H.priced w S) :
    Nonempty (H.Passage w S h T p e) := by
  obtain ⟨hs,hn⟩ := mem_sdiff.mp he
  obtain ⟨A,hA,hp,hb⟩ := B.detour e hs
  obtain ⟨Q,hQ⟩ := hp.march T p (fun f hf =>
    ⟨(B.positive_length f).le,B.start f,B.finish f (fun h => (mem_sdiff.mp h).2 (hA hf))⟩)
  obtain ⟨J,hJ,ho⟩ := March.stub e (B.positive_length e).le
  obtain ⟨P,hP,hc⟩ := J.rebase (B.start e) (B.start e) e hJ ho
  have hd : Disjoint {e} A := disjoint_singleton_left.mpr fun h => hn (hA h)
  have ht : T.length e + T.length e = w e/((h:ℝ)+1) := by
    rw [B.length,ite_eq_left he]
    ring
  refine ⟨⟨_,P.join Q (hP.disjoint hQ hd),?_,?_,P.join_onto Q _ hc,?_,
    fun h => (h hs).elim⟩⟩
  · rw [ht]
    exact le_add_of_nonneg_right Q.nn
  · rw [ht]
    refine (add_le_add le_rfl hb).trans (le_of_eq ?_)
    field_simp
    ring
  intro i hi
  rcases mem_union.mp (hP.join hQ hd i hi) with hi|hi
  · exact .inl (mem_singleton.mp hi)
  have hAS := hA.trans (H.priced_spec w S).2.1
  exact .inr ⟨hs,hAS hi,(hp.reaches _ hi).mono hAS⟩

theorem arc (e : E) : Nonempty (H.Passage w S h T p e) := by
  by_cases he : e ∈ S \ H.priced w S
  · exact B.discarded e he
  exact B.single e he

end Fold
end Diagram
end KiwiLean.R412.Routing
