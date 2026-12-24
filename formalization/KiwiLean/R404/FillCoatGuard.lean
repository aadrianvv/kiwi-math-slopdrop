import KiwiLean.R404.FillAnnuli

/-! # The simultaneous tests are stable in both directions -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Fill
open Set Filter MeasureTheory Clock GPSLocal GPSLocal.Splice GPSMarks Bridge
open scoped Classical
variable {w u v : Config} {i j x y : Site} {r b s t : ℕ} {a : Bool}
variable {W A B : Finset Site} {R γ : ℝ}
open Snapshot

def transfers (E F : Set Config) (u v : Config) :=
  (u ∈ E → v ∈ F) ∧ (v ∈ E → u ∈ F)

theorem coat_guard (S : Finset Index) (k : ℕ) {p q : ℝ} (pos : 0 < p) (pq : p < q) (q1 : q < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ {A W B : Finset Site} {γ : ℝ} {r b s t n : ℕ} {w : Config},
      W.card ≤ k → W ⊆ A → Clean A r b s t w →
      (4/3 + 2*((s+r:ℕ):ℝ))/meshRadius n < c/2 →
      (∀ i ∈ A, ∀ z ∈ boxAround i s, cell ⌊γ*meshRadius n⌋₊ z = cell ⌊γ*meshRadius n⌋₊ i) →
      transfers (guard S B γ p n) (guard S B γ q n) w (coat W r w) := by
  induction k generalizing p q with
  | zero =>
    refine ⟨1,zero_lt_one,?_⟩
    intro A W B γ r b s t n w card _ _ _ _
    have empty : W = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero card)
    rw [empty,coat_empty]
    have sub : guard S B γ p n ⊆ guard S B γ q n := by
      unfold guard
      rw [test_preimage,test_preimage]
      exact preimage_mono (preimage_mono (monotone_tests S ⟨pos,pq.trans q1⟩ ⟨pos.trans pq,q1⟩ pq.le))
    exact ⟨fun h => sub h,fun h => sub h⟩
  | succ k ih =>
    obtain ⟨d,pd,dq⟩ := exists_between pq
    obtain ⟨a,ap,left⟩ := ih pos pd (dq.trans q1)
    obtain ⟨b,bp,right⟩ := ih (pos.trans pd) dq q1
    obtain ⟨c,cp,one⟩ := robust_move S pos pd (dq.trans q1)
    obtain ⟨e,ep,two⟩ := robust_move S (pos.trans pd) dq q1
    refine ⟨min (min a b) (min c e),lt_min (lt_min ap bp) (lt_min cp ep),?_⟩
    intro A W B γ r l s t n w card sub C fine single
    rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 2)] at fine
    simp only [lt_min_iff] at fine
    obtain ⟨⟨aa,bb⟩,cc,ee⟩ := fine
    rw [← lt_div_iff₀ (by norm_num : (0:ℝ) < 2)] at aa bb cc ee
    rcases W.eq_empty_or_nonempty with empty|⟨i,hi⟩
    · have h : W.card ≤ k := by simp [empty]
      rw [empty,coat_empty]
      have f := (left (B:=B) h sub C aa single).1
      have g := (right (B:=B) h sub C bb single).2
      exact ⟨g ∘ f,g ∘ f⟩
    let V := W.erase i
    have size : V.card ≤ k := by unfold V;rw [Finset.card_erase_of_mem hi];omega
    have sv : V ⊆ A := (Finset.erase_subset _ _).trans sub
    have H := C.move (sub hi) (Finset.notMem_erase i W) sv
    rw [Finset.insert_erase hi] at H
    exact ⟨fun h => two H ee (single i (sub hi)) ((left size sv C aa single).1 h),
      fun h => (right size sv C bb single).2 (one H.symm cc (single i (sub hi)) h)⟩

#print axioms coat_guard
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Fill
