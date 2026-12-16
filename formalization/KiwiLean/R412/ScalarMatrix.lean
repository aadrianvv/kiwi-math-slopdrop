import KiwiLean.R412.OrderMatrix

/-!
# R412: the signed scalar rows

Conditional one-sided tests suffice for both sign equalities: the
unconditional absolute value bound gives the other inequality.
The jump tests range over ordered pairs, recovering both directions
from symmetry of the metric and of the paired graph.
-/

set_option autoImplicit false
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Adaptive.Tests

abbrev ScalarIndex (X : Type*) := X ⊕ X ⊕ X ⊕ X ⊕ (X × X) ⊕ (X × X) ⊕ (X × X)

variable {X : Type*} {m n b : ℕ} {D : ℝ} (R : Ruler X n D) (f : X → X → Fin m)
  (a : X) (v : X → Fin m)

def scalarMatrix (s : ℚ) : Tests (ScalarIndex X) m :=
  merge (fun x => ⟨[v x],[f a x],0⟩)
    (merge (fun x => ⟨[],[v x,f a x],0⟩)
      (merge (fun x => guard (R.before x a) ⟨[v x,f a x],[],0⟩)
        (merge (fun x => guard (R.before a x) ⟨[f a x],[v x],0⟩)
          (merge (fun p => ⟨[v p.1],[v p.2,f p.1 p.2,f p.1 p.2],0⟩)
            (merge (fun p => guard (R.before p.1 p.2) ⟨[v p.1],[v p.2],0⟩)
              (fun p => guard (R.paired.Adj p.1 p.2) ⟨[v p.1],[v p.2],1/s⟩))))))

theorem holds_scalarMatrix (s : ℚ) (w : Fin m → ℝ)
    (hs : ∀ x y, w (f x y) = w (f y x)) :
    (scalarMatrix R f a v s).Holds w ↔
      R.ScalarRows (fun x y => w (f x y)) s a (fun x => w (v x)) := by
  simp only [scalarMatrix,holds_merge]
  simp only [Holds,Prod.forall,valid_guard]
  simp [SparseRow.valid,cost,-one_div]
  constructor
  · rintro ⟨hu,hl,hn,hp,hj,hm,he⟩
    refine ⟨fun x => abs_le.mpr ⟨by linarith [hl x],hu x⟩,
      fun x h => by linarith [hn x h,hl x],fun x h => le_antisymm (hu x) (hp x h),
      fun x y => abs_le.mpr ⟨?_,?_⟩,hm,fun x y h => abs_le.mpr ⟨?_,sub_le_iff_le_add.mpr (he x y h)⟩⟩
    · linarith [hj y x,hs x y]
    · linarith [hj x y]
    · linarith [he y x h.symm]
  · intro h
    refine ⟨fun x => (abs_le.mp (h.bound x)).2,fun x => ?_,
      fun x he => ?_,fun x he => (h.pos x he).ge,fun x y => ?_,h.mono,
      fun x y he => sub_le_iff_le_add.mp (abs_le.mp (h.edge x y he)).2⟩
    · linarith [(abs_le.mp (h.bound x)).1]
    · linarith [h.neg x he]
    · linarith [(abs_le.mp (h.jump x y)).2]

theorem short_scalarMatrix {s : ℚ} (hs : Short b s) (hb : 4 ≤ 2^b) :
    (scalarMatrix R f a v s).ShortRows b := by
  have hh : 2 ≤ 2^b := by omega
  rw [scalarMatrix]
  apply ShortRows.merge (fun _ => ⟨hh,Short.zero⟩)
  apply ShortRows.merge (fun _ => ⟨hh,Short.zero⟩)
  apply ShortRows.merge
  · intro i
    apply short_guard
    exact ⟨hh,Short.zero⟩
  apply ShortRows.merge
  · intro i
    apply short_guard
    exact ⟨hh,Short.zero⟩
  apply ShortRows.merge (fun _ => ⟨hb,Short.zero⟩)
  apply ShortRows.merge
  · intro i
    apply short_guard
    exact ⟨hh,Short.zero⟩
  · intro i
    apply short_guard
    exact ⟨hh,by simpa only [one_div] using hs.inv⟩

end KiwiLean.R412.Adaptive.Tests
