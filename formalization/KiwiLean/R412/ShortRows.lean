import KiwiLean.R412.ShortArithmetic
import KiwiLean.R412.CoreSystem

/-!
# R412: the bit size of sparse rows

Bounds on the scalar budgets and number of labels suffice for all
rows of a level. The rows have no restriction on coincidences:
count multiplicities even when two label vertices coincide.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Adaptive.Tests
open Threshold

variable {ι J X I : Type*} {m b L : ℕ} {P : Tests ι m} {Q : Tests J m}

theorem ShortRows.merge (hp : P.ShortRows b) (hq : Q.ShortRows b) :
    (P.merge Q).ShortRows b := by
  rintro (i|j)
  · exact hp i
  · exact hq j

theorem short_each {F : ι → Tests J m} (h : ∀ i, (F i).ShortRows b) :
    (each F).ShortRows b := fun u => h u.1 u.2

theorem short_guard (p : Prop) [Decidable p] {r : SparseRow m} (h : r.short b) :
    (guard p r).short b := by
  by_cases hp : p
  · simpa only [guard,ite_eq_left hp] using h
  · rw [guard,ite_eq_right hp]
    exact ⟨Nat.zero_le _,Short.zero⟩

theorem ShortRows.protect (hp : P.ShortRows b) (p : Prop) [Decidable p] :
    (P.protect p).ShortRows b := fun i => short_guard p (hp i)

theorem short_between (u : J → Fin m) {l r : ℚ} (hl : Short b l) (hr : Short b r) :
    (between u l r).ShortRows b := by
  apply ShortRows.merge
  · exact fun _ => ⟨one_le_pow₀ (by norm_num),hl.neg⟩
  · exact fun _ => ⟨one_le_pow₀ (by norm_num),hr⟩

theorem short_box (hb : 3 ≤ 2^b) : (box m).ShortRows b := by
  have hh : Short b 2 := by simpa using Short.nat (b := b) (n := 2) (by omega)
  exact short_between _ hh.neg hh

theorem short_metric (f : X → X → Fin m) (hb : 3 ≤ 2^b) : (metric f).ShortRows b := by
  apply ShortRows.merge (short_between _ Short.zero Short.one)
  refine ShortRows.merge (fun _ => ⟨one_le_pow₀ (by norm_num),Short.zero⟩) ?_
  exact ShortRows.merge (fun _ => ⟨show 2 ≤ 2^b by omega,Short.zero⟩)
    (fun _ => ⟨hb,Short.zero⟩)

theorem short_edges (G : SimpleGraph X) (f : X → X → Fin m) {s : ℚ} (hs : Short b s) :
    (edges G f s).ShortRows b := by
  intro i
  apply short_guard
  exact ⟨one_le_pow₀ (by norm_num),by simpa only [one_div] using hs.inv⟩

theorem short_dominates (f g : X → X → Fin m) (hb : 3 ≤ 2^b) :
    (dominates f g).ShortRows b := fun _ => ⟨show 2 ≤ 2^b by omega,Short.zero⟩

theorem short_measures {A : Family I X} (f : X → X → Fin m) (z : I → X)
    {B : ℚ} (ha : A.labels.card ≤ 2^b) (h : Short b (L*B-A.labels.card)) :
    (measures A f z L B).ShortRows b :=
  fun _ => ⟨by simpa [measures] using ha,h⟩

theorem short_diam {A : Family I X} (f : X → X → Fin m) (u : I → Fin m)
    {T : ℚ} (ha : A.labels.card ≤ 2^b) (hb : 3 ≤ 2^b) (h : Short b (L*T)) :
    (diam A f u L T).ShortRows b := by
  rw [diam]
  apply ShortRows.merge (short_between _ Short.zero Short.one)
  apply ShortRows.merge
  · intro j
    apply short_guard
    exact ⟨show 2 ≤ 2^b by omega,Short.zero⟩
  · exact fun _ => ⟨by simpa using ha,h⟩

end KiwiLean.R412.Adaptive.Tests
