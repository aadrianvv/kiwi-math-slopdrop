import KiwiLean.R404.FillSolid
import KiwiLean.R404.FillPatch

/-! # Simultaneous solid squares at all the marked points -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Fill
open Set Filter MeasureTheory Clock GPSLocal GPSLocal.Splice GPSMarks Bridge
open scoped Classical
variable {w u v : Config} {i j x y : Site} {r b s t : ℕ} {a : Bool}
variable {W A B : Finset Site} {R γ : ℝ}

def coat (W : Finset Site) (r : ℕ) (u : Config) : Config :=
  fun z => if z ∈ clear W r then u z else
    decide (∃ i ∈ W, z ∈ boxAround i r ∧ u i = true)

theorem coat_empty (r : ℕ) (u : Config) : coat ∅ r u = u := by
  ext z
  simp [coat,clear]

theorem Clean.off (C : Clean A r b s t w) (hi : i ∈ A)
    (miss : i ∉ W) (sub : W ⊆ A) : boxAround i s ⊆ clear W r := by
  intro z hz j hj bad
  have ij : i ≠ j := by rintro rfl; exact miss hj
  have d := C.apart i hi j (sub hj) ij
  have e := latticeDist_triangle i z j
  rw [latticeDist_comm z j] at e
  have a : latticeDist i z ≤ s := hz
  have l : latticeDist j z ≤ r := bad
  have := C.rb
  have := C.bs
  omega

theorem Clean.single (C : Clean A r b s t w) (hi : i ∈ A)
    (miss : i ∉ W) (sub : W ⊆ A) :
    EqOn w (coat W r w) (boxAround i s) := by
  intro z hz
  have off := C.off hi miss sub hz
  simp only [coat,ite_eq_left off]

theorem Clean.add (C : Clean A r b s t w) (hi : i ∈ A) (miss : i ∉ W) (sub : W ⊆ A) :
    coat (insert i W) r w = solid i r (coat W r w) := by
  funext z
  by_cases near : z ∈ boxAround i r
  · have off := C.off hi miss sub (Nat.le_trans near
      ((Nat.lt_of_succ_lt C.rb).trans (Nat.lt_of_succ_lt C.bs)).le)
    have eq := C.single hi miss sub (x:=i) (by simp [boxAround,latticeDist_self])
    have cut : z ∉ clear (insert i W) r := fun h => h i (Finset.mem_insert_self _ _) near
    have iff : (∃ j ∈ insert i W, z ∈ boxAround j r ∧ w j = true) ↔ w i = true := by
      refine ⟨?_,fun h => ⟨i,Finset.mem_insert_self _ _,near,h⟩⟩
      rintro ⟨j,hj,hz,h⟩
      rcases Finset.mem_insert.mp hj with rfl|e
      · exact h
      exact False.elim (off j e hz)
    rw [solid,ite_eq_left near,← eq]
    simp only [coat,ite_eq_right cut,iff]
    cases w i <;> rfl
  have ok : z ∈ clear (insert i W) r ↔ z ∈ clear W r := by simp [clear,near]
  rw [solid,ite_eq_right near]
  simp [coat,ok,near]

theorem Clean.valid (C : Clean A r b s t w) (hi : i ∈ A) :
    safe (shiftConfig i w) r s := by
  have rb := C.rb
  have bs := C.bs
  have low := C.low i hi
  exact ⟨fun ⟨U⟩ => low.1 ⟨ArmMenger.clip_outer_bundle U rb.le (by omega)⟩,
    fun ⟨U⟩ => low.2 ⟨ArmMenger.clip_outer_bundle U rb.le (by omega)⟩⟩

theorem solid_move (wide : r+1 < s) (arms : physicalArms i s u)
    (ok : safe (shiftConfig i u) r s) : Move i r s u (solid i r u) := by
  have left := (physical_shift i 0 s u).mp (by simpa only [add_zero] using arms)
  refine ⟨wide,solid_same,?_⟩
  intro a l m hl hm
  rw [solid_shift]
  exact solid_rim wide left ok hl hm

theorem Clean.move (C : Clean A r b s t w) (hi : i ∈ A) (miss : i ∉ W) (sub : W ⊆ A) :
    Move i r s (coat W r w) (coat (insert i W) r w) := by
  rw [C.add hi miss sub]
  have eq := C.single hi miss sub
  have wide := C.rb.trans (Nat.lt_of_succ_lt C.bs)
  exact solid_move wide ((physical_congr (eq.mono sdiff_subset)).mp (C.arms i hi))
    (safe_congr eq le_rfl (C.valid hi))

#print axioms Clean.move
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Fill
