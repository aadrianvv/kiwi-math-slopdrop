import KiwiLean.R404.TriangularContourGeometry
/-! # The two cyclic intervals of an actual lattice separator
The periodic enumeration is factored from Kiwi's TriangularShortcutClosedArms
so it can be used without assumptions of a rectangular observation window. -/
noncomputable section
namespace KiwiLean.R404.Triangular.LatticeCycle
open Set Function
open scoped Classical
def wallCv (C : LatticeCycle) (i : ℕ) : Site :=
  C.vertex (⟨i%(C.order+1),Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (C.order+1)).castSucc

theorem wallCv_period (C : LatticeCycle) (i : ℕ) : C.wallCv (i+(C.order+1)) = C.wallCv i := by
  unfold wallCv
  congr 2
  exact Fin.ext (Nat.add_mod_right _ _)

theorem wallCv_range (C : LatticeCycle) (x : Site) :
    x ∈ C.vertices ↔ ∃ k < C.order+1, C.wallCv k = x := by
  constructor
  · rintro ⟨i,rfl⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · refine ⟨0,Nat.succ_pos _,?_⟩
      rw [C.closes]
      rfl
    · refine ⟨j.val,j.isLt,?_⟩
      unfold wallCv
      congr 2
      exact Fin.ext (Nat.mod_eq_of_lt j.isLt)
  · rintro ⟨k,_,rfl⟩
    exact ⟨_,rfl⟩

theorem wallCv_mem (C : LatticeCycle) (k : ℕ) : C.wallCv k ∈ C.vertices := ⟨_,rfl⟩

theorem wallCv_adjacent (C : LatticeCycle) (k : ℕ) :
    adjacent (C.wallCv k) (C.wallCv (k+1)) := by
  let n := C.order+1
  let j := k%n
  have hn : 0 < n := Nat.succ_pos _
  have hj : j < n := Nat.mod_lt _ hn
  have hmod : (k+1)%n = (j+1)%n := by
    conv_lhs => rw [Nat.add_mod]
    conv_rhs => rw [Nat.add_mod]
    simp only [j,Nat.mod_mod]
  let i : Fin (C.order+1) := ⟨j,hj⟩
  have he := C.edge i
  have hsource : C.wallCv k = C.vertex i.castSucc := rfl
  by_cases h : j+1 < n
  · have htarget : C.wallCv (k+1) = C.vertex i.succ := by
      unfold wallCv
      congr 1
      apply Fin.ext
      change (k+1)%n = j+1
      exact hmod.trans (Nat.mod_eq_of_lt h)
    simpa only [hsource,htarget] using he
  · have hLast : j+1 = n := by omega
    have hEnd : i.succ = Fin.last (C.order+1) := Fin.ext hLast
    have htarget : C.wallCv (k+1) = C.vertex 0 := by
      unfold wallCv
      congr 1
      apply Fin.ext
      change (k+1)%n = 0
      rw [hmod,hLast,Nat.mod_self]
    rw [hEnd,C.closes] at he
    simpa only [hsource,htarget] using he

theorem wallCv_eq_of_same_period {C : LatticeCycle} {k a b : ℕ}
    (ha₁ : k ≤ a) (ha₂ : a < k+(C.order+1)) (hb₁ : k ≤ b) (hb₂ : b < k+(C.order+1))
    (h : C.wallCv a = C.wallCv b) : a = b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this hb₁ hb₂ ha₁ ha₂ h.symm (by omega)).symm
  have he : a ≡ b [MOD C.order+1] :=
    congrArg Fin.val (C.simple (show C.wallCv a = C.wallCv b from h))
  by_contra hn
  have hdvd := (Nat.modEq_iff_dvd' hab).mp he
  have hh := Nat.le_of_dvd (show 0 < b-a by omega) hdvd
  omega

theorem wallCv_walk_interval (C : LatticeCycle) {i j : ℕ} (hij : i ≤ j) :
    Walk (C.wallCv '' Icc i j) (C.wallCv i) (C.wallCv j) := by
  have h (k : ℕ) (hk : k ≤ j-i) : Walk (C.wallCv '' Icc i j) (C.wallCv i) (C.wallCv (i+k)) := by
    induction k with
    | zero =>
      rw [add_zero]
      exact Walk.refl (show C.wallCv i ∈ C.wallCv '' Icc i j from ⟨i,⟨le_rfl,hij⟩,rfl⟩)
    | succ k ih =>
      have hw := ih (by omega)
      have ht : C.wallCv (i+(k+1)) ∈ C.wallCv '' Icc i j := ⟨_,⟨by omega,by omega⟩,rfl⟩
      exact hw.tail (by simpa only [add_assoc] using C.wallCv_adjacent (i+k)) ht
  simpa only [Nat.add_sub_of_le hij] using h (j-i) le_rfl


#print axioms wallCv_eq_of_same_period
#print axioms wallCv_walk_interval
end KiwiLean.R404.Triangular.LatticeCycle
