module

public import KiwiLean.S0410.Basic
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace KiwiLean.S0410

def t (x y z : ℕ) : Triple := ⟨x,y,z⟩

def lowFacets : List Triple := [t 0 3 6, t 2 5 2, t 4 1 4, t 6 3 0]

def highFacets : List Triple := [t 0 0 9, t 2 2 5, t 2 5 2, t 5 2 2]

def lowH (q : ℕ) : ℕ := [1,3,6,10,15,21,23,17,10,4].getD q 0

def highH (q : ℕ) : ℕ := [1,3,6,10,15,21,23,19,10,4].getD q 0

def midH (q : ℕ) : ℕ := [1,3,6,10,15,21,23,18,10,4].getD q 0

theorem low_listProfile (q : ℕ) : listProfile lowFacets q = lowH q := by
  by_cases hq : q < 10
  · interval_cases q <;> decide +kernel
  · have hq9 : 9 < q := by omega
    have hzero : listProfile lowFacets q = 0 :=
      listProfile_eq_zero_of_degree_lt lowFacets q (by
        intro a ha
        simp [lowFacets] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> simp [t, Triple.degree] <;> omega)
    rw [hzero]
    have hnone : [1,3,6,10,15,21,23,17,10,4][q]? = none :=
      List.getElem?_eq_none_iff.mpr (by simp; omega)
    simp [lowH, List.getD_eq_getElem?_getD, hnone]

theorem high_listProfile (q : ℕ) : listProfile highFacets q = highH q := by
  by_cases hq : q < 10
  · interval_cases q <;> decide +kernel
  · have hq9 : 9 < q := by omega
    have hzero : listProfile highFacets q = 0 :=
      listProfile_eq_zero_of_degree_lt highFacets q (by
        intro a ha
        simp [highFacets] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> simp [t, Triple.degree] <;> omega)
    rw [hzero]
    have hnone : [1,3,6,10,15,21,23,19,10,4][q]? = none :=
      List.getElem?_eq_none_iff.mpr (by simp; omega)
    simp [highH, List.getD_eq_getElem?_getD, hnone]

theorem low_pure : PureO (n := 3) lowH := by
  classical
    refine ⟨9, (lowFacets.map Triple.toFun).toFinset, ?_, ?_, ?_⟩
    · simp [lowFacets]
    · intro a ha
      rw [List.mem_toFinset, List.mem_map] at ha
      rcases ha with ⟨b, hb, rfl⟩
      rw [Triple.toFun_degree]
      simp [lowFacets] at hb
      rcases hb with rfl | rfl | rfl | rfl <;> decide
    · intro q
      rw [divisorProfile_map_toFun]
      exact low_listProfile q

theorem high_pure : PureO (n := 3) highH := by
  classical
    refine ⟨9, (highFacets.map Triple.toFun).toFinset, ?_, ?_, ?_⟩
    · simp [highFacets]
    · intro a ha
      rw [List.mem_toFinset, List.mem_map] at ha
      rcases ha with ⟨b, hb, rfl⟩
      rw [Triple.toFun_degree]
      simp [highFacets] at hb
      rcases hb with rfl | rfl | rfl | rfl <;> decide
    · intro q
      rw [divisorProfile_map_toFun]
      exact high_listProfile q

#print axioms low_pure
#print axioms high_pure

end KiwiLean.S0410
