import KiwiLean.R404.TriangularContourGeometry

/-! R404: deleting one vertex of a literal simple cycle leaves its
remaining path connected in the lattice graph. This is the cyclic
interval step needed to handle single contacts separately from
multiple-contact contour surgery. -/

noncomputable section

open Set
open scoped Classical

namespace KiwiLean.R404.Triangular

theorem walk_between_path_indices {n : ℕ} (u : Fin (n+1) → Site)
    (hu : ∀ i : Fin n, adjacent (u i.castSucc) (u i.succ)) {U : Set Site}
    {i j : Fin (n+1)} (hij : i ≤ j) (hU : ∀ k, i ≤ k → k ≤ j → u k ∈ U) :
    Walk U (u i) (u j) := by
  refine Fin.induction
    (motive := fun j => i ≤ j → (∀ k, i ≤ k → k ≤ j → u k ∈ U) → Walk U (u i) (u j)) ?_ ?_ j hij hU
  · intro h hU
    have he : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero h)
    simpa only [he] using (Walk.refl (hU i le_rfl h))
  · intro k ih h hU
    by_cases he : i = k.succ
    · simpa only [he] using (Walk.refl (hU i le_rfl h))
    · have h₁ : i.val ≤ k.val+1 := h
      have h₂ : i.val ≠ k.val+1 := fun he' => he (Fin.ext he')
      have hi : i ≤ k.castSucc := Nat.le_of_lt_succ (lt_of_le_of_ne h₁ h₂)
      have hk : k.castSucc ≤ k.succ := Nat.le_succ _
      exact (ih hi (fun a ha hka => hU a ha (hka.trans hk))).tail (hu k) (hU k.succ h le_rfl)

namespace LatticeCycle

variable (C : LatticeCycle)

theorem vertex_has_index_before_close {x : Site} (hx : x ∈ C.vertices) :
    ∃ i : Fin (C.order+1), C.vertex i.castSucc = x := by
  obtain ⟨j,rfl⟩ := hx
  refine Fin.lastCases ?_ (fun i => ⟨i,rfl⟩) j
  exact ⟨0,C.closes.symm⟩

theorem walk_delete_vertex {q x y : Site} (hq : q ∈ C.vertices)
    (hx : x ∈ C.vertices \ {q}) (hy : y ∈ C.vertices \ {q}) :
    Walk (C.vertices \ {q}) x y := by
  obtain ⟨k,hk⟩ := C.vertex_has_index_before_close hq
  obtain ⟨i,hi⟩ := C.vertex_has_index_before_close hx.1
  obtain ⟨j,hj⟩ := C.vertex_has_index_before_close hy.1
  have hiK : i.val ≠ k.val := by
    intro h
    exact hx.2 (hi.symm.trans (by rw [show i = k from Fin.ext h]; exact hk))
  have hjK : j.val ≠ k.val := by
    intro h
    exact hy.2 (hj.symm.trans (by rw [show j = k from Fin.ext h]; exact hk))
  let U := C.vertices \ ({q} : Set Site)
  have hbefore (a : Fin (C.order+2)) (ha : a.val < C.order+1) (haK : a.val ≠ k.val) :
      C.vertex a ∈ U := by
    refine ⟨⟨a,rfl⟩,?_⟩
    intro he
    let l : Fin (C.order+1) := ⟨a.val,ha⟩
    have hl : l.castSucc = a := Fin.ext rfl
    have hlK := C.simple (show C.vertex l.castSucc = C.vertex k.castSucc by rw [hl,hk]; exact he)
    exact haK (congrArg Fin.val hlK)
  rw [← hi,← hj]
  by_cases hk0 : k.val = 0
  · have hconn (a b : Fin (C.order+1)) (h : a ≤ b) (ha : a.val ≠ 0) :
        Walk U (C.vertex a.castSucc) (C.vertex b.castSucc) := by
      refine walk_between_path_indices C.vertex C.edge
        (show a.castSucc ≤ b.castSucc from h) (fun l h₁ h₂ => ?_)
      have hl₁ : a.val ≤ l.val := h₁
      have hl₂ : l.val ≤ b.val := h₂
      have hb := b.isLt
      exact hbefore l (by omega) (by omega)
    have hi0 : i.val ≠ 0 := by simpa only [hk0] using hiK
    have hj0 : j.val ≠ 0 := by simpa only [hk0] using hjK
    by_cases hij : i ≤ j
    · exact hconn i j hij hi0
    · exact (hconn j i (le_of_not_ge hij) hj0).symm
  · have hConn (a : Fin (C.order+1)) (ha : a.val ≠ k.val) :
        Walk U (C.vertex 0) (C.vertex a.castSucc) := by
      by_cases hal : a.val < k.val
      · refine walk_between_path_indices C.vertex C.edge (Fin.zero_le _) (fun l _ hl => ?_)
        have hl' : l.val ≤ a.val := hl
        have hk' := k.isLt
        exact hbefore l (by omega) (by omega)
      · have hkA : k.val < a.val := by omega
        have hwalk : Walk U (C.vertex a.castSucc) (C.vertex (Fin.last (C.order+1))) := by
          refine walk_between_path_indices C.vertex C.edge (Fin.le_last _) (fun l hl hl' => ?_)
          by_cases hlast : l = Fin.last (C.order+1)
          · rw [hlast,C.closes]
            exact hbefore 0 (by simp) (Ne.symm hk0)
          · have hl₁ : a.val ≤ l.val := hl
            have hl₂ : l.val ≤ C.order+1 := hl'
            have hh : l.val ≠ C.order+1 := fun he => hlast (Fin.ext he)
            exact hbefore l (by omega) (by omega)
        simpa only [C.closes] using hwalk.symm
    exact (hConn i hiK).symm.trans (hConn j hjK)

end LatticeCycle

#print axioms LatticeCycle.walk_delete_vertex

end KiwiLean.R404.Triangular
