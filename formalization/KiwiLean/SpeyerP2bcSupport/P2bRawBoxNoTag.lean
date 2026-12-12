module

public import KiwiLean.SpeyerP2bcSupport.P2bRawBoxArrangement
public import KiwiLean.SpeyerP2bcSupport.P2bUnlabelledFibers
public import KiwiLean.SpeyerP2bcSupport.P2bEulerHalfOpenFiber

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate Filter Set Matroid
open scoped Classical Topology BigOperators
variable {n : ℕ}

def rawMixedDemand (M : Matroid (Fin n)) (w₁ w₂ l u : Fin n→ℝ)
    (F G : Finset (Bool×Fin n)) : Set (XSpace n) :=
  {p | p∈rawDemand M w₁ w₂ l u F ∧
    ∀ x∈G,x.2∉tropicalLabel M (if x.1 then w₁ else w₂) p}

theorem cons_replaces_zero (y : XSpace n) (x : ℝ) :
    Fin.cons x y = replaceTropicalCoordinate (Fin.cons (0:ℝ) y) 0 x := by
  funext i
  cases i using Fin.cases <;> simp [replaceTropicalCoordinate]

theorem raw_noTag_fiber (M : Matroid (Fin (n+1))) (w₁ w₂ l u : Fin (n+1)→ℝ)
    (hnl : M.IsNonloop 0)
    (hu₁ : ∀ i : Fin n,u i.succ+w₁ i.succ ≤ u 0+w₁ 0)
    (_hu₂ : ∀ i : Fin n,u i.succ+w₂ i.succ ≤ u 0+w₂ 0)
    (F G : Finset (Bool×Fin (n+1))) (h₁ : (true,0)∈G) (h₂ : (false,0)∈G)
    (y : XSpace n) :
    {t : ℝ | Fin.cons t y∈rawMixedDemand M w₁ w₂ l u F G}=∅ ∨
      ∃ a b, a < b ∧ {t : ℝ | Fin.cons t y∈rawMixedDemand M w₁ w₂ l u F G}=Ico a b := by
  let S : Set ℝ := {t : ℝ | Fin.cons t y∈rawMixedDemand M w₁ w₂ l u F G}
  by_cases hn : S.Nonempty
  · right
    obtain ⟨x,hx⟩ := hn
    let p : XSpace (n+1) := Fin.cons 0 y
    have H (w : Fin (n+1)→ℝ)
        (hh : (0 : Fin (n+1))∉tropicalLabel M w (Fin.cons x y)) :
        (0 : Fin (n+1))∈M.closure (M.E\{0}) := by
      have inside : (0 : Fin (n+1))∈M.closure (higherCoordinates M w (Fin.cons x y) 0) := by
        by_contra hn
        exact hh ⟨hnl.mem_ground,hn⟩
      rw [cons_replaces_zero,replaced_own_higher_coordinates] at inside
      exact M.closure_subset_closure (fun _ h=>h.1) inside
    have hx₁ : (0 : Fin (n+1))∉tropicalLabel M w₁ (Fin.cons x y) := hx.2 (true,0) h₁
    have hx₂ : (0 : Fin (n+1))∉tropicalLabel M w₂ (Fin.cons x y) := hx.2 (false,0) h₂
    obtain ⟨t₁,ht₁,nt₁⟩ := finite_spanning_threshold M (fun j=>p j+w₁ j) hnl (H w₁ hx₁)
    obtain ⟨t₂,ht₂,nt₂⟩ := finite_spanning_threshold M (fun j=>p j+w₂ j) hnl (H w₂ hx₂)
    let b := min (t₁-w₁ 0) (t₂-w₂ 0)
    have hxu : x < b := by
      apply lt_min
      · exact (unlabelled_fiber_is_open_ray M w₁ p hnl.mem_ground ht₁ nt₁ x).mp (cons_replaces_zero y x ▸ hx₁)
      · exact (unlabelled_fiber_is_open_ray M w₂ p hnl.mem_ground ht₂ nt₂ x).mp (cons_replaces_zero y x ▸ hx₂)
    have hb (w : Fin (n+1)→ℝ) (t : ℝ)
        (hw : ∀ i : Fin n,u i.succ+w i.succ ≤ u 0+w 0)
        (ht : (0 : Fin (n+1))∈M.closure {j | j∈M.E\{0} ∧ t≤p j+w j}) :
        t-w 0 ≤ u 0 := by
      by_contra! h
      have he : {j | j∈M.E\{0} ∧ t≤p j+w j}=∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro j hj
        cases j using Fin.cases with
        | zero => exact hj.1.2 rfl
        | succ k =>
          have hbox : y k≤u k.succ := (hx.1.1 k.succ).2
          have ht' : t≤y k+w k.succ := hj.2
          linarith [hw k]
      rw [he] at ht
      exact hnl.not_isLoop (isLoop_iff.mpr ht)
    have hbu : b≤u 0 := (min_le_left _ _).trans (hb w₁ t₁ hu₁ ht₁)
    have hxl : l 0 ≤ x := (hx.1.1 0).1
    refine ⟨l 0,b,hxl.trans_lt hxu,?_⟩
    ext z; constructor
    · intro hz
      have H₁ : (0 : Fin (n+1))∉tropicalLabel M w₁ (Fin.cons z y) := hz.2 (true,0) h₁
      have H₂ : (0 : Fin (n+1))∉tropicalLabel M w₂ (Fin.cons z y) := hz.2 (false,0) h₂
      refine ⟨(hz.1.1 0).1,lt_min
        ((unlabelled_fiber_is_open_ray M w₁ p hnl.mem_ground ht₁ nt₁ z).mp (cons_replaces_zero y z ▸ H₁))
        ((unlabelled_fiber_is_open_ray M w₂ p hnl.mem_ground ht₂ nt₂ z).mp (cons_replaces_zero y z ▸ H₂))⟩
    · intro hz
      have hzu : z < b := hz.2
      have H₁ : (0 : Fin (n+1))∉tropicalLabel M w₁ (Fin.cons z y) := by
        rw [cons_replaces_zero y z]
        exact (unlabelled_fiber_is_open_ray M w₁ p hnl.mem_ground ht₁ nt₁ z).mpr (hzu.trans_le (min_le_left _ _))
      have H₂ : (0 : Fin (n+1))∉tropicalLabel M w₂ (Fin.cons z y) := by
        rw [cons_replaces_zero y z]
        exact (unlabelled_fiber_is_open_ray M w₂ p hnl.mem_ground ht₂ nt₂ z).mpr (hzu.trans_le (min_le_right _ _))
      have W (i : Fin (n+1)) (v : Bool) :
          i∈tropicalLabel M (if v then w₁ else w₂) (Fin.cons z y) ↔
            i∈tropicalLabel M (if v then w₁ else w₂) (Fin.cons x y) := by
        by_cases hi : i=0
        · subst i
          cases v
          · exact iff_of_false H₂ hx₂
          · exact iff_of_false H₁ hx₁
        · rw [cons_replaces_zero y z,cons_replaces_zero y x]
          cases v
          · exact unlabelled_fiber_preserves_other_labels M w₂ p hi ht₂
              ((hzu.trans_le (min_le_right _ _)).le) ((hxu.trans_le (min_le_right _ _)).le)
          · exact unlabelled_fiber_preserves_other_labels M w₁ p hi ht₁
              ((hzu.trans_le (min_le_left _ _)).le) ((hxu.trans_le (min_le_left _ _)).le)
      refine ⟨⟨?_,fun a ha=>(W a.2 a.1).mpr (hx.1.2 a ha)⟩,fun a ha hz=>hx.2 a ha ((W a.2 a.1).mp hz)⟩
      intro i
      cases i using Fin.cases with
      | zero => exact ⟨hz.1,(hz.2.trans_le hbu).le⟩
      | succ i => exact hx.1.1 i.succ
  · exact Or.inl (not_nonempty_iff_eq_empty.mp hn)

#print axioms raw_noTag_fiber
end KiwiLean.Speyer.Structure.Cells
