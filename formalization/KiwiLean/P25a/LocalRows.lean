import KiwiLean.P25a.ShiftData

/-! Recovering the properties of a limit pair from its finite sublists. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418
set_option autoImplicit false

variable {α : Type*} {G : GroupOn α} {I Y : ℚ → α} {m k : ℕ}

theorem cover_lists (a : ℚ) (p q : Fin m ↪o ℚ) (k : ℕ) :
    ∃ (n : ℕ) (e : Fin n ↪o ℚ) (i : Fin n) (r s : Fin m ↪o Fin n),
      k ≤ n ∧ e i = a ∧ (∀ j, e (r j) = p j) ∧ ∀ j, e (s j) = q j := by
  classical
  let L := (nonempty_orderEmbedding_of_finite_infinite (Fin k) ℚ).some
  let U := univ.map L.toEmbedding
  let T := insert a (univ.map p.toEmbedding ∪ univ.map q.toEmbedding ∪ U)
  let e := T.orderEmbOfFin rfl
  have eq : e '' Set.univ = (↑T : Set ℚ) := by
    rw [Set.image_univ]
    exact T.range_orderEmbOfFin rfl
  obtain ⟨i,_,hi⟩ := (show a ∈ e '' Set.univ by rw [eq]; exact mem_insert_self ..)
  have hp (j) : p j ∈ e '' Set.univ := by
    rw [eq]
    exact mem_insert_of_mem (mem_union_left _ (mem_union_left _
      (mem_map_of_mem p.toEmbedding (mem_univ j))))
  have hq (j) : q j ∈ e '' Set.univ := by
    rw [eq]
    exact mem_insert_of_mem (mem_union_left _ (mem_union_right _
      (mem_map_of_mem q.toEmbedding (mem_univ j))))
  obtain ⟨r,_,er⟩ := lift_list e p _ hp
  obtain ⟨s,_,es⟩ := lift_list e q _ hq
  have sub : U ⊆ T := fun _ h => mem_insert_of_mem (mem_union_right _ h)
  exact ⟨_,e,i,r,s,by simpa [U] using card_le_card sub,hi,er,es⟩

theorem tracks_all
    (h : ∀ n (e : Fin n ↪o ℚ) (i : Fin n), Tracks G (I ∘ e) (Y (e i)) i k) (a : ℚ) :
    Tracks G I (Y a) a k := by
  intro p q hp hq good
  obtain ⟨n,e,i,r,s,_,ei,er,es⟩ := cover_lists a p q 0
  have left (j) : r j < i := e.lt_iff_lt.mp (by rw [er,ei]; exact hp _)
  have right (j) : i < s j := e.lt_iff_lt.mp (by rw [es,ei]; exact hq _)
  apply h n e i r s left right
  rw [ei]
  apply transfer_ind (I := I) (1 : G) rfl e (fun _ => rfl) _ good
  rintro _ (⟨j,rfl⟩|⟨j,rfl⟩)
  · exact Or.inl ⟨j,(er j).symm⟩
  · exact Or.inr ⟨j,(es j).symm⟩

theorem quiet_all
    (h : ∀ n, k ≤ n → ∀ (e : Fin n ↪o ℚ) (i : Fin n),
      Quiet G (I ∘ e) (Y (e i)) {j | j ≠ i} k) (a : ℚ) :
    Quiet G I (Y a) {j | j ≠ a} k := by
  intro m le p q hp hq
  obtain ⟨n,e,i,r,s,kn,ei,er,es⟩ := cover_lists a p q k
  have left (j) : r j ≠ i := fun d => hp j ((er j).symm.trans ((congrArg e d).trans ei))
  have right (j) : s j ≠ i := fun d => hq j ((es j).symm.trans ((congrArg e d).trans ei))
  have mv := h n kn e i m le r s left right
  have a1 : (I ∘ e) ∘ r = I ∘ p := funext (fun j => congrArg I (er j))
  have a2 : (I ∘ e) ∘ s = I ∘ q := funext (fun j => congrArg I (es j))
  rwa [ei,a1,a2] at mv

theorem carrier_of_lists (laws : RowLaws G) (ind : OrbitIndiscernibleOn G I Set.univ ∅)
    (h : ∀ n (e : Fin n ↪o ℚ), ∃ (J : ℚ ↪ α) (p : Fin n ↪o ℚ),
      Carrier G J ∧ ∀ i, I (e i) = J (p i)) :
    ∃ J : ℚ ↪ α, (J : ℚ → α) = I ∧ Carrier G J := by
  have diff (a b : ℚ) (lt : a < b) : I a ≠ I b := by
    let e : Fin 2 ↪o ℚ := OrderEmbedding.ofStrictMono (fun i => if i = 0 then a else b) (by
      intro i j k
      have ei : i = 0 := by omega
      have ej : j = 1 := by omega
      simpa [ei,ej])
    obtain ⟨J,p,_,m⟩ := h 2 e
    exact fun eq => (show (0 : Fin 2) ≠ 1 by decide)
      (p.injective (J.injective ((m 0).symm.trans (eq.trans (m 1)))))
  let v : ℚ ↪ α := ⟨I,fun a b eq => le_antisymm (le_of_not_gt (fun h => diff _ _ h eq.symm))
    (le_of_not_gt (fun h => diff _ _ h eq))⟩
  refine ⟨v,rfl,?_⟩
  by_contra no
  have row := row_of_not_carrier (I := v) ind no
  let e := (nonempty_orderEmbedding_of_finite_infinite (Fin 4) ℚ).some
  obtain ⟨J,p,c,m⟩ := h 4 e
  exact laws.excludes_four row c p (fun i => ⟨e i,m i⟩)

#print axioms carrier_of_lists
#print axioms quiet_all
end KiwiLean.P25a
