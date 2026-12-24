import KiwiLean.P25a.ColumnLemma

/-! R407, PATCHES §5. Failure of the uniform exterior palette supplies
arbitrarily long tagged lists with all data tuples distinct over a
finite exterior. Distinctions over that exterior are retained in finite
sublists, without naming the exterior in Ramsey extraction. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418
set_option autoImplicit false

variable {α : Type*} {G : GroupOn α} {n m k w : ℕ}

def BadList (G : GroupOn α) (k : ℕ) (V : Fin n → Fin (w+1) → α) : Prop :=
  Tagged G V k ∧ ∃ (I : ℚ ↪ α) (e : Fin n ↪o ℚ) (D : Finset α) (E : Finset ℚ),
    Carrier G I ∧ OrbitIndiscernibleOn G I (↑E : Set ℚ)ᶜ D ∧
    (∀ i, e i ∉ E ∧ marker V i = I (e i)) ∧
    ∀ i j, i ≠ j → ¬MatchOrbit G D (data V i) (data V j)

theorem BadList.move {V : Fin n → Fin (w+1) → α} {W : Fin m → Fin (w+1) → α}
    (h : BadList G k V) (b : Fin m ↪o Fin n) (g : G) (d : ∀ i j, g.val (V (b i) j) = W i j) :
    BadList G k W := by
  obtain ⟨tag,I,e,D,E,seq,ind,hit,sep⟩ := h
  refine ⟨tag.move b g d,_,b.trans e,D.map g.val.toEmbedding,E,seq.shift g,?_,?_,?_⟩
  · intro l p q hp hq
    obtain ⟨f,hf,ff,z⟩ := ind l p q hp hq
    refine ⟨_,(g*(⟨f,hf⟩ : G)*g⁻¹).property,?_,?_⟩
    · intro t ht
      obtain ⟨x,hx,rfl⟩ := mem_map.mp ht
      change g.val (f (g.val.symm (g.val x))) = g.val x
      rw [g.val.symm_apply_apply,ff x hx]
    · intro i
      change g.val (f (g.val.symm (g.val (I (p i))))) = g.val (I (q i))
      rw [g.val.symm_apply_apply]
      exact congrArg g.val (z i)
  · exact fun i => ⟨(hit _).1,(d i 0).symm.trans (congrArg g.val (hit _).2)⟩
  · rintro i j ne ⟨f,hf,ff,z⟩
    apply sep (b i) (b j) (b.injective.ne ne)
    refine ⟨_,(g⁻¹*(⟨f,hf⟩ : G)*g).property,?_,?_⟩
    · intro t ht
      exact g.val.symm_apply_eq.mpr (ff _ (mem_map_of_mem g.val.toEmbedding ht))
    · intro a
      change g.val.symm (f (g.val (V (b i) a.succ))) = V (b j) a.succ
      rw [g.val.symm_apply_eq,d,d]
      exact z a

theorem SequenceLaws.delete (H : SequenceLaws G) {I : ℚ ↪ α} (seq : Carrier G I)
    (D : Finset α) (out : ∀ y ∈ D, y ∉ PersistentPatch G I) :
    ∃ E : Finset ℚ, OrbitIndiscernibleOn G I (↑E : Set ℚ)ᶜ D := by
  apply finite_exterior_deletion I _ D out
  intro E T single
  have low (x : ℚ) : ∃ j ∈ (↑E : Set ℚ)ᶜ, j < x := by
    obtain ⟨j,hj,hE⟩ := ((Set.Iio_infinite x).sdiff E.finite_toSet).nonempty
    exact ⟨j,hE,hj⟩
  have high (x : ℚ) : ∃ j ∈ (↑E : Set ℚ)ᶜ, x < j := by
    obtain ⟨j,hj,hE⟩ := ((Set.Ioi_infinite x).sdiff E.finite_toSet).nonempty
    exact ⟨j,hE,hj⟩
  obtain ⟨j,jm,_⟩ := low 0
  exact H.trivial seq _ ⟨⟨j,jm⟩,fun x _ => ⟨low x,high x⟩⟩ T single

theorem bad_list_of_separation (H : SequenceLaws G) (cuts : ShortCuts G k)
    {I : ℚ ↪ α} (seq : Carrier G I) (D : Finset α) (out : ∀ y ∈ D, y ∉ PersistentPatch G I)
    (x : Fin n → PatchTuples (PersistentPatch G I) w)
    (sep : ∀ i j, i ≠ j → ¬MatchOrbit G D (x i).val (x j).val) :
    ∃ V : Fin n → Fin (w+1) → α, BadList G k V := by
  classical
  obtain ⟨E,ind⟩ := H.delete seq D out
  obtain ⟨A,hA,cA⟩ := E.finite_toSet.infinite_compl.exists_subset_card_eq n
  let e := A.orderEmbOfFin cA
  have he (i) : e i ∉ E := hA (A.orderEmbOfFin_mem cA i)
  let C (i : Fin n) (j : Fin w) := (H.cut seq ((x i).val j)).choose
  choose g t fix move side using fun i : Fin n => shift_data ind e he i (x i).val
    (x i).property (C i)
  let V (i : Fin n) : Fin (w+1) → α := Fin.cases (I (e i)) (fun j => (g i).val ((x i).val j))
  refine ⟨V,?_,I,e,D,E,seq,ind,fun i => ⟨he i,rfl⟩,?_⟩
  · intro i j
    exact track_shift (C i j) (cuts I seq _ ((x i).property j) (C i j)) (g i) rfl (t i)
      (move i) (fun u hu => (side i j).1 u hu.le) (side i j).2
  · intro i j ne h
    have same (a : Fin n) : MatchOrbit G D (x a).val (data V a) :=
      ⟨_,(g a).property,fix a,fun _ => rfl⟩
    exact sep i j ne ((same i).trans (h.trans (same j).symm))

theorem bad_limit [Infinite α] (H : SequenceLaws G) (cuts : ShortCuts G k)
    (o : ∀ n, Finite (TupleOrbits G α n)) (no : ¬ UniformPatches G) :
    ∃ (w : ℕ) (V : ℚ → Fin (w+1) → α), TI G V ∅ ∧ Tagged G V k ∧
      ∀ n (e : Fin n ↪o ℚ), BadList G k (V ∘ e) := by
  classical
  unfold UniformPatches at no
  push Not at no
  obtain ⟨w,unbounded⟩ := no
  have supply (n) : ∃ V : Fin n → Fin (w+1) → α, BadList G k V := by
    obtain ⟨I,seq,bad⟩ := unbounded n
    unfold PatchBound at bad
    push Not at bad
    obtain ⟨D,out,x,sep⟩ := bad
    exact bad_list_of_separation H cuts seq D out (fun i : Fin n => x i.castSucc)
      (fun i j ne => sep _ _ ((Fin.castSucc_injective n).ne ne))
  obtain ⟨V,ind,all⟩ := dense_em o (w+1) (fun _ v => BadList G k v)
    (fun _ _ _ g d h => h.move (OrderEmbedding.ofStrictMono id strictMono_id) g d)
    (fun _ _ _ e h => h.move e (1 : G) (fun _ _ => rfl)) supply
  exact ⟨w,V,ind,fun _ j => tracks_all (I := marker V) (Y := fun t => data V t j)
    (fun n e i => (all n e).1 i j) _,all⟩

#print axioms bad_limit
end KiwiLean.P25a
