module

public import KiwiLean.P26a.ConeRigidity

public section

/-!
# Gluing rigid stars

A trivial motion is determined by its values on m generic points in
dimension m. At the coordinate vectors the diagonal equations determine
the translation and the other equations determine the skew part. The
generic-rank comparison then proves the same uniqueness at generic
points. Apply this to overlaps along a path in the graph.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.RigidityMatrix

open RankTransfer

variable {V : Type*} {m : ℕ} {E : V → V → Prop}

private noncomputable def sample (m : ℕ) (v i : Fin m) : ℝ := if i = v then 1 else 0

private theorem sample_ker (q : V → Fin m → ℝ) :
    (trivialMap (sample m)).ker ≤ (trivialMap q).ker := by
  intro c hc
  have eq (v i : Fin m) : c (i, none) + (c (i, some v) - c (v, some i)) = 0 := by
    have e := congrFun (LinearMap.mem_ker.mp hc) (v,i)
    simpa [trivialMap, sample] using e
  have b (i : Fin m) : c (i, none) = 0 := by simpa using eq i i
  have s (i j : Fin m) : c (i, some j) - c (j, some i) = 0 := by
    simpa only [b i, zero_add] using eq j i
  apply LinearMap.mem_ker.mpr
  funext x
  simp [trivialMap, b, s]

private theorem sample_generic {p : Fin m → Fin m → ℝ} (h : Generic p) :
    (trivialMap p).ker ≤ (trivialMap (sample m)).ker := by
  let A := MvPolynomial (Fin m × Fin m) ℚ
  let X : Fin m → Fin m → A := fun v i => MvPolynomial.X (v, i)
  let f : A →+* ℝ :=
    (MvPolynomial.aeval (fun x : Fin m × Fin m => sample m x.1 x.2)).toRingHom
  let g : A →+* ℝ := (MvPolynomial.aeval (fun x : Fin m × Fin m => p x.1 x.2)).toRingHom
  have hg : Function.Injective g := algebraicIndependent_iff_injective_aeval.mp h
  have fp : (fun v i => f (X v i)) = sample m := by
    funext v i
    exact MvPolynomial.aeval_X _ _
  have gq : (fun v i => g (X v i)) = p := by
    funext v i
    exact MvPolynomial.aeval_X _ _
  have rank := range_le f g hg (trivialMap X) (trivialMap (sample m)) (trivialMap p)
    (by intro x; rw [trivialMap_map, fp]) (by intro x; rw [trivialMap_map, gq])
  have ra := (trivialMap (sample m)).finrank_range_add_finrank_ker
  have rb := (trivialMap p).finrank_range_add_finrank_ker
  exact (Submodule.eq_of_le_of_finrank_le (sample_ker p) (by omega)).ge

/-- Two trivial motions agreeing at m distinct generic points coincide. -/
theorem Generic.unique {p : V → Fin m → ℝ} (h : Generic p)
    (f : Fin m ↪ V) {a b : Parameters m → ℝ}
    (eq : ∀ v i, trivialMap p a (f v, i) = trivialMap p b (f v, i)) :
    trivialMap p a = trivialMap p b := by
  have hg := h.restrict f f.injective id Function.injective_id
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker]
  apply sample_ker p
  apply sample_generic hg
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
  funext x
  exact eq x.1 x.2

@[expose] def Adjacent (E : V → V → Prop) (v w : V) : Prop := v = w ∨ E v w

@[expose] def Overlap (E : V → V → Prop) (m : ℕ) : Prop :=
  ∀ v w, E v w → ∃ f : Fin m ↪ V, ∀ i, Adjacent E v (f i) ∧ Adjacent E w (f i)

@[expose] def Connected (E : V → V → Prop) : Prop :=
  ∀ v w, Relation.ReflTransGen E v w

/-- A motion that is trivial on every closed neighborhood is trivial
globally, provided adjacent neighborhoods have sufficient overlap. -/
theorem Generic.glue {p : V → Fin m → ℝ} (h : Generic p)
    (conn : Connected E) (overlap : Overlap E m)
    (u : V → Fin m → ℝ)
    (reps : ∀ v, ∃ c, ∀ w, Adjacent E v w → ∀ i, trivialMap p c (w, i) = u w i) :
    ∃ c, ∀ w i, trivialMap p c (w, i) = u w i := by
  choose c hc using reps
  have path (v w : V) : trivialMap p (c v) = trivialMap p (c w) := by
    induction conn v w with
    | refl => rfl
    | @tail x y _ exy ih =>
      obtain ⟨f, hf⟩ := overlap x y exy
      apply ih.trans
      apply h.unique f
      intro k i
      rw [hc _ _ (hf k).1, hc _ _ (hf k).2]
  rcases isEmpty_or_nonempty V with empty | hv
  · exact ⟨0, fun w => isEmptyElim w⟩
  · obtain ⟨v⟩ := hv
    exact ⟨c v, fun w i => by rw [path v w]; exact hc w w (Or.inl rfl) i⟩

#print axioms Generic.unique
#print axioms Generic.glue

end KiwiLean.P26a.RigidityMatrix
