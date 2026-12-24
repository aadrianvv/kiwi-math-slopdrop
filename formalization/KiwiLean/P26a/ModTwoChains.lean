module

public import KiwiLean.P26a.OrientedFaces

public section

/-!
# From supports to linear exactness over the field of two elements

For a mod-two chain, every nonzero coefficient is one. The integer
incidence matrix applied modulo two therefore counts the incident
cofaces in the support. Vanishing reduced homology gives exactness in
each lower degree.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing.Chains

noncomputable section

open Matrix

variable {V F : Type*} [DecidableEq V] [Fintype V] {Δ : Complex V} {k d : ℕ}

@[expose] def support (x : Face Δ k → ZMod 2) : Finset (Finset V) :=
  (Finset.univ.filter fun t => x t ≠ 0).image Face.val

theorem support_chain (x : Face Δ k → ZMod 2) : Δ.Chain k (support x) := by
  intro t ht
  obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp ht
  exact ⟨s.face,s.card⟩

theorem mem_support (x : Face Δ k → ZMod 2) (t : Face Δ k) :
    t.val ∈ support x ↔ x t ≠ 0 := by
  constructor
  · intro ht
    obtain ⟨s,hs,eq⟩ := Finset.mem_image.mp ht
    exact Face.ext eq ▸ (Finset.mem_filter.mp hs).2
  · exact fun hn => Finset.mem_image.mpr
      ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩,rfl⟩

theorem supported {z : Finset (Finset V)} (h : Δ.Chain k z) :
    ∃ x : Face Δ k → ZMod 2, support x = z := by
  let x (t : Face Δ k) : ZMod 2 := if t.val ∈ z then 1 else 0
  refine ⟨x,?_⟩
  ext s
  constructor
  · intro hs
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hs
    simpa [x] using (mem_support x t).mp hs
  · intro hs
    let t : Face Δ k := ⟨s,(h s hs).1,(h s hs).2⟩
    exact (mem_support x t).mpr (by simp [x,t,hs])

private theorem mod_two (x y : ZMod 2) (h : x ≠ 0 ↔ y ≠ 0) : x = y := by
  exact (by decide : ∀ a b : ZMod 2, (a ≠ 0 ↔ b ≠ 0) → a = b) x y h

theorem support_injective : Function.Injective (support (Δ := Δ) (k := k)) := by
  intro x y eq
  funext t
  exact mod_two _ _ (by rw [← mem_support, ← mem_support, eq])

variable (o : V → ℕ)

@[expose] def matrix (F : Type*) [CommRing F] (Δ : Complex V) (k : ℕ) :
    Matrix (Face Δ k) (Face Δ (k+1)) F :=
  (boundary o Δ k).map (Int.castRingHom F)

omit [Fintype V] in
theorem matrix_mod (s : Face Δ k) (t : Face Δ (k+1)) :
    matrix o (ZMod 2) Δ k s t = if s.val ⊆ t.val then 1 else 0 := by
  change (entry o s.val t.val : ZMod 2) = _
  by_cases sub : s.val ⊆ t.val
  · obtain ⟨a,ha,eq⟩ := single sub (by rw [s.card,t.card])
    rw [ite_eq_left sub, eq, entry_insert _ ha, sign_mod_two]
  · simp [entry,sub]

theorem coefficient (x : Face Δ (k+1) → ZMod 2) (s : Face Δ k) :
    (matrix o (ZMod 2) Δ k).mulVecLin x s = (Complex.incidence (support x) s.val : ZMod 2) := by
  rw [Complex.incidence, support, Finset.filter_image,
    Finset.card_image_of_injective _ (fun _ _ => Face.ext), Finset.filter_filter,
    Finset.card_filter, Nat.cast_sum, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro t _
  rw [matrix_mod]
  by_cases hs : s.val ⊆ t.val
  · by_cases hx : x t = 0
    · simp [hx]
    · have he := mod_two (x t) 1 (by simp [hx])
      simp [he,hs]
  · simp [hs]

theorem cycle {x : Face Δ (k+1) → ZMod 2} (hx : x ∈ (matrix o (ZMod 2) Δ k).mulVecLin.ker) :
    Δ.Cycle (k+1) (support x) := by
  refine ⟨support_chain x, ?_⟩
  intro t ht
  by_cases face : Δ.face t
  · let s := (⟨t,face,by omega⟩ : Face Δ k)
    have eq := congrFun (LinearMap.mem_ker.mp hx) s
    rw [coefficient, Pi.zero_apply, ZMod.natCast_eq_zero_iff] at eq
    exact Nat.mod_eq_zero_of_dvd eq
  · have empty : ((support x).filter fun s => t ⊆ s) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro s hs sub
      exact face (Δ.down sub (support_chain x s hs).1)
    rw [Complex.incidence, empty, Finset.card_empty]

theorem fill {x : Face Δ k → ZMod 2} (h : Δ.Boundary k (support x)) :
    x ∈ (matrix o (ZMod 2) Δ k).mulVecLin.range := by
  obtain ⟨b,chain,parity⟩ := h
  obtain ⟨y,rfl⟩ := supported chain
  refine ⟨y,?_⟩
  funext s
  rw [coefficient]
  apply mod_two
  rw [← mem_support, parity _ s.card, ne_eq, ← ZMod.val_eq_zero, ZMod.val_natCast]
  omega

theorem exact_zero (h : Δ.SphereHomology d) (hd : 0 < d) :
    (matrix o (ZMod 2) Δ 0).mulVecLin.range = ⊤ := by
  rw [eq_top_iff]
  intro x _
  exact fill o (h.exact 0 hd _ ⟨support_chain x, fun t ht => by omega⟩)

theorem exact_lower (h : Δ.SphereHomology d) (hk : k+1 < d) :
    (matrix o (ZMod 2) Δ k).mulVecLin.ker ≤ (matrix o (ZMod 2) Δ (k+1)).mulVecLin.range :=
  fun _ hx => fill o (h.exact _ hk _ (cycle o hx))

theorem top_vector (h : Δ.SphereHomology (k+1)) :
    ∃ x ∈ (matrix o (ZMod 2) Δ k).mulVecLin.ker, x ≠ 0 := by
  obtain ⟨z,⟨⟨s,hs⟩,chain,parity⟩,_⟩ := h.top
  obtain ⟨x,rfl⟩ := supported chain
  refine ⟨x,?_,?_⟩
  · apply LinearMap.mem_ker.mpr
    funext t
    rw [coefficient, Pi.zero_apply, ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_of_mod_eq_zero (parity _ (by rw [t.card]))
  · intro hx
    rw [hx] at hs
    simp [support] at hs

#print axioms exact_lower
#print axioms top_vector

end
end KiwiLean.P26a.FaceRing.Chains
