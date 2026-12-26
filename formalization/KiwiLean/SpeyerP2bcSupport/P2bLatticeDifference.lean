module

public import Mathlib.Tactic

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open scoped Classical BigOperators

variable {G : Type*} [AddCommGroup G]

def latticeDifference (a : G) : (G → ℤ) →ₗ[ℤ] (G → ℤ) where
  toFun f x := f x-f (x-a)
  map_add' f g := by funext x; simp only [Pi.add_apply]; ring
  map_smul' z f := by funext x; simp only [RingHom.id_apply,Pi.smul_apply,zsmul_eq_mul]; ring

def latticeDifferences : List G → (G → ℤ) →ₗ[ℤ] (G → ℤ)
  | [] => LinearMap.id
  | a::L => (latticeDifference a).comp (latticeDifferences L)

@[simp] theorem latticeDifferences_nil (f : G → ℤ) :
    latticeDifferences [] f = f := rfl
@[simp] theorem latticeDifferences_cons (a : G) (L : List G) (f : G → ℤ) :
    latticeDifferences (a::L) f = latticeDifference a (latticeDifferences L f) := rfl

theorem latticeDifferences_append (L K : List G) (f : G → ℤ) :
    latticeDifferences (L++K) f = latticeDifferences L (latticeDifferences K f) := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.cons_append,latticeDifferences_cons,ih]

theorem latticeDifference_comm (a b : G) (f : G → ℤ) :
    latticeDifference a (latticeDifference b f) = latticeDifference b (latticeDifference a f) := by
  funext x
  change f x - f (x-b) - (f (x-a) - f (x-a-b)) = f x - f (x-a) - (f (x-b) - f (x-b-a))
  rw [sub_right_comm x a b]
  ring

theorem latticeDifferences_perm {L K : List G} (h : L.Perm K)
    (f : G → ℤ) : latticeDifferences L f = latticeDifferences K f := by
  induction h with
  | nil => rfl
  | cons a h ih => simp only [latticeDifferences_cons,ih]
  | swap a b L => simp only [latticeDifferences_cons,latticeDifference_comm]
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

theorem latticeDifferences_diff (L : List G) (a : G) (f : G → ℤ) :
    latticeDifferences L (latticeDifference a f) = latticeDifference a (latticeDifferences L f) := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    rw [latticeDifferences_cons,ih,latticeDifference_comm,latticeDifferences_cons]

noncomputable def latticeIndicator (S : Set G) (x : G) : ℤ := if x ∈ S then 1 else 0
noncomputable def latticeDelta (x : G) : ℤ := latticeIndicator {0} x

theorem latticeDifference_kills_submonoid (C : AddSubmonoid G) (a : G)
    (ha : a ∈ C) (hneg : -a ∈ C) : latticeDifference a (latticeIndicator C) = 0 := by
  funext x
  change (if x ∈ C then (1:ℤ) else 0) - (if x-a ∈ C then (1:ℤ) else 0) = 0
  have K : x-a ∈ C ↔ x ∈ C := by
    constructor
    · intro h
      simpa using C.add_mem h ha
    · intro h
      simpa only [sub_eq_add_neg] using C.add_mem h hneg
  simp only [K,sub_self]

theorem latticeDifferences_kill_if_mem {C : AddSubmonoid G} {a : G}
    (L : List G) (h : a ∈ L) (ha : a ∈ C) (hn : -a ∈ C) :
    latticeDifferences L (latticeIndicator C) = 0 := by
  obtain ⟨L₁,L₂,rfl⟩ := List.append_of_mem h
  rw [latticeDifferences_append,latticeDifferences_cons,← latticeDifferences_diff,
    latticeDifference_kills_submonoid C a ha hn,map_zero,map_zero]

variable {I : Type*} [DecidableEq I]

def unitCoord (i : I) : I → ℤ := Pi.single i 1

def orthantFace (J : Finset I) : Set (I → ℤ) :=
  {z | (∀ i ∈ J, z i = 0) ∧ (∀ i, 0 ≤ z i)}

noncomputable def imageOrthant (A : (I → ℤ) →+ G) (J : Finset I) : G → ℤ :=
  latticeIndicator (A '' orthantFace J)

omit [DecidableEq I] in
theorem imageOrthant_at (A : (I → ℤ) →+ G) (hA : Function.Injective A)
    (J : Finset I) (z : I → ℤ) :
    imageOrthant A J (A z) = latticeIndicator (orthantFace J) z := by
  have H : A z ∈ A '' orthantFace J ↔ z ∈ orthantFace J := by
    constructor
    · rintro ⟨w,hw,h⟩
      exact hA h ▸ hw
    · intro h
      exact ⟨z,h,rfl⟩
  simp only [imageOrthant,latticeIndicator,H]

theorem add_orthant_constraint (J : Finset I) (i : I) (hi : i ∉ J)
    (z : I → ℤ) :
    latticeIndicator (orthantFace J) z - latticeIndicator (orthantFace J) (z-unitCoord i) =
      latticeIndicator (orthantFace (insert i J)) z := by
  have eq (k : I) (hk : k ≠ i) : (z - unitCoord i) k = z k := by
    simp [unitCoord,Pi.single_eq_of_ne hk]
  have at_i : (z - unitCoord i) i = z i - 1 := by simp [unitCoord]
  have H₀ : z-unitCoord i ∈ orthantFace J ↔ z ∈ orthantFace J ∧ 1 ≤ z i := by
    constructor
    · rintro ⟨h0,hp⟩
      have hh := hp i
      rw [at_i] at hh
      refine ⟨⟨?_,?_⟩,by omega⟩
      · intro k hk
        have hne : k ≠ i := fun h => hi (h ▸ hk)
        simpa only [eq k hne] using h0 k hk
      · intro k
        by_cases h : k=i
        · subst k; omega
        · simpa only [eq k h] using hp k
    · rintro ⟨⟨h0,hp⟩,h1⟩
      constructor
      · intro k hk
        have hne : k ≠ i := fun h => hi (h ▸ hk)
        rw [eq k hne]
        exact h0 k hk
      · intro k
        by_cases h : k=i
        · subst k; rw [at_i]; omega
        · rw [eq k h]; exact hp k
  have H₁ : z ∈ orthantFace (insert i J) ↔ z ∈ orthantFace J ∧ z i=0 := by
    simp only [orthantFace,Set.mem_ofPred_eq,Finset.forall_mem_insert]; tauto
  by_cases h : z ∈ orthantFace J
  · have hn := h.2 i
    by_cases hz : z i=0
    · simp [latticeIndicator,H₀,H₁,h,hz]
    · have hpos : 1 ≤ z i := by omega
      simp [latticeIndicator,H₀,H₁,h,hz,hpos]
  · simp [latticeIndicator,H₀,H₁,h]

theorem latticeDifference_imageOrthant (A : (I → ℤ) →+ G) (hA : Function.Injective A)
    (J : Finset I) (i : I) (hi : i ∉ J) :
    latticeDifference (A (unitCoord i)) (imageOrthant A J) =
      imageOrthant A (insert i J) := by
  funext x
  change imageOrthant A J x - imageOrthant A J (x-A (unitCoord i)) =
    imageOrthant A (insert i J) x
  by_cases hx : x ∈ Set.range A
  · obtain ⟨z,rfl⟩ := hx
    rw [← map_sub, imageOrthant_at A hA, imageOrthant_at A hA, imageOrthant_at A hA]
    exact add_orthant_constraint J i hi z
  · have H (K : Finset I) {q : G} (hq : q ∉ Set.range A) : imageOrthant A K q = 0 := by
      exact ite_eq_right (fun ⟨z,_,hz⟩ => hq ⟨z,hz⟩)
    have hxx : x-A (unitCoord i) ∉ Set.range A := by
      rintro ⟨z,hz⟩
      apply hx
      refine ⟨z+unitCoord i,?_⟩
      rw [map_add,hz,sub_add_cancel]
    rw [H _ hx,H _ hxx,H _ hx,sub_zero]

theorem latticeDifferences_imageOrthant (A : (I → ℤ) →+ G) (hA : Function.Injective A)
    (J : Finset I) (L : List I) (hL : L.Nodup) (hJ : Disjoint J L.toFinset) :
    latticeDifferences (L.map fun i => A (unitCoord i)) (imageOrthant A J) =
      imageOrthant A (J ∪ L.toFinset) := by
  induction L generalizing J with
  | nil => simp
  | cons i L ih =>
    have H := List.nodup_cons.mp hL
    have H₂ : Disjoint J L.toFinset := by
      apply Finset.disjoint_left.mpr
      intro j hj h
      exact Finset.disjoint_left.mp hJ hj (by simp [List.mem_toFinset.mp h])
    have hn : i ∉ J ∪ L.toFinset := by
      simp only [Finset.mem_union, List.mem_toFinset, not_or]
      exact ⟨fun h => Finset.disjoint_left.mp hJ h (by simp),H.1⟩
    rw [List.map_cons,latticeDifferences_cons,ih J H.2 H₂,latticeDifference_imageOrthant _ hA _ i hn]
    congr 1
    ext z; simp

theorem latticeDifferences_orthant_eq_delta [Fintype I] (A : (I → ℤ) →+ G)
    (hA : Function.Injective A) (L : List I) (hL : L.Nodup)
    (hU : L.toFinset = Finset.univ) :
    latticeDifferences (L.map fun i => A (unitCoord i)) (imageOrthant A ∅) = latticeDelta := by
  rw [latticeDifferences_imageOrthant A hA ∅ L hL (by simp),Finset.empty_union,hU]
  have H : A '' orthantFace (Finset.univ : Finset I) = {0} := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      have he : z=0 := funext (fun i => hz.1 i (Finset.mem_univ _))
      simp [he]
    · intro h
      have h' : x=0 := h
      subst x
      exact ⟨0,⟨by simp,by simp⟩,map_zero A⟩
  rw [imageOrthant,H]; rfl

#print axioms latticeDifferences_kill_if_mem
#print axioms latticeDifferences_orthant_eq_delta
end KiwiLean.Speyer.Structure.Cells
