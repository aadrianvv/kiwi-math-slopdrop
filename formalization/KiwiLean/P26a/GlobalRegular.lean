module

public import KiwiLean.P26a.ReducedExact

public section

/-!
# Detecting elements on vertex stars

Before the last reduction the restrictions to vertex stars detect every
polynomial. After the last reduction they still detect every homogeneous
component below the top degree. In particular regularity on all nonempty
stars implies regularity on the full face ring.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing.Stars

open MvPolynomial Chains

variable {V F : Type*} [DecidableEq V] [Fintype V] [Field F] {Δ : Complex V}
    {d m n : ℕ} {θ : Fin n → V → F} {o : V → ℕ}

theorem reduced_mono {s t : Finset V} (sub : s ⊆ t) : reduced Δ s θ ≤ reduced Δ t θ :=
  sup_le_sup (mono (Δ := Δ) (F := F) sub) le_rfl

omit [DecidableEq V] [Fintype V] in
theorem empty_face (s : Face Δ 0) : s.val = ∅ := Finset.card_eq_zero.mp s.card

theorem delta_first (o : V → ℕ) (c : Cochain Δ F 0) (s : Face Δ 0) (t : Face Δ 1) :
    delta o Δ _ 0 c t = c s := by
  rw [delta_apply, Finset.sum_eq_single s]
  · obtain ⟨v,hv⟩ := Finset.card_eq_one.mp t.card
    rw [empty_face s,hv]
    simp [Chains.entry,sign]
  · intro r _ ne
    exact (ne (Face.ext ((empty_face r).trans (empty_face s).symm))).elim
  · simp

variable [HomologyField F]

theorem reduced_zero_exact (inj : Function.Injective o) (h : Δ.SphereHomology d) (hd : 0 < d)
    (reg : LocalRegular Δ θ) (bound : Range d 0 n m)
    (c : Cochain Δ F 0) (pure : Pure m c) (zero : Null θ (delta o Δ _ 0 c)) :
    Null θ c := by
  induction n generalizing m c with
  | zero =>
    simp only [Null,reduced_zero] at zero ⊢
    intro s a ha
    rw [empty_face s,Finset.empty_union] at ha
    have single (v : V) : c s ∈ ideal Δ F {v} := by
      let t := (⟨{v},Δ.vertex v,Finset.card_singleton v⟩ : Face Δ 1)
      have eq := zero t
      rw [delta_first o c s t] at eq
      exact eq
    by_cases ne : a.support.Nonempty
    · obtain ⟨v,hv⟩ := ne
      apply single v
      rw [Finset.singleton_union,Finset.insert_eq_of_mem hv]
      exact ha
    · obtain ⟨u,card⟩ := h.many_vertices hd
      obtain ⟨v,_⟩ := Finset.card_pos.mp (show 0 < u.card by omega)
      apply single v
      rw [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.union_empty]
      exact Δ.vertex v
  | succ n ih =>
    obtain ⟨x,px,zx,eq⟩ := lift_cocycle inj reg pure zero (fun l he =>
      reduced_exact inj h reg.prev (by unfold Range at *; omega))
    have hx := ih reg.prev (by unfold Range at *; omega) x px zx
    have result := eq.add hx.lift
    rwa [sub_add_cancel] at result

theorem detect (inj : Function.Injective o) (h : Δ.SphereHomology d) (hd : 0 < d)
    (reg : LocalRegular Δ θ) (bound : Range d 0 n m) {p : MvPolynomial V F}
    (hom : p.IsHomogeneous m) (zero : ∀ v, p ∈ reduced Δ {v} θ) : p ∈ reduced Δ ∅ θ := by
  let c : Cochain Δ F 0 := fun _ => p
  let e := (⟨∅,Δ.empty,rfl⟩ : Face Δ 0)
  have z : Null θ (delta o Δ _ 0 c) := by
    intro t
    obtain ⟨v,hv⟩ := Finset.card_eq_one.mp t.card
    rw [delta_first o c e t,hv]
    exact zero v
  exact reduced_zero_exact inj h hd reg bound c (fun _ => hom) z e

theorem global_regular (inj : Function.Injective o) (h : Δ.SphereHomology d)
    (reg : LocalRegular Δ θ) (bound : n ≤ d) : Δ.Regular n θ := by
  apply regular_empty
  induction n with
  | zero => rw [Regular]; trivial
  | succ k ih =>
    rw [Regular]
    refine ⟨ih reg.prev (by omega),?_⟩
    intro p hp
    have local' (v : V) : p ∈ reduced Δ {v} (tail θ) := by
      have r := reg {v} (Δ.vertex v) (Finset.singleton_nonempty _)
      exact r.2 p (reduced_mono (Finset.empty_subset _) hp)
    rw [← sum_homogeneousComponent p]
    apply Ideal.sum_mem
    intro m _
    exact detect inj h (by omega) reg.prev (by unfold Range; omega)
      (homogeneousComponent_isHomogeneous _ _) (fun v => graded_reduced (local' v) m)

#print axioms detect
#print axioms global_regular

end KiwiLean.P26a.FaceRing.Stars
