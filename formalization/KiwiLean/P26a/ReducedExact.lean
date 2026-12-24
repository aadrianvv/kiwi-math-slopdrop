module

public import KiwiLean.P26a.StarParameters

public section

/-!
# Lifting exactness through parameter quotients

Assume the parameters form a regular sequence on the nonempty stars.
A cocycle modulo a new parameter lifts to a cocycle modulo the preceding
ones, provided the next cohomology group vanishes in one lower degree.
Tracking both degrees gives exactness in the required ranges.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing.Stars

open MvPolynomial Chains

variable {V F : Type*} [DecidableEq V] [Fintype V] [Field F] {Δ : Complex V}
    {k d m n : ℕ} {θ : Fin n → V → F} {c b : Cochain Δ F k}

@[expose] def Null (θ : Fin n → V → F) (c : Cochain Δ F k) : Prop :=
  ∀ s, c s ∈ reduced Δ s.val θ

@[expose] def LocalRegular (Δ : Complex V) (θ : Fin n → V → F) : Prop :=
  ∀ s, Δ.face s → s.Nonempty → Regular Δ s n θ

@[expose] def Range (d k n m : ℕ) : Prop := k+n < d ∨ k+m < d ∨ n < m

theorem Null.sub (h : Null θ c) (hb : Null θ b) : Null θ (c-b) :=
  fun s => (reduced _ _ _).sub_mem (h s) (hb s)

theorem Null.add (h : Null θ c) (hb : Null θ b) : Null θ (c+b) :=
  fun s => (reduced _ _ _).add_mem (h s) (hb s)

theorem Null.smul (h : Null θ c) (a : MvPolynomial V F) : Null θ (a • c) :=
  fun s => (reduced _ _ _).mul_mem_left _ (h s)

omit [DecidableEq V] [Fintype V] in
theorem Pure.sub (h : Pure m c) (hb : Pure m b) : Pure m (c-b) :=
  fun s => (h s).sub (hb s)

omit [DecidableEq V] in
theorem Pure.multiply (h : Pure m c) (a : V → F) : Pure (m+1) (form a • c) := by
  intro s
  rw [Pi.smul_apply, smul_eq_mul, Nat.add_comm]
  exact (form_hom _).mul (h s)

variable (o : V → ℕ)

theorem Null.diff (h : Null θ c) : Null θ (delta o Δ _ k c) := by
  intro t
  rw [delta_apply]
  apply Ideal.sum_mem
  intro s _
  by_cases sub : s.val ⊆ t.val
  · have le : reduced Δ s.val θ ≤ reduced Δ t.val θ := sup_le_sup (mono (Δ := Δ) (F := F) sub) le_rfl
    exact (reduced _ _ _).mul_mem_left _ (le (h s))
  · simp [Chains.entry,sub]

theorem Pure.diff (h : Pure m c) : Pure m (delta o Δ _ k c) := by
  intro t
  rw [delta_apply]
  apply IsHomogeneous.sum
  intro s _
  rw [← map_intCast (C : F →+* MvPolynomial V F)]
  exact (h s).C_mul _

variable {o}

theorem LocalRegular.prev {θ : Fin (n+1) → V → F} (h : LocalRegular Δ θ) :
    LocalRegular Δ (tail θ) := fun s hs ne => (h s hs ne).1

theorem LocalRegular.cancel {θ : Fin (n+1) → V → F} (h : LocalRegular Δ θ)
    {c : Cochain Δ F (k+1)} (hc : Null (tail θ) (form (θ 0) • c)) : Null (tail θ) c :=
  fun s => (h s.val s.face (Finset.card_pos.mp (by rw [s.card]; omega))).2 _ (hc s)

theorem Null.lift {θ : Fin (n+1) → V → F} (h : Null (tail θ) c) : Null θ c :=
  fun s => reduced_le (h s)

theorem lift_cocycle {θ : Fin (n+1) → V → F}
    (inj : Function.Injective o) (localReg : LocalRegular Δ θ)
    (pure : Pure m c) (zero : Null θ (delta o Δ _ k c))
    (next : ∀ l, m = l+1 → ∀ a : Cochain Δ F (k+1), Pure l a →
      Null (tail θ) (delta o Δ _ (k+1) a) →
      ∃ b : Cochain Δ F k, Pure l b ∧ Null (tail θ) (a - delta o Δ _ k b)) :
    ∃ c' : Cochain Δ F k, Pure m c' ∧ Null (tail θ) (delta o Δ _ k c') ∧ Null θ (c-c') := by
  cases m with
  | zero =>
    refine ⟨c,pure,fun s => remove_constant (pure.diff o s) (zero s),?_⟩
    rw [sub_self]
    exact fun s => (reduced _ _ _).zero_mem
  | succ l =>
    choose a ha he using fun s => remove_pure (pure.diff o s) (zero s)
    have diff : Null (tail θ) (delta o Δ _ k c - form (θ 0) • a) := he
    have clos := diff.diff o
    rw [map_sub, delta_square o inj, map_smul, zero_sub] at clos
    have exactA : Null (tail θ) (delta o Δ _ (k+1) a) :=
      localReg.cancel (fun s => (reduced _ _ _).neg_mem_iff.mp (clos s))
    obtain ⟨b,hb,eq⟩ := next l rfl a ha exactA
    refine ⟨c - form (θ 0) • b,pure.sub (hb.multiply _),?_,?_⟩
    · rw [map_sub,map_smul]
      have h := diff.add (eq.smul (form (θ 0)))
      rwa [smul_sub,sub_add_sub_cancel] at h
    · rw [sub_sub_cancel]
      exact fun _ => multiple _

variable [HomologyField F]

theorem reduced_exact (inj : Function.Injective o) (h : Δ.SphereHomology d)
    (reg : LocalRegular Δ θ) (bound : Range d (k+1) n m)
    (c : Cochain Δ F (k+1)) (pure : Pure m c) (zero : Null θ (delta o Δ _ (k+1) c)) :
    ∃ b : Cochain Δ F k, Pure m b ∧ Null θ (c - delta o Δ _ k b) := by
  unfold Range at bound
  induction n generalizing k m with
  | zero =>
    simp only [Null, reduced_zero, Pi.sub_apply] at zero ⊢
    exact star_exact o inj h (by omega) c pure zero
  | succ n ih =>
    obtain ⟨x,px,zx,eq⟩ := lift_cocycle inj reg pure zero
      (fun l he => ih reg.prev (by omega : (k+1+1)+n < d ∨ (k+1+1)+l < d ∨ n < l))
    obtain ⟨b,hb,eb⟩ := ih reg.prev (by omega) x px zx
    refine ⟨b,hb,?_⟩
    have H := eq.add eb.lift
    rwa [sub_add_sub_cancel] at H

#print axioms reduced_exact

end KiwiLean.P26a.FaceRing.Stars
