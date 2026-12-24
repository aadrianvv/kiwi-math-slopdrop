module

public import KiwiLean.R420.FigureSubstitution

/-! # Kernel of projection to the figure

Substitution kills the original parameter rows. Undoing substitution
modulo the single apex equation shows that the kernel is annihilated
by the apex variable. -/
public section
noncomputable section
namespace KiwiLean.R420.Figure
open P26a.FaceRing P26a.FaceRing.Canonical P26a.FaceRing.Stars MvPolynomial
set_option autoImplicit false

variable {V : Type*} [DecidableEq V] [Fintype V] {d e : ℕ} {θ : Fin d → V → ℝ} {v : V}
    {Δ : Complex V} {x : V → ℝ} [Fintype (Δ.Neighbors v)] {φ : Fin e → Δ.Neighbors v → ℝ}
    (pk : Peak v x)
    (hx : x ∈ Submodule.span ℝ (Set.range θ))
    (m : (Submodule.span ℝ (Set.range θ)).map (restrict Δ v x) = Submodule.span ℝ (Set.range φ))
local notation "I" => Stars.reduced Δ (singleton v) θ
local notation "J" => Complex.reduced (Δ.link v) φ
local notation "A" => Canonical.Ring Δ θ
local notation "R" => Canonical.Ring (Δ.link v) φ
local notation "P" => Canonical.project Δ θ
local notation "Q" => Canonical.project (Δ.link v) φ

omit [Fintype (Δ.Neighbors v)] in
private theorem angular_le : Δ.reduced θ ≤ I := by
  apply sup_le_sup _ le_rfl
  rw [← Stars.ideal_empty]
  exact Stars.mono (Finset.empty_subset _)

include pk m in
theorem down_reduced {p : MvPolynomial V ℝ} (h : p ∈ Δ.reduced θ) :
    down Δ v x p ∈ J := by
  suffices le : Δ.reduced θ ≤ Ideal.comap (down Δ v x) J from le h
  apply sup_le
  · intro a ha
    exact Submodule.mem_sup_left (down_ideal Δ ha)
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change down Δ v x (form (θ i)) ∈ J
  rw [down_form Δ pk,form_mem_iff,← m]
  exact ⟨_,Submodule.subset_span (Set.mem_range_self i),rfl⟩

include pk hx in
theorem modulo (p : MvPolynomial V ℝ) : p - up Δ v x (down Δ v x p) ∈ I := by
  rw [inverse Δ pk]
  have z : x v ≠ 0 := pk.apex.symm ▸ one_ne_zero
  have t := round_trip Δ v ∅ (n:=0) (fun _ => x) z p
  have le : Stars.reduced Δ (join Δ v ∅) (fun _ : Fin 1 => x) ≤ I := by
    apply sup_le
    · simp [join]; exact le_sup_left
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact angular_le ((form_mem_iff _).mpr hx)
  exact le t

include pk hx m in
theorem up_reduced {p : MvPolynomial (Δ.Neighbors v) ℝ} (h : p ∈ J) :
    up Δ v x p ∈ I := by
  suffices le : J ≤ Ideal.comap (up Δ v x) I from le h
  apply sup_le
  · intro a ha
    exact Submodule.mem_sup_left (up_ideal Δ ha)
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have hi : φ i ∈ (Submodule.span ℝ (Set.range θ)).map (restrict Δ v x) :=
    m.ge (Submodule.subset_span (Set.mem_range_self i))
  obtain ⟨b,hb,eq⟩ := hi
  change up Δ v x (form (φ i)) ∈ I
  rw [← eq,← down_form Δ pk]
  have a : form b ∈ I := angular_le ((form_mem_iff _).mpr hb)
  simpa only [sub_sub_cancel] using (I).sub_mem a (modulo pk hx (form b))

@[expose] def project (pk : Peak v x)
    (m : (Submodule.span ℝ (Set.range θ)).map (restrict Δ v x) = Submodule.span ℝ (Set.range φ)) :
    A →ₐ[ℝ] R :=
  Ideal.Quotient.liftₐ _ ((Q).comp (down Δ v x))
    (fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr (down_reduced pk m h))

include hx in
theorem annihilate (a : A) (ha : project pk m a = 0) : vertex Δ θ v * a = 0 := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℝ (Δ.reduced θ) a
  have h : down Δ v x p ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp ha
  have hp : p ∈ I := by
    simpa only [sub_add_cancel] using (I).add_mem (modulo pk hx p) (up_reduced pk hx m h)
  change P (X v) * P p = 0
  rw [← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (apex_mul hp)

#print axioms annihilate
end KiwiLean.R420.Figure
