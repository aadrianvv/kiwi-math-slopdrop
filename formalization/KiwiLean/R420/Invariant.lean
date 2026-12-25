module

public import KiwiLean.R420.RawDegree
public import KiwiLean.R420.Closure

/-! # The row space of invisible forms is independent of the origin -/
public section
noncomputable section
namespace KiwiLean.R420.Origin
open P26a.FaceRing P26a.FaceRing.Canonical P26a.Koszul MvPolynomial
set_option autoImplicit false

variable {V : Type*} [Fintype V] {d : ℕ} (Δ : Complex V) (θ : Fin d → V → ℝ)
local notation "π" => Canonical.project Δ θ
local notation "U" => linear Δ θ
local notation "l" => descend Δ θ 1
local notation "B" => Submodule.span ℝ (Set.range (prepend 1 θ))

@[expose] def rows (m : ℕ) : Submodule ℝ (V → ℝ) :=
  (Natural.hidden U m l).comap (descend Δ θ)

theorem one_image : l = ∑ i, vertex Δ θ i := by
  change π (form 1) = _
  simp [form,vertex]

theorem in_rows (m : ℕ) (x : V → ℝ) : x ∈ rows Δ θ m ↔
    ∀ q : MvPolynomial V ℝ, q.IsHomogeneous m → form x * q ∈ Δ.reduced (prepend 1 θ) := by
  constructor
  · intro hx q hq
    have mem : π q ∈ U ^ m := by
      rw [← component]
      exact ⟨q,hq,rfl⟩
    obtain ⟨b,hb,e⟩ := hx.2 _ mem
    rw [← component] at hb
    obtain ⟨y,_,rfl⟩ := hb
    have eq : π (form x * q - ell*y) = 0 := by
      change l * π y = π (form x) * π q at e
      rw [map_sub,map_mul,map_mul,ell_image,← e,one_image,sub_self]
    rw [reduced_sum]
    exact Submodule.mem_sup.mpr ⟨_,Ideal.Quotient.eq_zero_iff_mem.mp eq,_,
      Ideal.mem_span_singleton.mpr ⟨_,rfl⟩,sub_add_cancel ..⟩
  intro h
  refine ⟨Section.form_linear _,?_⟩
  rw [one_image]
  exact invisible_of_ann Δ θ (form_hom x) h

theorem affine_le (m : ℕ) : B ≤ rows Δ θ m := by
  intro x hx
  rw [in_rows]
  exact fun q _ => Ideal.mul_mem_right _ _ ((form_mem_iff _).mpr hx)

theorem image_rows (m : ℕ) :
    (rows Δ θ m).map (descend Δ θ) = Natural.hidden U m l := by
  apply le_antisymm (Submodule.map_comap_le _ _)
  intro x hx
  have h : x ∈ U ^ 1 := by rw [pow_one]; exact hx.1
  rw [← component] at h
  obtain ⟨f,hf,rfl⟩ := h
  obtain ⟨a,rfl⟩ := form_exists hf
  exact ⟨a,hx,rfl⟩

theorem same_ideal {φ : Fin d → V → ℝ}
    (eq : Submodule.span ℝ (Set.range (prepend 1 φ)) = B) :
    Δ.reduced (prepend 1 φ) = Δ.reduced (prepend 1 θ) := by
  have le (p q : Fin (d+1) → V → ℝ)
      (h : Submodule.span ℝ (Set.range p) ≤ Submodule.span ℝ (Set.range q)) :
      Δ.reduced p ≤ Δ.reduced q := by
    refine sup_le le_sup_left (Ideal.span_le.mpr ?_)
    rintro _ ⟨i,rfl⟩
    exact (form_mem_iff _).mpr (h (Submodule.subset_span (Set.mem_range_self i)))
  exact le_antisymm (le _ _ eq.le) (le _ _ eq.ge)

theorem same_rows {φ : Fin d → V → ℝ}
    (eq : Submodule.span ℝ (Set.range (prepend 1 φ)) = B) (m : ℕ) :
    rows Δ φ m = rows Δ θ m := by
  ext x
  rw [in_rows,in_rows,same_ideal Δ θ eq]

@[expose] def translate (a : Fin d → ℝ) (i : Fin d) : V → ℝ := θ i - a i • 1

omit [Fintype V] in
theorem translate_span (a : Fin d → ℝ) :
    Submodule.span ℝ (Set.range (prepend 1 (translate θ a))) = B := by
  have le (p q : Fin d → V → ℝ) (u : Fin d → ℝ) (e : p = translate q u) :
      Submodule.span ℝ (Set.range (prepend 1 p)) ≤
        Submodule.span ℝ (Set.range (prepend 1 q)) := by
    rw [Section.affineRows p]
    apply sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Section.one_mem q)))
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [e,translate]
    exact Submodule.sub_mem _ (Section.angular_le q (Submodule.subset_span (Set.mem_range_self i)))
      (Submodule.smul_mem _ _ (Section.one_mem q))
  exact le_antisymm (le _ _ a rfl) (le _ _ (-a) (by ext; simp [translate]))

#print axioms same_rows
#print axioms translate_span
end KiwiLean.R420.Origin
