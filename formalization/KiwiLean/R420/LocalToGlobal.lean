module

public import KiwiLean.R420.PositiveTrace

public section

/-! # The local Hodge–Riemann implication for hard Lefschetz

The local degree is compared with the global degree by evaluating
on the support class, where both are strictly positive. A class in
the putative kernel restricts to a primitive class on every vertex
figure. The sum of the signed local squares is zero, so every local
class vanishes. Socle duality finishes the argument.
-/
noncomputable section
namespace KiwiLean.R420
open Module P26a.FaceRing P26a.FaceRing.Canonical P26a.Koszul Origin
set_option autoImplicit false

theorem Section.Slice.compare {A R : Type*} [CommRing A] [CommRing R]
    [Algebra ℝ A] [Algebra ℝ R] {U : Submodule ℝ A} {T : Submodule ℝ R}
    {π : A →ₐ[ℝ] R} {x l : A} {tr : A →ₗ[ℝ] ℝ} {τ : R →ₗ[ℝ] ℝ} {e : ℕ}
    (h : Slice U T π x) (t : Socle T e τ) (hl : l ∈ U)
    (pos : 0 < tr (x * l^e)) (vol : 0 < τ ((π l)^e)) :
    ∃ c : ℝ, 0 < c ∧ ∀ a ∈ U ^ e, tr (x*a) = c * τ (π a) := by
  refine ⟨_,div_pos pos vol,fun a ha => ?_⟩
  let r := τ (π a) / τ ((π l)^e)
  have zero : π (a - r • l^e) = 0 := by
    apply t.top _ (h.project (Submodule.sub_mem _ ha (Submodule.smul_mem _ _ (U.pow_mem_pow hl e))))
    rw [map_sub,map_smul,map_pow,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ vol.ne',sub_self]
  have z := congrArg tr (h.ker _ zero)
  rw [mul_sub,mul_smul_comm,map_sub,map_smul,map_zero,sub_eq_zero,smul_eq_mul] at z
  rw [z]
  unfold r
  ring

variable {V W : Type*} [Fintype V] [Fintype W] {d e : ℕ}

@[expose] def VertexHR (Δ : Complex V) (θ : Fin d → V → ℝ)
    (v : V) (tr : Canonical.Ring Δ θ →ₗ[ℝ] ℝ) :=
  ∀ i r : ℕ, i+i+r+1 = d → ∀ a ∈ linear Δ θ ^ i,
    (descend Δ θ 1)^(r+1)*a = 0 → vertex Δ θ v * a ≠ 0 →
      0 < (-1:ℝ)^i * tr (vertex Δ θ v * ((descend Δ θ 1)^r * a * a))

variable [DecidableEq V] [DecidableEq W] {Δ : Complex V} {θ : Fin d → V → ℝ}
    (p : Boundary Δ (Submodule.span ℝ (Set.range (prepend 1 θ))))
    (z : Centered θ) (full : finrank ℝ (Submodule.span ℝ (Set.range (prepend 1 θ))) = d+1)
    {tr : Canonical.Ring Δ θ →ₗ[ℝ] ℝ}
local notation "U" => linear Δ θ
local notation "l" => descend Δ θ 1

include p z full

@[expose] def PrimitiveSign (Γ : Complex W) (φ : Fin e → W → ℝ) (i r : ℕ) :=
  ∀ τ, PositiveTrace Γ φ τ → ∀ a ∈ linear Γ φ ^ i,
    (descend Γ φ 1)^(r+1)*a = 0 → a ≠ 0 →
      0 < (-1:ℝ)^i * τ ((descend Γ φ 1)^r * a * a)

theorem vertex_sign {i r : ℕ} (t : PositiveTrace Δ θ tr) {v : V} {Γ : Complex W} {φ : Fin e → W → ℝ}
    (dim : e+1=d)
    (q : Boundary Γ (Submodule.span ℝ (Set.range (prepend 1 φ))))
    (w : Centered φ) (rank : finrank ℝ (Submodule.span ℝ (Set.range (prepend 1 φ))) = e+1)
    {π : Canonical.Ring Δ θ →ₐ[ℝ] Canonical.Ring Γ φ}
    (h : Section.Slice U (linear Γ φ) π (vertex Δ θ v))
    (eq : π l = descend Γ φ 1) (size : i+i+r=e) (hr : PrimitiveSign Γ φ i r) :
    ∀ a ∈ U ^ i, l^(r+1)*a = 0 → vertex Δ θ v * a ≠ 0 →
      0 < (-1:ℝ)^i * tr (vertex Δ θ v * (l^r * a * a)) := by
  obtain ⟨τ,b⟩ := PositiveTrace.exists_trace q w rank
  have vol := PositiveTrace.volume q w rank b
  rw [← eq] at vol
  have hl : l ∈ U := Section.form_linear _
  obtain ⟨c,pos,compare⟩ := h.compare b.1 hl (t.vertex_pos p z full v dim) vol
  intro a ha zero nz
  have primitive : descend Γ φ 1 ^ (r+1) * π a = 0 := by
    rw [← eq,← map_pow,← map_mul,zero,map_zero]
  have val := hr _ b _ (h.project ha) primitive (fun ne => nz (h.ker _ ne))
  have mem : l^r * a * a ∈ U ^ e := by
    rw [show e=r+i+i by omega,pow_add U,pow_add U]
    exact Submodule.mul_mem_mul (Submodule.mul_mem_mul ((U).pow_mem_pow hl r) ha) ha
  rw [compare _ mem,map_mul π,map_mul π,map_pow π,eq,mul_left_comm]
  exact mul_pos pos val

theorem vertex_hr (t : PositiveTrace Δ θ tr) {v : V} {Γ : Complex W} {φ : Fin e → W → ℝ}
    (dim : e+1=d)
    (q : Boundary Γ (Submodule.span ℝ (Set.range (prepend 1 φ))))
    (w : Centered φ) (rank : finrank ℝ (Submodule.span ℝ (Set.range (prepend 1 φ))) = e+1)
    {π : Canonical.Ring Δ θ →ₐ[ℝ] Canonical.Ring Γ φ}
    (h : Section.Slice U (linear Γ φ) π (vertex Δ θ v))
    (eq : π l = descend Γ φ 1) (hr : HodgeRiemann Γ φ) : VertexHR Δ θ v tr := by
  intro i r size
  have he : i+i+r=e := by omega
  exact vertex_sign p z full t dim q w rank h eq he (fun τ b => hr τ b i r he)

theorem regular_of_sign {i r : ℕ} (size : i+i+r+1 = d)
    (local_hr : ∀ t, PositiveTrace Δ θ t → ∀ v, ∀ a ∈ U ^ i,
      l^(r+1)*a = 0 → vertex Δ θ v * a ≠ 0 →
        0 < (-1:ℝ)^i * t (vertex Δ θ v * (l^r * a * a))) :
    Regular (U ^ i) (l^(r+1)) := by
  obtain ⟨f,t⟩ := PositiveTrace.exists_trace p z full
  rintro ⟨a,ha⟩ zero
  change l^(r+1)*a = 0 at zero
  let b := l^r * a * a
  let term (v : V) := (-1:ℝ)^i * f (vertex Δ θ v * b)
  have pos (v : V) (nz : vertex Δ θ v * a ≠ 0) : 0 < term v :=
    local_hr _ t v a ha zero nz
  have ge (v : V) : 0 ≤ term v := by
    by_cases ne : vertex Δ θ v * a ≠ 0
    · exact (pos _ ne).le
    unfold term b
    rw [← mul_assoc,mul_left_comm (vertex Δ θ v),not_ne_iff.mp ne,mul_zero,zero_mul,map_zero,mul_zero]
  have tot : ∑ v, term v = 0 := by
    have sum : ∑ v, vertex Δ θ v = l := by
      change ∑ v, vertex Δ θ v = Canonical.project Δ θ (form 1)
      simp [vertex,form]
    unfold term
    rw [← Finset.mul_sum,← map_sum,← Finset.sum_mul,sum]
    unfold b
    rw [← mul_assoc,← mul_assoc,← pow_succ',zero,zero_mul,map_zero,mul_zero]
  apply Subtype.ext
  apply t.1.lower i (by omega) a ha
  intro u hu
  induction hu using Submodule.span_induction with
  | zero => rw [zero_mul]
  | add v w _ _ hv hw => rw [add_mul,hv,hw,zero_add]
  | smul c v _ hv => rw [smul_mul_assoc,hv,smul_zero]
  | mem u hu =>
    obtain ⟨v,rfl⟩ := hu
    by_contra ne
    exact (Finset.sum_pos' (fun v _ => ge v)
      ⟨v,Finset.mem_univ _,pos v ne⟩).ne' tot

theorem hard_of_vertex_hr (local_hr : ∀ t, PositiveTrace Δ θ t → ∀ v, VertexHR Δ θ v t) :
    HardLefschetz Δ θ := by
  rintro i (_|r) size
  · intro a zero
    apply Subtype.ext
    simpa using zero
  exact regular_of_sign p z full (i:=i) (r:=r) (by omega)
    (fun t ht v => local_hr t ht v i r (by omega))

#print axioms vertex_hr
#print axioms hard_of_vertex_hr
end KiwiLean.R420
