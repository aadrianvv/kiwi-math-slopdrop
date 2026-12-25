module

public import KiwiLean.R420.Circuit
public import KiwiLean.R420.ExposedWallSum

/-! # Kernel at an exposed circuit wall

After subtracting an exposing row, the wall support has coefficient zero
at every circuit vertex and positive coefficients elsewhere. Thus the
local signed sum requires strict HR only at the vertices *outside* the
circuit, not a limiting semidefinite HR theorem on its singular links.
All classes supported on the circuit are killed already by the first
power of the wall class.
-/
public section
noncomputable section
namespace KiwiLean.R420.Wall
open P26a.FaceRing P26a.FaceRing.Canonical
set_option autoImplicit false

variable {V : Type*} [Fintype V] {d i r : ℕ} {Δ : Complex V} {θ : Fin d → V → ℝ}
    {C : Finset V} {t : V → ℝ} {tr : Canonical.Ring Δ θ →ₗ[ℝ] ℝ}
local notation "A" => Canonical.Ring Δ θ
local notation "U" => linear Δ θ
local notation "X" => vertex Δ θ
local notation "l" => Origin.descend Δ θ t

/-- The selected cone is a single maximal cell for the support datum;
its support values are linear on the cell and strictly above this same
linear piece at every other vertex. -/
@[expose] def Exposed (θ : Fin d → V → ℝ) (C : Finset V) (t : V → ℝ) : Prop :=
  ∃ h ∈ Submodule.span ℝ (Set.range θ), (∀ v ∈ C, t v = h v) ∧ ∀ v ∉ C, h v < t v

theorem Exposed.weights (h : Exposed θ C t) :
    ∃ b : V → ℝ, (∀ v ∈ C, b v = 0) ∧ (∀ v ∉ C, 0 < b v) ∧
      (∑ v, b v • X v) = l := by
  obtain ⟨u,hu,on,offC⟩ := h
  have zero : Origin.descend Δ θ u = 0 := by
    apply LinearMap.mem_ker.mp
    rwa [Origin.descend_ker]
  refine ⟨t-u,fun v hv => sub_eq_zero.mpr (on v hv),
    fun v hv => sub_pos.mpr (offC v hv),?_⟩
  have eq : Origin.descend Δ θ (t-u) = Origin.descend Δ θ t := by rw [map_sub,zero,sub_zero]
  rw [← eq]
  change _ = Canonical.project Δ θ (form _)
  rw [form,map_sum]
  simp only [map_smul,vertex]

theorem Supported.wall_annihilates {a : A} (h : Supported Δ θ C a) (cut : Exposed θ C t) :
    l * a = 0 := by
  obtain ⟨b,on,_,eq⟩ := cut.weights (Δ:=Δ)
  rw [← eq,Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro v _
  by_cases hv : v ∈ C
  · rw [on _ hv,zero_smul,zero_mul]
  rw [smul_mul_assoc,h _ hv,smul_zero]

/-- On the regular, off-circuit links this is precisely the local signed
square in `vertex_sign`, with the actual wall support class. The
condition makes no assertions about the links meeting the singular
fiber. -/
@[expose] def OutsideSigns (Δ : Complex V) (θ : Fin d → V → ℝ)
    (C : Finset V) (t : V → ℝ) (tr : Canonical.Ring Δ θ →ₗ[ℝ] ℝ) (i r : ℕ) :=
  ∀ a ∈ linear Δ θ ^ i, (Origin.descend Δ θ t)^(r+1)*a = 0 →
    ∀ v ∉ C, vertex Δ θ v * a ≠ 0 →
       0 < (-1:ℝ)^i * tr (vertex Δ θ v * ((Origin.descend Δ θ t)^r*a*a))

theorem supported_of_wall_kernel {a : A} (cut : Exposed θ C t)
    (localHR : OutsideSigns Δ θ C t tr i r) (ha : a ∈ U ^ i)
    (hz : l^(r+1)*a = 0) : Supported Δ θ C a := by
  classical
  obtain ⟨w,on,offC,weight⟩ := cut.weights (Δ:=Δ)
  exact ExposedSum.kernel_annihilated_outside ((-1:ℝ)^i) tr on offC weight hz
    (localHR _ ha hz)

theorem wall_kernel_iff {a : A} (cut : Exposed θ C t)
    (localHR : OutsideSigns Δ θ C t tr i r) (ha : a ∈ U^i) :
    l^(r+1)*a = 0 ↔ Supported Δ θ C a := by
  refine ⟨supported_of_wall_kernel cut localHR ha,fun h => ?_⟩
  rw [pow_succ,mul_assoc,h.wall_annihilates cut,mul_zero]

theorem wall_kernel_proportional (soc : Socle U d tr) (circ : Circuit θ C)
    (cut : Exposed θ C t) (localHR : OutsideSigns Δ θ C t tr i r)
    {v : V} (hv : v ∈ C) (le : i ≤ d) {a b : A}
    (ha : a ∈ U^i) (ka : l^(r+1)*a=0) (nz : a ≠ 0)
    (hb : b ∈ U^i) (kb : l^(r+1)*b=0) : ∃ c : ℝ, b = c • a :=
  proportional soc circ hv le ha (supported_of_wall_kernel cut localHR ha ka) nz hb
    (supported_of_wall_kernel cut localHR hb kb)

theorem wall_kernel_zero_of_small_nonface (soc : Socle U d tr) (circ : Circuit θ C)
    (cut : Exposed θ C t) (localHR : OutsideSigns Δ θ C t tr i r)
    {s : Finset V} (sc : s ⊆ C) (small : i+s.card ≤ d) (bad : ¬ Δ.face s)
    {a : A} (ha : a ∈ U^i) (ka : l^(r+1)*a=0) : a = 0 :=
  nonface soc circ ha (supported_of_wall_kernel cut localHR ha ka) sc small bad

#print axioms wall_kernel_iff
#print axioms wall_kernel_proportional
#print axioms wall_kernel_zero_of_small_nonface
end KiwiLean.R420.Wall
