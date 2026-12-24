module

public import KiwiLean.R420.PolytopeSocle
public import KiwiLean.R420.RawDegree
import Mathlib.Tactic.Linarith

public section

/-! # Orienting the degree functional

An exposing linear row of value one on a face writes the support
class times the face as a sum of extensions with positive coefficients.
On a ridge the two choices of containing facet show that their classes
have the same sign. The orientation thus gives strictly positive degree
to every face times the complementary power of the support class.
-/
noncomputable section
namespace KiwiLean.R420
open Module P26a.FaceRing P26a.FaceRing.Canonical P26a.Koszul Origin
set_option autoImplicit false

variable {V : Type*} [Fintype V] {d : ℕ}

@[expose] def PositiveTrace (Δ : Complex V) (θ : Fin d → V → ℝ)
    (tr : Canonical.Ring Δ θ →ₗ[ℝ] ℝ) :=
  Socle (linear Δ θ) d tr ∧ ∀ s : Facet Δ d, 0 < tr (square Δ θ s.val)

@[expose] def HardLefschetz (Δ : Complex V) (θ : Fin d → V → ℝ) :=
  ∀ i r : ℕ, i+i+r = d → Regular (linear Δ θ ^ i) ((descend Δ θ 1)^r)

@[expose] def HodgeRiemann (Δ : Complex V) (θ : Fin d → V → ℝ) :=
  ∀ tr, PositiveTrace Δ θ tr → ∀ i r : ℕ, i+i+r = d →
    ∀ a ∈ linear Δ θ ^ i, (descend Δ θ 1)^(r+1)*a = 0 → a ≠ 0 →
      0 < (-1:ℝ)^i * tr ((descend Δ θ 1)^r * a * a)

variable [DecidableEq V] {Δ : Complex V} {θ : Fin d → V → ℝ}
    (p : Boundary Δ (Submodule.span ℝ (Set.range (prepend 1 θ))))
    (z : Centered θ) (full : finrank ℝ (Submodule.span ℝ (Set.range (prepend 1 θ))) = d+1)
    {tr : Canonical.Ring Δ θ →ₗ[ℝ] ℝ}
local notation "F" => Facet Δ d
local notation "A" => Canonical.Ring Δ θ
local notation "U" => linear Δ θ
local notation "m" => square Δ θ
local notation "l" => descend Δ θ 1

namespace PositiveTrace
include p z

theorem extensions {r s : Finset V} (face : Δ.face s) (sub : r ⊆ s) :
    ∃ b : V → ℝ, (∀ i ∈ s, b i = 0) ∧ (∀ i ∉ s, 0 < b i) ∧
      m r * l = ∑ i, b i • m (insert i r) := by
  obtain ⟨a,ha,one,lt⟩ := Facet.expose p z face
  have zero : descend Δ θ a = 0 := LinearMap.mem_ker.mp (by rw [descend_ker]; exact ha)
  let b := (1 : V → ℝ) - a
  have bz (i : V) (hi : i ∈ s) : b i = 0 := sub_eq_zero.mpr (one i hi).symm
  have eq : l = descend Δ θ b := by rw [show b = 1-a from rfl,map_sub,zero,sub_zero]
  refine ⟨b,bz,fun i hi => sub_pos.mpr (lt _ hi),?_⟩
  rw [eq]
  change m r * Canonical.project Δ θ (form b) = _
  rw [form,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,mul_smul_comm]
  by_cases hi : i ∈ r
  · rw [bz _ (sub hi),zero_smul,zero_smul]
  rw [square,square,Finset.prod_insert hi,mul_comm]
  rfl

private theorem ridge {r : Finset V} {i j : V} (ji : j ≠ i)
    (all : ∀ t, t ∉ r ∧ Δ.face (insert t r) ↔ t = i ∨ t = j) :
    ∃ c : ℝ, 0 < c ∧ m r * l = c • m (insert j r) := by
  obtain ⟨_,face⟩ := (all i).mpr (Or.inl rfl)
  obtain ⟨b,bz,pos,eq⟩ := extensions (θ:=θ) p z face (Finset.subset_insert _ _)
  have miss := ((all j).mpr (Or.inr rfl)).1
  refine ⟨b j,pos _ (by simp [ji,miss]),?_⟩
  rw [eq,Finset.sum_eq_single j]
  · intro t _ ne
    by_cases mem : t ∈ insert i r
    · rw [bz _ mem,zero_smul]
    have bad : ¬ Δ.face (insert t r) := fun h =>
      mem (Finset.mem_insert.mpr (Or.inl (((all t).mp
        ⟨fun ht => mem (Finset.mem_insert_of_mem ht),h⟩).resolve_right ne)))
    rw [nonface_zero bad,smul_zero]
  simp

private theorem closed (tr : A →ₗ[ℝ] ℝ) :
    Δ.ClosedAcross d (fun s => tr (m s) ≤ 0) := by
  intro r _ _ i j ne e hi
  obtain ⟨a,pa,eq⟩ := ridge (θ:=θ) p z ne.symm e
  obtain ⟨b,pb,eq'⟩ := ridge (θ:=θ) p z ne
    (fun t => (e t).trans or_comm)
  have test := congrArg tr (eq.symm.trans eq')
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul] at test
  exact nonpos_of_mul_nonpos_right
    (test.trans_le (mul_nonpos_of_nonneg_of_nonpos pb.le hi)) pa

include full

theorem exists_trace : ∃ tr : A →ₗ[ℝ] ℝ, PositiveTrace Δ θ tr := by
  classical
  have interp := Section.interpolate p z
  have r := Section.dim full
  obtain ⟨P⟩ := Facet.samples interp r
  obtain ⟨S⟩ := P.shell p z r
  obtain ⟨s,hs⟩ := S.bottom
  have nz := S.facet_ne interp (P.nonzero S interp) s
  obtain ⟨f,soc⟩ := polytope_socle p z full
  have fs : f (m s.val) ≠ 0 := by
    intro e
    apply nz
    apply soc.top _ _ e
    rw [← component]
    have h := MvPolynomial.IsHomogeneous.prod s.val MvPolynomial.X (fun _ => 1)
      (fun i _ => MvPolynomial.isHomogeneous_X ℝ i)
    simp only [Finset.sum_const,smul_eq_mul,mul_one,s.property.2] at h
    refine ⟨_,(MvPolynomial.mem_homogeneousSubmodule _ _).mpr h,?_⟩
    rw [AlgHom.toLinearMap_apply,map_prod]; rfl
  have orient : ∃ g : A →ₗ[ℝ] ℝ, Socle U d g ∧ 0 < g (m s.val) := by
    rcases lt_or_gt_of_ne fs with neg|pos
    · refine ⟨-f,⟨soc.lower,?_,?_⟩,neg_pos.mpr neg⟩
      · intro a ha z
        exact soc.top _ ha (neg_eq_zero.mp z)
      intro i hi a ha
      rw [LinearMap.neg_apply,soc.low i hi a ha,neg_zero]
    exact ⟨_,soc,pos⟩
  obtain ⟨g,good,pos⟩ := orient
  refine ⟨g,good,fun t => lt_of_not_ge ?_⟩
  intro bad
  exact pos.not_ge (S.descend (closed p z g) (s:=t) bad hs)

theorem positive (t : PositiveTrace Δ θ tr) {s : Finset V} (face : Δ.face s)
    {k : ℕ} (size : s.card+k = d) : 0 < tr (m s * l^k) := by
  induction k generalizing s with
  | zero =>
    rw [pow_zero,mul_one]
    exact t.2 ⟨s,face,size⟩
  | succ k ih =>
    obtain ⟨u,sub⟩ := Facet.complete p z (Section.dim full) face
    have le : s.card < u.val.card := by rw [u.property.2]; omega
    obtain ⟨j,ju,js⟩ := Finset.exists_mem_notMem_of_card_lt_card le
    obtain ⟨b,bz,pos,eq⟩ := extensions (θ:=θ) p z face le_rfl
    rw [pow_succ',← mul_assoc,eq,Finset.sum_mul,map_sum]
    have step (i : V) (is : i ∉ s) (f : Δ.face (insert i s)) :
        0 < tr (b i • m (insert i s) * l^k) := by
      rw [smul_mul_assoc,map_smul,smul_eq_mul]
      exact mul_pos (pos _ is) (ih f (by rw [Finset.card_insert_of_notMem is]; omega))
    apply Finset.sum_pos'
    · intro i _
      by_cases mem : i ∈ s
      · rw [bz _ mem,zero_smul,zero_mul,map_zero]
      by_cases ok : Δ.face (insert i s)
      · exact (step i mem ok).le
      rw [nonface_zero ok,smul_zero,zero_mul,map_zero]
    exact ⟨j,Finset.mem_univ _,step j js (Δ.down
      (Finset.insert_subset_iff.mpr ⟨ju,sub⟩) u.property.1)⟩

theorem volume (t : PositiveTrace Δ θ tr) : 0 < tr (l^d) := by
  have h := positive p z full t Δ.empty (k:=d) (by simp)
  simpa only [square,Finset.prod_empty,one_mul] using h

theorem vertex_pos (t : PositiveTrace Δ θ tr) (v : V) {k : ℕ} (eq : k+1=d) :
    0 < tr (vertex Δ θ v * l^k) := by
  have h := positive p z full t (Δ.vertex v) (k:=k) (by rw [Finset.card_singleton]; omega)
  simpa only [square,Finset.prod_singleton] using h

#print axioms exists_trace
#print axioms vertex_pos
end PositiveTrace
end KiwiLean.R420
