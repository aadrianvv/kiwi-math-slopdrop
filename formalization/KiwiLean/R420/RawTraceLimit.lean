import KiwiLean.R420.RawRelationVariation
import KiwiLean.R420.NormalizedTraceFrame

/-! Continuity of the actual normalized top-degree functional of a
simplicial face ring under angular parameter perturbations. The
quotient itself need not have an ambient varying-space topology. -/
noncomputable section
namespace KiwiLean.R420.Wall
open P26a.FaceRing P26a.FaceRing.Canonical MvPolynomial Module Matrix Filter Topology
set_option autoImplicit false
variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

def rawLinear (Δ : Complex V) (θ : Matrix (Fin d) V ℝ)
    (tr : Canonical.Ring Δ θ →ₗ[ℝ] ℝ) : HomRep V d →ₗ[ℝ] ℝ :=
  tr.comp ((Canonical.project Δ θ).toLinearMap.comp (homogeneousSubmodule V ℝ d).subtype)

theorem normalized_raw_limit (Δ : Complex V) (hd : d≠0)
    (θ : Matrix (Fin d) V ℝ)
    (tr : (φ : Matrix (Fin d) V ℝ) → Canonical.Ring Δ φ →ₗ[ℝ] ℝ)
    (anchor : HomRep V d) (base : rawLinear Δ θ (tr θ) anchor = 1)
    (top : ∀ p : HomRep V d, rawLinear Δ θ (tr θ) p=0 →
      Canonical.project Δ θ p.val=0)
    (F : Filter (Matrix (Fin d) V ℝ)) (close : F ≤ 𝓝 θ)
    (norm : ∀ᶠ φ in F, rawLinear Δ φ (tr φ) anchor=1)
    (p : HomRep V d) :
    Tendsto (fun φ => rawLinear Δ φ (tr φ) p) F (𝓝 (rawLinear Δ θ (tr θ) p)) := by
  classical
  let _ : FiniteDimensional ℝ (HomRep V d) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg V ℝ d)
  let I := Fin (finrank ℝ (HomRep V d))
  let b : Basis I ℝ (HomRep V d) := finBasis ℝ _
  let L (φ : Matrix (Fin d) V ℝ) := rawLinear Δ φ (tr φ)
  let value (i : I) := L θ (b i)
  let q (i : I) := b i - value i • anchor
  have zero (i : I) : Canonical.project Δ θ (q i).val = 0 := by
    apply top
    change L θ (b i - value i • anchor)=0
    rw [map_sub,map_smul,show L θ anchor = 1 from base,smul_eq_mul,mul_one]
    exact sub_self _
  choose a c eq all using fun i => relation_variation Δ θ hd (q i) (zero i)
  let frame (φ : Matrix (Fin d) V ℝ) (i : I) :=
    (a i + ∑ j, ∑ v, φ j v • c i j v) + value i • anchor
  have at_base (i : I) : frame θ i = b i := by
    change (a i + ∑ j, ∑ v, θ j v • c i j v) + value i • anchor = b i
    rw [← eq i]
    exact sub_add_cancel _ _
  have coord (i j : I) : Continuous (fun φ : Matrix (Fin d) V ℝ => b.repr (frame φ i) j) := by
    simp only [frame,map_add,map_sum,map_smul,Finsupp.add_apply,Finsupp.finsetSum_apply,
      Finsupp.smul_apply,smul_eq_mul]
    apply Continuous.add _ continuous_const
    apply Continuous.add continuous_const
    apply continuous_finsetSum
    intro l _
    apply continuous_finsetSum
    intro v _
    exact ((continuous_apply v : Continuous (fun z : V→ℝ => z v)).comp
      (continuous_apply l : Continuous (fun A : Matrix (Fin d) V ℝ => A l))).mul continuous_const
  have matrixCont : Continuous (fun φ => (fun i j => b.repr (frame φ i) j : Matrix I I ℝ)) :=
    continuous_matrix coord
  have matrixBase : (fun i j => b.repr (frame θ i) j : Matrix I I ℝ) = (1 : Matrix I I ℝ) := by
    ext i j
    rw [at_base,Basis.repr_self,Finsupp.single_apply,Matrix.one_apply]
  have mtlim : Tendsto (fun φ => (fun i j => b.repr (frame φ i) j : Matrix I I ℝ)) F (𝓝 (1 : Matrix I I ℝ)) := by
    rw [← matrixBase]
    exact matrixCont.continuousAt.tendsto.mono_left close
  have frames : ∀ᶠ φ in F, ∀ i, L φ (frame φ i) = value i := by
    filter_upwards [norm] with φ hφ
    intro i
    have rel := all i φ
    have rz : L φ (a i + ∑ j, ∑ v, φ j v • c i j v) = 0 := by
      change tr φ (Canonical.project Δ φ (a i + ∑ j, ∑ v, φ j v • c i j v : HomRep V d).val)=0
      rw [rel,map_zero]
    change L φ ((a i + ∑ j, ∑ v, φ j v • c i j v) + value i • anchor) = _
    rw [map_add,rz,map_smul,show L φ anchor=1 from hφ,smul_eq_mul,mul_one,zero_add]
  have lim := normalized_frame_limit b frame L value F mtlim frames p
  have e : L θ p = ∑ j, b.repr p j * value j := by
    calc
      L θ p = L θ (∑ j, b.repr p j • b j) := congrArg (L θ) (b.sum_repr p).symm
      _ = _ := by simp only [map_sum,map_smul,value,smul_eq_mul]
  rw [← e] at lim
  exact lim

#print axioms normalized_raw_limit
end KiwiLean.R420.Wall
