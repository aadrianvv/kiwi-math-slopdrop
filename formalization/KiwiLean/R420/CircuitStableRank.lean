import KiwiLean.R420.CircuitGhostRaw

/-! The ambient representative space can be much larger than either physical
grade. The true dimension bound nevertheless holds at *every* support;
full rank at a singular support therefore fixes both inertia indices in an
open neighborhood of it, without already assuming chamber regularity. -/
noncomputable section
namespace KiwiLean.R420.Wall
open P26a.FaceRing P26a.FaceRing.Canonical Signature Module Filter
open scoped Topology
set_option autoImplicit false

theorem full_rank_neighborhood {E X : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] (A : X→E→ₗ[ℝ] E→ₗ[ℝ] ℝ)
    (x₀ : X) (m : ℕ) (cont : ∀u v, Continuous (fun t=>A t u v))
    (sym : ∀t u v,A t u v=A t v u) (cap : ∀t,finrank ℝ (A t).range≤m)
    (full : finrank ℝ (A x₀).range=m) :
    ∀ᶠ s in 𝓝 x₀,Inertia (A s) (pos (A x₀)) (neg (A x₀)) := by
  filter_upwards [lower_open (a:=x₀) cont] with s h
  apply of_bounds (sym s) _ h.1 h.2
  rw [sum_rank (sym x₀),full]
  exact cap s

variable {V W : Type*} [Fintype V] [Fintype W] {d : ℕ} {θ : Fin d→V→ℝ}
theorem ghost_rank_cap {f : W→V} (inj : Function.Injective f) (Δ : Complex W)
    (ip : Interpolates Δ (rowOn θ f)) (s : V→ℝ)
    (tr : Canonical.Ring Δ (rowOn θ f)→ₗ[ℝ] ℝ) (i r : ℕ) :
    finrank ℝ (ghostRaw inj Δ s tr i r).range≤finrank ℝ (Grade (linear Δ (rowOn θ f)) i) := by
  let _ := finite_reps V i
  let _ := Canonical.finite ip
  let B := signed (linear Δ (rowOn θ f)) (Origin.descend Δ (rowOn θ f) (s∘f)) tr i r
  have sm (x y : Reps V i) : ghostRaw inj Δ s tr i r x y=ghostRaw inj Δ s tr i r y x :=
    raw_symm _ _
  have g := ghostRaw_indices inj Δ s tr i r
  have a := raw_indices (i:=i) (r:=r) (t:=s∘f) (tr:=tr) ip
  rw [←Signature.sum sm,g.1,g.2,a.1,a.2,Signature.sum signed_symm]
  exact Nat.le.intro (B.finrank_range_add_finrank_ker)

theorem ghost_wall_stable {f : W→V} (inj : Function.Injective f) (Δ : Complex W)
    (ip : Interpolates Δ (rowOn θ f)) (t : V→ℝ)
    (tr : Canonical.Ring Δ (rowOn θ f)→ₗ[ℝ] ℝ) (i r : ℕ)
    (full : finrank ℝ (ghostRaw inj Δ t tr i r).range=finrank ℝ (Grade (linear Δ (rowOn θ f)) i)) :
    ∀ᶠ s in 𝓝 t,Inertia (ghostRaw inj Δ s tr i r)
      (pos (ghostRaw inj Δ t tr i r)) (neg (ghostRaw inj Δ t tr i r)) := by
  let _ := finite_reps V i
  apply full_rank_neighborhood (fun s=>ghostRaw inj Δ s tr i r) t _ _ _ (fun s=>ghost_rank_cap inj Δ ip s tr i r) full
  · intro x y
    have hg : Continuous (fun s : V→ℝ=>s∘f) := continuous_pi fun j=>continuous_apply (f j)
    exact (raw_continuous (Δ:=Δ) (θ:=rowOn θ f) (tr:=tr) (r:=r)
      (ghostDegree inj i x) (ghostDegree inj i y)).comp hg
  exact fun _ _ _=>raw_symm _ _

#print axioms ghost_rank_cap
#print axioms ghost_wall_stable
end KiwiLean.R420.Wall
