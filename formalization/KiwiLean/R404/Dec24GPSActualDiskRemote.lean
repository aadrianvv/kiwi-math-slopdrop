import KiwiLean.R404.Dec24GPSRemoteReference
import KiwiLean.R404.Dec24GPSNativeBlockMixing

/-! No chosen boundary colouring or assumed RSW: the reference coefficient
is the actual occupation probability of the Euclidean lattice disk of radius
twice the observation buffer, conditioned only on reaching the prescribed
inner disk. A fixed failure factor works over all scales and remote events. -/
noncomputable section
namespace KiwiLean.R404.GPSOccupation
open Set Real MeasureTheory ProbabilityTheory KiwiLean.R404.Triangular KiwiLean.R398.Arm
open scoped ENNReal BigOperators Classical

theorem actual_disk_remote_response :
    ∃q : ℝ, 0<q ∧ q<1 ∧ ∀ {ℓ : ℝ}, 1≤ℓ → ∀ {b m : ℕ}, 5≤b → 200*ℓ≤(b:ℝ) →
      ∀ {z : Site}, z∈disk ℓ → ∀ {U : Set Site}, Domain U → boxAround 0 (b*1024^m)⊆U →
      ∀ keep : Set (exteriorCoordinates U (b*1024^m) → Bool),
      let n := b*1024^m
      let V := disk (2*(n:ℝ))
      let a := (reachLaw V (100*ℓ)).real (occupiedSites V {z})
      let B := project (exteriorCoordinates U n) ⁻¹' keep
      |(siteLaw critical).real (occupiedSites U {z}∩B)-a*(siteLaw critical).real (reach U (100*ℓ)∩B)| ≤
        (q^m*diskProb (49*ℓ)) * (siteLaw critical).real (reach U (100*ℓ)∩B) := by
  obtain ⟨p,hp⟩ := actual_area_rsw
  obtain ⟨c,hc⟩ := hp.annularSearch
  have hb := circuitFailureFactor_bounds hp.attachment hc
  refine ⟨_,hb.1,hb.2,?_⟩
  intro ℓ lp b m minB wide z close U dom inside keep
  let n := b*1024^m
  have target : disk (100*ℓ) ⊆ boxAround 0 b := by
    intro x hx
    apply mem_boxAround_zero.mpr
    have H := latticeRadius_le_twice_euclidean x
    have d : euclideanRadius x≤100*ℓ := hx
    exact_mod_cast (show (siteRadius x:ℝ)≤(b:ℝ) by linarith only [H,d,wide])
  have incl : boxAround 0 n⊆disk (2*(n:ℝ)) := by
    intro x hx
    have e : (siteRadius x:ℝ)≤(n:ℝ) := by exact_mod_cast mem_boxAround_zero.mp hx
    exact (euclideanRadius_le_lattice x).trans (by linarith only [e])
  exact remote_site_reference_domain hp.attachment hc actual_area_exterior lp minB target close dom
    (disk_domain (show 0≤2*(n:ℝ) by positivity)) inside incl keep

#print axioms actual_disk_remote_response
end KiwiLean.R404.GPSOccupation
end

