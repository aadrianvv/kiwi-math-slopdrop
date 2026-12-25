import KiwiLean.R420.CircuitActiveInterpolation
import KiwiLean.R420.CircuitWallKernel

/-! # The smaller-side wall has no hidden kernel, including a disappearing vertex

Use the genuine physical variable set W. If all circuit coordinates remain,
the smaller nonface detects every supported class. If any one coordinate
disappears, its absence makes interpolation onto the whole remaining circuit;
then *every* linear form kills a supported class. Socle duality rules this
out below the top degree. No fake vertex is introduced for a singleton flip.
-/
noncomputable section
namespace KiwiLean.R420.Wall
open P26a.FaceRing P26a.FaceRing.Canonical
set_option autoImplicit false
variable {V W : Type*} [Fintype W] {d i r : ℕ} {θ : Fin d→V→ℝ} {C : Finset V}

theorem supported_zero_if_full {Φ : Fin d→W→ℝ} {T : Finset W} {Δ : Complex W}
    {τ : Canonical.Ring Δ Φ→ₗ[ℝ] ℝ} (soc : Socle (linear Δ Φ) d τ) (small : i<d)
    (full : ∀ b : W→ℝ,∃h∈Submodule.span ℝ (Set.range Φ),∀j∈T,h j=b j)
    {a : Canonical.Ring Δ Φ} (aI : a∈(linear Δ Φ)^i) (sup : Supported Δ Φ T a) : a=0 := by
  classical
  apply soc.lower _ small _ aI
  intro u hu
  obtain ⟨b,hb⟩ : ∃ b, Origin.descend Δ Φ b=u := by
    rw [←pow_one (linear Δ Φ),← component] at hu
    obtain ⟨p,hp,rfl⟩ := hu
    obtain ⟨b,rfl⟩ := form_exists hp
    exact ⟨b,rfl⟩
  obtain ⟨h,hh,co⟩ := full b
  rw [←Origin.descend_ker,LinearMap.mem_ker] at hh
  rw [←hb,←sub_zero (Origin.descend Δ Φ b),←hh,←map_sub,hh]
  change Canonical.project Δ Φ (form (b-h))*a=0
  rw [form,map_sum,Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_smul,smul_mul_assoc]
  by_cases hj : j∈T
  · rw [Pi.sub_apply,co j hj,sub_self,zero_smul]
  exact congrArg ((b-h) j • ·) (sup _ hj) |>.trans (smul_zero _)

theorem reindexed_exposed [Fintype V] (f : W↪V) {t : V→ℝ} (positive : ∀j,0<t j)
    (sing : DualPivot.Nodes (Submodule.span ℝ (Set.range θ)) t)
    (tight : DualPivot.active t sing.val=C) :
    Exposed (rowChart θ f t) (Anchored.activePart f C) 1 := by
  classical
  refine ⟨chartMap f t sing.val.val,(chart_span f t).symm ▸ ⟨sing.val.val,sing.val.property,rfl⟩,?_,?_⟩
  · intro j hj
    change 1=sing.val.val (f j)/t (f j)
    exact ((div_eq_one_iff_eq (positive _).ne').mpr
      (DualPivot.mem_active.mp (tight ▸ Anchored.mem_activePart.mp hj))).symm
  intro j hj
  change sing.val.val (f j)/t (f j)<1
  apply (div_lt_one (positive _)).mpr
  exact lt_of_le_of_ne (sing.property.1 _) (fun e=>hj
    (Anchored.mem_activePart.mpr (tight ▸ DualPivot.mem_active.mpr e)))

theorem smaller_wall_regular [Fintype V] (f : W↪V) (Δ : Complex W)
    (t : V→ℝ) (positive : ∀j,0<t j) (fit : DeleteFit θ C)
    (sing : DualPivot.Nodes (Submodule.span ℝ (Set.range θ)) t)
    (tight : DualPivot.active t sing.val=C) {S : Finset V} (sub : S⊆C)
    (bad : ¬sideFace f Δ S) (small : i+S.card≤d) (below : i<d)
    (tr : Canonical.Ring Δ (rowChart θ f t)→ₗ[ℝ] ℝ) (soc : Socle (linear Δ (rowChart θ f t)) d tr)
    (offC : OutsideSigns Δ (rowChart θ f t) (Anchored.activePart f C) 1 tr i r) :
    Regular ((linear Δ (rowChart θ f t))^i) (Origin.descend Δ (rowChart θ f t) 1 ^ (r+1)) := by
  classical
  intro a kernel
  apply Subtype.ext
  have sup := supported_of_wall_kernel (reindexed_exposed f positive sing tight) offC a.property kernel
  by_cases live : ∀j∈S,j∈Set.range f
  · have card : (Anchored.activePart f S).card=S.card := by
      have eq : (Anchored.activePart f S).map f=S := by
        ext j
        rw [Finset.mem_map]
        exact ⟨fun ⟨k,hk,e⟩=>e ▸ Anchored.mem_activePart.mp hk,
          fun hj=>by rcases live j hj with ⟨k,rfl⟩;exact ⟨k,Anchored.mem_activePart.mpr hj,rfl⟩⟩
      exact (Finset.card_map f).symm.trans (congrArg Finset.card eq)
    exact nonface soc (chart_circuit fit f t (fun j=>(positive _).ne')) a.property sup
      (fun j hj=>Anchored.mem_activePart.mpr (sub (Anchored.mem_activePart.mp hj)))
      (by rw [card];exact small) (fun face=>bad ⟨live,face⟩)
  push Not at live
  obtain ⟨j,hj,gone⟩ := live
  exact supported_zero_if_full soc below (chart_full_of_missing fit f t (fun k=>(positive _).ne') (sub hj) gone)
    a.property sup

#print axioms reindexed_exposed
#print axioms smaller_wall_regular
end KiwiLean.R420.Wall
