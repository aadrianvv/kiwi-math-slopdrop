module

public import KiwiLean.R420.MovingProduct
public import KiwiLean.R420.Center

/-! # Splitting off the affine rows -/
public section
noncomputable section
namespace KiwiLean.R420.Origin
open Module Set P26a.Koszul
set_option autoImplicit false

variable {V : Type*} {d : ℕ} (p : Fin d → V → ℝ)
local notation "U" => ℝ × (Fin d → ℝ)
local notation "B" => Submodule.span ℝ (range (prepend 1 p))

@[expose] def evalBase : Dual ℝ U →ₗ[ℝ] (V → ℝ) where
  toFun f v := f (point p v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem affine_range : LinearMap.range (evalBase p) = B := by
  apply le_antisymm
  · rintro _ ⟨f,rfl⟩
    have e : evalBase p f = f (1,0) • (1 : V → ℝ) +
        ∑ i, f (0,Pi.single i 1) • p i := by
      funext v
      have h : point p v = ((1:ℝ),(0 : Fin d → ℝ)) +
          ∑ i, p i v • ((0:ℝ),Pi.single i (1:ℝ)) := by
        apply Prod.ext
        · simp [point,Prod.fst_sum]
        ext j
        simp [point,Prod.snd_sum,Finset.sum_apply,Pi.single_apply]
      change f (point p v) = _
      rw [h,map_add,map_sum]
      simp only [map_smul,Pi.smul_apply,Pi.one_apply,Pi.add_apply,smul_eq_mul,
        Finset.sum_apply,mul_one]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
    rw [e]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Section.one_mem p))
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (Section.angular_le p (Submodule.subset_span (mem_range_self i))))
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  refine Fin.cases ?_ (fun j => ?_) i
  · exact ⟨LinearMap.fst ℝ ℝ (Fin d → ℝ),rfl⟩
  exact ⟨(LinearMap.proj j).comp (LinearMap.snd ℝ ℝ (Fin d → ℝ)),rfl⟩

variable {L : Submodule ℝ (V → ℝ)}

theorem rows_exist :
    Nonempty (Rows B L (point p) (L ⧸ (B).comap L.subtype)) := by
  let N := (B).comap L.subtype
  obtain ⟨z,e⟩ := N.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr N.mkQ_surjective)
  obtain ⟨r,h⟩ := (evalBase p).rangeRestrict.exists_rightInverse_of_surjective
    (evalBase p).range_rangeRestrict
  let diff := L.subtype - L.subtype.comp (z.comp N.mkQ)
  have im (x : L) : diff x ∈ LinearMap.range (evalBase p) := by
    rw [affine_range]
    change x - z (N.mkQ x) ∈ N
    rw [← Submodule.Quotient.mk_eq_zero]
    change N.mkQ (x - z (N.mkQ x)) = 0
    rw [map_sub,sub_eq_zero]
    exact (DFunLike.congr_fun e (N.mkQ x)).symm
  let q := diff.codRestrict _ im
  refine ⟨⟨z,N.mkQ,r.comp q,fun x => DFunLike.congr_fun e x,
    fun f => (affine_range p).le (LinearMap.mem_range_self _ f),
    fun x hx => (Submodule.Quotient.mk_eq_zero N).mpr hx,?_⟩⟩
  intro x v
  have g : evalBase p (r (q x)) = diff x := congrArg Subtype.val (DFunLike.congr_fun h (q x))
  have gv : r (q x) (point p v) = x.val v - (z (N.mkQ x)).val v := congrFun g v
  rw [LinearMap.comp_apply,gv,add_sub_cancel]

#print axioms rows_exist
open Filter Topology

theorem crease_of_charts [Fintype V] {D : Type*} [AddCommGroup D] [Module ℝ D]
    {adj : V → V → Prop} {o : Fin d → ℝ}
    (P : (V → ℝ) →ₗ[ℝ] (V → ℝ) →ₗ[ℝ] D)
    (G : PolyGraph B adj) (le : B ≤ L) (extra : ¬ L ≤ B)
    (sym : ∀ x y, P x y = P y x)
    (edge : ∀ v w, adj v w → ∃ f : Dual ℝ D, ∀ x y, f (P x y) = x v * y w + y v * x w)
    (near : ∀ᶠ u in 𝓝 o, Nonempty (Chart P p L u)) :
    ∃ h ∈ B, Separates adj h ∧ (fun i => max (h i) 0) ∈ L := by
  let N := (B).comap L.subtype
  have : Nontrivial (L ⧸ N) := by
    change ¬ ∀ ⦃x⦄, x ∈ L → x ∈ B at extra
    push Not at extra
    obtain ⟨x,hx,out⟩ := extra
    exact ⟨N.mkQ ⟨x,hx⟩,0,fun e => out ((Submodule.Quotient.mk_eq_zero N).mp e)⟩
  exact moving_product G (Section.one_mem p) le
    (fun i => Section.angular_le p (Submodule.subset_span (mem_range_self i)))
    sym edge near (rows_exist p).some

#print axioms crease_of_charts
end KiwiLean.R420.Origin
