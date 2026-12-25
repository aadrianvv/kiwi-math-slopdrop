import KiwiLean.R420.CircuitConnectedFlip
import KiwiLean.R420.CircuitOrientationChoice
import KiwiLean.R420.PositiveSupportPath
import KiwiLean.R420.SingleWallSplit

/-! # Transport of all physical indices along an actual one-wall segment
A vanishing circuit equation can be entirely inactive, in which case every
physical fiber is simple. Otherwise its unique nonsimple vertex is found,
the smaller circuit simplex is oriented, and opposite half-segments are
compared. Nothing requires the original rays to form an affine uniform
configuration; only the d-column minors need be nonzero. -/
noncomputable section
namespace KiwiLean.R420.Wall
open Module Filter Set
open scoped Topology
set_option autoImplicit false
universe w
variable {V : Type w} [Fintype V] [DecidableEq V] {d e : ℕ} {θ : Fin d→V→ℝ}
local notation "H" => (Submodule.span ℝ (Set.range θ))

theorem good_along_one_cut (R : DualPivot.RowFrame H d) (dim : finrank ℝ H=d)
    (edge : e+1=d) (big : 2≤d) (lower : HRIn.{w} e) (center : ∀x : H,(∀j,x.val j≤0) → x=0)
    (c : FullCircuits V d → V→ℝ) (norm : ∀Q,∃w,NormalizedRelation θ Q.val w (c Q))
    (equations : ∀ Q t,equation (c Q) t=0 ↔ ∃x : H,∀j∈Q.val,x.val j=t j)
    (a b : V→ℝ) (pa : a∈positiveSupport) (pb : b∈positiveSupport)
    (oa : ordinary (fun i=>equation (c i)) a) (ob : ordinary (fun i=>equation (c i)) b)
    (one : oneWall (fun i=>equation (c i)) a b) (good : GoodAt R a) : GoodAt R b := by
  classical
  let s := seg a b
  let f := fun i=>equation (c i)
  have so : Continuous s := by
    change Continuous (fun t : ℝ=>(1-t) • a+t • b)
    fun_prop
  have pos (u : ℝ) (hu : u∈Icc (0:ℝ) 1) : s u∈positiveSupport :=
    positiveSupport_convex pa pb (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel _ _)
  have nzSimple (u : ℝ) (free : ordinary f (s u)) :
      ∀z : DualPivot.Nodes H (s u),(DualPivot.active (s u) z.val).card=d :=
    DualPivot.simple_away dim (fun j h=>free j ((equations j _).mpr h))
  have from_simple (fiber : ∀u∈Icc (0:ℝ) 1,∀z : DualPivot.Nodes H (s u),(DualPivot.active (s u) z.val).card=d) :
      GoodAt R b := by
    apply good_on_simple_family (a:=a) (b:=b) R dim edge lower (s '' Icc (0:ℝ) 1) (isPreconnected_Icc.image _ so.continuousOn) center
    · rintro _ ⟨u,hu,rfl⟩; exact pos u hu
    · rintro _ ⟨u,hu,rfl⟩; exact fiber u hu
    · exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp [s,seg]⟩
    · exact ⟨1,⟨zero_le_one,le_rfl⟩,by simp [s,seg]⟩
    exact good
  rcases oneWall_split f a b oa ob one with no | ⟨u,Q,hu,zero,transverse,other,rest⟩
  · exact from_simple fun x hx=>nzSimple x (no x hx)
  by_cases regular : ∀z : DualPivot.Nodes H (s u),(DualPivot.active (s u) z.val).card=d
  · apply from_simple
    intro x hx
    by_cases same : x=u
    · subst x
      exact regular
    exact nzSimple x (rest x hx same)
  push Not at regular
  obtain ⟨sing,unequal⟩ := regular
  have unique (A : FullCircuits V d) (cut : ∃x : H,∀j∈A.val,x.val j=s u j) : A.val=Q.val := by
    have eq : A=Q := by
      by_contra ne
      exact other _ ne ((equations _ _).mpr cut)
    exact congrArg Subtype.val eq
  have tight := (DualPivot.regular_or_circuit sing dim Q.val unique).resolve_left unequal
  have otherSimple := DualPivot.only_one_singular sing Q.val tight dim unique
  obtain ⟨w,n⟩ := norm Q
  have poswall := pos u ⟨hu.1.le,hu.2.le⟩
  obtain ⟨w₀,q,nq,order,ker⟩ := choose_small_negative n poswall ((equation_val _ _).symm.trans zero)
  have trans : value q (b-a)≠0 := fun h=>transverse ((equation_val _ _).trans ((ker _).mp h))
  let L := s '' Ico (0:ℝ) u
  let K := s '' Ioc u (1:ℝ)
  have lc : IsPreconnected L := isPreconnected_Ico.image _ so.continuousOn
  have kc : IsPreconnected K := isPreconnected_Ioc.image _ so.continuousOn
  have ls : ∀x∈L,SimplePositive θ x := by
    rintro _ ⟨z,hz,rfl⟩
    have mem : z∈Icc (0:ℝ) 1 := ⟨hz.1,(hz.2.trans hu.2).le⟩
    exact ⟨pos z mem,nzSimple z (rest z mem hz.2.ne)⟩
  have ks : ∀x∈K,SimplePositive θ x := by
    rintro _ ⟨z,hz,rfl⟩
    have mem : z∈Icc (0:ℝ) 1 := ⟨(hu.1.trans hz.1).le,hz.2⟩
    exact ⟨pos z mem,nzSimple z (rest z mem hz.1.ne')⟩
  have la : a∈L := ⟨0,⟨le_rfl,hu.1⟩,by simp [s,seg]⟩
  have kb : b∈K := ⟨1,⟨hu.2,le_rfl⟩,by simp [s,seg]⟩
  have short : ∀ᶠ h : ℝ in 𝓝 0,0<h→s u+h • (b-a)∈K ∧ s u+h • (-(b-a))∈L := by
    filter_upwards [gt_mem_nhds hu.1,gt_mem_nhds (sub_pos.mpr hu.2)] with h hle hlt
    intro hp
    constructor
    · exact ⟨u+h,⟨by linarith,by linarith⟩,seg_at_displacement a b u h⟩
    exact ⟨u+(-h),⟨by linarith,by linarith⟩,by
      rw [show s (u+(-h))=s u+(-h) • (b-a) from seg_at_displacement a b u (-h),neg_smul,smul_neg]⟩
  rcases lt_or_gt_of_ne trans with minus|plus
  · have sign : 0<value q (-(b-a)) := by
      rw [←equation_val,map_neg,equation_val]
      exact neg_pos.mpr minus
    apply (good_across_components R dim Q.property edge big nq sing tight otherSimple poswall center sign order
      lower L K lc kc ls ks ?_ la kb).mp good
    filter_upwards [short] with h z using fun hp=>by simpa only [neg_neg] using And.symm (z hp)
  exact (good_across_components R dim Q.property edge big nq sing tight otherSimple poswall center plus order
    lower K L kc lc ks ls short kb la).mpr good

#print axioms good_along_one_cut
end KiwiLean.R420.Wall
