import KiwiLean.S0047.SignedHorizontalCut
/-! Flip projections of a genuine band need not supply all types in either sign.
We split only the detecting map. The original, globally projected cyclic square
is stable under exchange, including when a band vector itself is not fixed. -/
namespace KiwiLean.S0047.Cut
noncomputable section
open OAI.Saxl
open scoped TensorProduct

def sectorProj (n d : ℕ) (p : Bool) : Representation.IntertwiningMap (wordRep n (d*d)) (wordRep n (d*d)) :=
  Representation.IntertwiningMap.id _ + flipSign ℂ p • pairFlip n d

lemma sectorProj_apply {n d : ℕ} (p : Bool) (x : WordSpace n (d*d)) :
    sectorProj n d p x = x+flipSign ℂ p • pairFlip n d x := rfl

lemma sectorProj_eigen {n d : ℕ} (p : Bool) (x : WordSpace n (d*d)) :
    pairFlip n d (sectorProj n d p x)=flipSign ℂ p • sectorProj n d p x := by
  cases p <;> simp [sectorProj_apply,flipSign,pairFlip_involutive n d x,add_comm]

lemma some_sector {n d : ℕ} (x : WordSpace n (d*d)) (hx : x≠0) : ∃ p, sectorProj n d p x≠0 := by
  by_contra he; push Not at he; apply hx; funext w
  have P := congrFun (he true) w; have N := congrFun (he false) w
  simp only [sectorProj_apply,flipSign,ite_true,Bool.false_eq_true,ite_false,one_smul,neg_one_smul,
    Pi.add_apply,Pi.neg_apply,Pi.zero_apply] at P N
  change x w=0
  linear_combination (P+N)/2

lemma positionProduct_add_right {n a b d : ℕ} (e : Fin n ≃ Fin a ⊕ Fin b) (x : WordSpace a d) (y z : WordSpace b d) :
    positionProduct e x (y+z)=positionProduct e x y+positionProduct e x z := by
  funext w; exact mul_add _ _ _

lemma positionProduct_smul_right {n a b d : ℕ} (e : Fin n ≃ Fin a ⊕ Fin b) (x : WordSpace a d) (y : WordSpace b d) (c : ℂ) :
    positionProduct e x (c • y)=c • positionProduct e x y := by
  funext w; exact mul_left_comm _ _ _

theorem sectorProj_product {n a b d : ℕ} (e : Fin n ≃ Fin a ⊕ Fin b) (p q : Bool)
    (v : WordSpace a (d*d)) (u : WordSpace b (d*d)) (hv : pairFlip a d v=flipSign ℂ p • v) :
    sectorProj n d (p==q) (positionProduct e v u)=positionProduct e v (sectorProj b d q u) := by
  rw [sectorProj_apply,flip_positionProduct,hv,positionProduct_smul_left,sectorProj_apply,
    positionProduct_add_right,positionProduct_smul_right,smul_smul]
  congr 1
  cases p <;> cases q <;> norm_num [flipSign]

theorem projected_flip_mem (m s : ℕ) {w} (hw : w∈cyclic (wordRep _ _) (sameHighProjection _ _ _ s (staircaseWord m))) :
    pairFlip _ _ w∈cyclic (wordRep _ _) (sameHighProjection _ _ _ s (staircaseWord m)) := by
  let A := sameHighProjection (staircase m).card ((staircase m).colLen 0) ((staircase m).colLen 0) s
  obtain ⟨x,hx⟩ := cyclicMap_surjective A (staircaseWord m) ⟨w,hw⟩
  have E : A x.val=w := congrArg Subtype.val hx
  rw [←E,sameHigh_flip]
  exact intertwiner_cyclic_mem A (staircaseWord m) _ (pairFlip_mem_cyclic m x.property)

theorem product_signed_cut_range (h s : ℕ) (p q : Bool) (v) (hv : v∈cyclic (wordRep _ _) (shiftedStairWord h s))
    (hf : pairFlip _ _ v=flipSign ℂ p • v) :
    cyclic (wordRep _ _) (positionProduct (cutPositions h s) v (sectorProj _ _ q (stairBandWord h s))) ≤
      (signedCutMap (h+s) s (p==q)).range := by
  let e := cutPositions h s; let u := stairBandWord h s
  let V := cyclic (wordRep _ _) (sameHighProjection _ _ _ s (staircaseWord (h+s)))
  have hb : positionProduct e v u ∈ V.toSubmodule := by
    change _ ∈ cyclic (wordRep _ _) (sameHighProjection _ _ _ s (staircaseWord (h+s)))
    rw [staircase_cut_factor]; exact product_mem_cyclic e _ u v u hv (mem_cyclic _ _)
  have hc : sectorProj _ _ (p==q) (positionProduct e v u) ∈ V.toSubmodule :=
    V.toSubmodule.add_mem hb (V.toSubmodule.smul_mem _ (projected_flip_mem (h+s) s hb))
  rw [←sectorProj_product _ _ _ _ _ hf]
  intro y hy
  exact (signedCutMap_range _ _ _ _).mpr ⟨(cyclic_le _ _ _).mpr hc hy,
    eigen_orbit (p==q) _ (sectorProj_eigen _ _) _ hy⟩

theorem sector_band_alphabet (h s : ℕ) (q : Bool) :
    sectorProj _ _ q (stairBandWord h s) ∈ alphabetSub _ _ (fun z => ¬s ≤ ((finProdFinEquiv.symm z).1).val) := by
  apply Submodule.add_mem _ (stairBandWord_alphabet h s)
  apply Submodule.smul_mem
  change pairFlip _ _ (wordTensor _ _ _ (bandRowWord h s ⊗ₜ[ℂ] bandColumnWord h s)) ∈ _
  rw [pairFlip_wordTensor,TensorProduct.comm_tmul]
  exact pairWord_mem_alphabetLeft (fun a => ¬s≤a.val) _ _ (bandColumnWord_alphabet h s)

#print axioms product_signed_cut_range
end
end KiwiLean.S0047.Cut
