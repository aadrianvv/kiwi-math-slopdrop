import KiwiLean.Wave3_7Wedge
import KiwiLean.Wave3_7RationalGraft
import Mathlib.Analysis.Convex.Basic

/-! Euclidean realization of the cap and its wedge fibers used in the prescription.
The chosen parameters have slope b=1 and apex width c=1 in every fiber. -/
namespace KiwiLean.Wave3_7
open Finset
noncomputable section

abbrev WedgeAxis (n i : ℕ) := Fin n ⊕ Option (Fin i)

private def side {n i : ℕ} (a p U : ℕ) (x : WedgeAxis n i → ℝ) : ℝ :=
  a*(∑ j, x (.inl j))+(p*U : ℕ)*x (.inr none)

private def fiber {n i : ℕ} (p : ℕ) (j : Fin i) (x : WedgeAxis n i → ℝ) : ℝ :=
  x (.inr (some j)) + p*x (.inr none)

/-- Half-spaces for the actual k-dilate, including the base y≥0. -/
def wedgeBody (n i a p U k : ℕ) : Set (WedgeAxis n i → ℝ) :=
  {x | (∀ z, 0≤x z) ∧ side a p U x ≤ (a*U*k : ℕ) ∧ ∀ j, fiber p j x ≤ ((1+a)*k : ℕ)}

private theorem side_blend {n i : ℕ} (a p U : ℕ) (x y : WedgeAxis n i → ℝ) (s t : ℝ) :
    side a p U (s • x+t • y)=s*side a p U x + t*side a p U y := by
  simp only [side,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum]; ring

private theorem fiber_blend {n i : ℕ} (p : ℕ) (j : Fin i) (x y : WedgeAxis n i → ℝ) (s t : ℝ) :
    fiber p j (s • x+t • y)=s*fiber p j x+t*fiber p j y := by
  simp only [fiber,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring

theorem wedgeBody_convex (n i a p U k : ℕ) : Convex ℝ (wedgeBody n i a p U k) := by
  intro x hx y hy s t hs ht hst
  obtain ⟨xa,xb,xc⟩ := hx
  obtain ⟨ya,yb,yc⟩ := hy
  refine ⟨fun z => add_nonneg (mul_nonneg hs (xa z)) (mul_nonneg ht (ya z)),?_,?_⟩
  · rw [side_blend]
    exact (add_le_add (mul_le_mul_of_nonneg_left xb hs) (mul_le_mul_of_nonneg_left yb ht)).trans_eq
      (by rw [← add_mul,hst,one_mul])
  · intro j
    rw [fiber_blend]
    exact (add_le_add (mul_le_mul_of_nonneg_left (xc j) hs) (mul_le_mul_of_nonneg_left (yc j) ht)).trans_eq
      (by rw [← add_mul,hst,one_mul])

/-- An integral direction strictly relaxes *all* the nonbase half-spaces. -/
theorem wedgeBody_strict_direction (n i a p U : ℕ) (ha : a<p*U) (hp : 2≤p) :
    ∃ z : WedgeAxis n i → ℤ, z (.inr none)<0 ∧ (∀ j, 0<z (.inl j)) ∧
      (∀ j, 0<z (.inr (some j))) ∧ side a p U (fun j => (z j:ℝ))<0 ∧
      ∀ j, fiber p j (fun l => (z l:ℝ))<0 := by
  let z : WedgeAxis n i → ℤ := Sum.elim (fun _ => 1) (fun j => j.elim (-(n:ℤ)-1) (fun _ => 1))
  refine ⟨z,by simp [z]; omega,fun _ => by simp [z],fun _ => by simp [z],?_,?_⟩
  · simp [side,z]
    have h : (a:ℝ)<(p*U:ℕ) := by exact_mod_cast ha
    push_cast at h
    nlinarith [mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg (α := ℝ) n)]
  · intro j
    simp [fiber,z]
    have h : (2:ℝ)≤p := by exact_mod_cast hp
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) p) (Nat.cast_nonneg (α := ℝ) n)]

private def NatBody (n i a p U k : ℕ) :=
  {z : WedgeAxis n i → ℕ // a*(∑ j, z (.inl j))+(p*U)*z (.inr none) ≤ a*U*k ∧
    ∀ j, z (.inr (some j)) + p*z (.inr none) ≤ (1+a)*k}

private theorem cap_height {n a p U k : ℕ} (hU : 0<U) (w : Cap n a p U k) : p*w.val.2 ≤ a*k := by
  apply Nat.le_of_mul_le_mul_right (c := U) _ hU
  calc
    _ = (p*U)*w.val.2 := by ring
    _ ≤ a*U*k := (Nat.le_add_left _ _).trans w.property
    _ = _ := by ring

private def wedgeNatEquiv (n i a p U k : ℕ) (hU : 0<U) :
    Wedge n a p U k (fun _ : Fin i => 1) (fun _ => 1) ≃ NatBody n i a p U k where
  toFun w := ⟨Sum.elim w.1.val.1 (fun j => j.elim w.1.val.2 (fun t => (w.2 t).val)),
    w.1.property,fun j => by
      have ht := (w.2 j).isLt
      have hb := cap_height hU w.1
      simp only [one_mul] at ht
      change (w.2 j).val+p*w.1.val.2≤(1+a)*k
      simp only [Nat.add_mul,one_mul] at ht ⊢
      omega⟩
  invFun z := ⟨⟨⟨fun j => z.val (.inl j),z.val (.inr none)⟩,z.property.1⟩,fun j =>
    ⟨z.val (.inr (some j)),by
      have h := z.property.2 j
      simp only [one_mul]
      change z.val (.inr (some j)) < (1+a)*k - p*z.val (.inr none)+1
      omega⟩⟩
  left_inv _ := rfl
  right_inv z := by
    apply Subtype.ext; funext j
    cases j with
    | inl j => rfl
    | inr j => cases j <;> rfl

/-- Integer points in the closed convex set are exactly the earlier dependent
wedge type. This includes k=0. -/
def wedgeLatticeEquiv (n i a p U k : ℕ) (hU : 0<U) :
    Wedge n a p U k (fun _ : Fin i => 1) (fun _ => 1) ≃
      {z : WedgeAxis n i → ℤ // (fun l => (z l:ℝ)) ∈ wedgeBody n i a p U k} :=
  (wedgeNatEquiv n i a p U k hU).trans {
    toFun := fun z => ⟨fun j => (z.val j:ℤ),by
      refine ⟨fun j => by dsimp; positivity,?_,?_⟩
      · unfold side; dsimp only; exact_mod_cast z.property.1
      · intro j; unfold fiber; dsimp only; exact_mod_cast z.property.2 j⟩
    invFun := fun z => ⟨fun j => (z.val j).toNat,by
      have hn (j) : 0≤z.val j := by have h := z.property.1 j; dsimp only at h; exact_mod_cast h
      have cast (j) : (((z.val j).toNat:ℕ):ℤ)=z.val j := Int.toNat_of_nonneg (hn j)
      constructor
      · have h := z.property.2.1
        unfold side at h; dsimp only at h
        exact_mod_cast (show (a:ℤ)*(∑ j, (((z.val (.inl j)).toNat:ℕ):ℤ))+
            (p*U:ℕ)*(((z.val (.inr none)).toNat:ℕ):ℤ) ≤ (a*U*k:ℕ) by simp only [cast]; exact_mod_cast h)
      · intro j
        have h := z.property.2.2 j
        unfold fiber at h; dsimp only at h
        exact_mod_cast (show (((z.val (.inr (some j))).toNat:ℕ):ℤ) +
            (p:ℤ)*(((z.val (.inr none)).toNat:ℕ):ℤ) ≤ ((1+a)*k:ℕ) by simp only [cast]; exact_mod_cast h)⟩
    left_inv := fun z => by apply Subtype.ext; funext j; exact Int.toNat_natCast _
    right_inv := fun z => by
      apply Subtype.ext; funext j
      exact Int.toNat_of_nonneg (by have h := z.property.1 j; dsimp only at h; exact_mod_cast h) }

theorem body_scale_iff (n i a p U k : ℕ) (hk : 0<k) (v : WedgeAxis n i → ℝ) :
    (k:ℝ)⁻¹ • v ∈ wedgeBody n i a p U 1 ↔ v ∈ wedgeBody n i a p U k := by
  have kp : (0:ℝ)<k := by exact_mod_cast hk
  have hs : side a p U ((k:ℝ)⁻¹ • v) = (k:ℝ)⁻¹ * side a p U v := by
    simp only [side,Pi.smul_apply,smul_eq_mul,← mul_sum]; ring
  have hf (j : Fin i) : fiber p j ((k:ℝ)⁻¹ • v) = (k:ℝ)⁻¹ * fiber p j v := by
    simp only [fiber,Pi.smul_apply,smul_eq_mul]; ring
  simp only [wedgeBody,Set.mem_ofPred_eq]
  simp only [hs,hf,Pi.smul_apply,smul_eq_mul,Nat.mul_one,Nat.cast_mul]
  simp only [← div_eq_inv_mul,div_le_iff₀ kp,le_div_iff₀ kp,zero_mul]

/-- At every positive dilation the signed-count wedge summand equals the
lattice count of a *fixed* Euclidean convex body in the graft's coordinates. -/
theorem wedge_dilated_count (n i a p U k : ℕ) (hk : 0<k) (hU : 0<U) :
    Nat.card (Wedge n a p U k (fun _ : Fin i => 1) (fun _ => 1)) =
      (dilatedLattice k (wedgeBody n i a p U 1)).ncard := by
  have eqset : dilatedLattice k (wedgeBody n i a p U 1) =
      {z : WedgeAxis n i → ℤ | (fun l => (z l:ℝ)) ∈ wedgeBody n i a p U k} := by
    ext z
    exact body_scale_iff n i a p U k hk _
  rw [eqset,← Nat.card_coe_set_eq]
  exact Nat.card_congr (wedgeLatticeEquiv n i a p U k hU)

/-- Scale m is a fixed physical dilation of the cap in a package, while k
varies as the counting argument. -/
theorem wedge_scaled_count (n i a p U m k : ℕ) (hk : 0<k) (hm : 0<m) (hU : 0<U) :
    Nat.card (Wedge n a p U (m*k) (fun _ : Fin i => 1) (fun _ => 1)) =
      (dilatedLattice k (wedgeBody n i a p U m)).ncard := by
  rw [wedge_dilated_count n i a p U (m*k) (Nat.mul_pos hm hk) hU]
  congr 1; ext z
  change _ ∈ wedgeBody _ _ _ _ _ 1 ↔ _ ∈ wedgeBody _ _ _ _ _ m
  rw [← body_scale_iff n i a p U m hm,smul_smul,Nat.cast_mul,mul_inv]

private def baseEmbedding (n i : ℕ) : ((Fin n → ℝ) × (Fin i → ℝ)) →ₗ[ℝ] (WedgeAxis n i → ℝ) where
  toFun x := Sum.elim x.1 (fun j => j.elim 0 x.2)
  map_add' x y := by funext l; cases l with
    | inl l => rfl
    | inr l => cases l <;> simp
  map_smul' t x := by funext l; cases l with
    | inl l => rfl
    | inr l => cases l <;> simp

private def xVertex (n R : ℕ) (u : Option (Fin n)) (j : Fin n) : ℤ :=
  if u=some j then R else 0
private def tVertex (i H : ℕ) (b : Fin i → Bool) (j : Fin i) : ℤ :=
  if b j then H else 0

private theorem simplex_base_hull (n R : ℕ) (hR : 0<R) (x : Fin n → ℝ)
    (hx : ∀ j, 0 ≤ x j) (hs : ∑ j, x j ≤ R) :
    x ∈ convexHull ℝ (Set.range fun u j => (xVertex n R u j:ℝ)) := by
  let w (u : Option (Fin n)) : ℝ := u.elim (1-(∑ j, x j)/R) (fun j => x j/R)
  have rp : (0:ℝ)<R := by exact_mod_cast hR
  have hw (u) : 0≤w u := by
    cases u with
    | none => exact sub_nonneg.mpr ((div_le_one rp).mpr hs)
    | some j => exact div_nonneg (hx j) rp.le
  have hsum : ∑ u, w u = 1 := by rw [Fintype.sum_option]; simp [w,sum_div]
  have h := (convex_convexHull ℝ _).sum_mem (fun u _ => hw u) hsum (fun u _ =>
    subset_convexHull ℝ _ (Set.mem_range_self (f := fun u j => (xVertex n R u j:ℝ)) u))
  have he : (∑ u, w u • (fun j => (xVertex n R u j:ℝ))) = x := by
    funext j
    rw [Fintype.sum_option]
    simp [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,xVertex,w,mul_ite,rp.ne']
  rwa [he] at h

private theorem box_base_hull (i H : ℕ) (t : Fin i → ℝ) (ht : ∀ j, t j ∈ Set.Icc 0 (H:ℝ)) :
    t ∈ convexHull ℝ (Set.range fun b j => (tVertex i H b j:ℝ)) := by
  have he : (Set.univ : Set (Fin i)).pi (fun _ => ({0,(H:ℝ)} : Set ℝ)) =
      Set.range fun b j => (tVertex i H b j:ℝ) := by
    ext x; constructor
    · intro h
      refine ⟨fun j => decide (x j ≠ 0),?_⟩
      funext j
      rcases h j (Set.mem_univ _) with hj | hj
      · simp [tVertex,hj]
      · have hx : x j=(H:ℝ) := hj
        by_cases hz : x j=0
        · simp [tVertex,hz]
        · simp [tVertex,hz]; exact hx.symm
    · rintro ⟨b,rfl⟩ j _
      cases h : b j <;> simp [tVertex,h]
  rw [← he]
  exact mem_convexHull_pi (fun j _ => by rw [convexHull_pair,segment_eq_Icc (Nat.cast_nonneg H)]; exact ht j)

def wedgeBase (n i a p U k : ℕ) :=
  wedgeBody n i a p U k ∩ {v | v (.inr none)=0}

/-- The y=0 interface has a finite integral vertex presentation for every
positive scale; it is the product of the horizontal simplex and the fiber box. -/
theorem wedgeBase_integral (n i a p U k : ℕ) (ha : 0<a) (hU : 0<U) (hk : 0<k) :
    IsIntegralPolytope (wedgeBase n i a p U k) := by
  classical
  let R := U*k
  let H := (1+a)*k
  let V (t : Option (Fin n) × (Fin i → Bool)) : WedgeAxis n i → ℤ :=
    Sum.elim (xVertex n R t.1) (fun l => l.elim 0 (tVertex i H t.2))
  let pts := Set.range fun t j => ((V t j:ℤ):ℝ)
  refine ⟨univ.image V,?_⟩
  have he : (fun z : WedgeAxis n i → ℤ => fun j => (z j:ℝ)) '' (↑(univ.image V) : Set _) = pts := by
    simp [pts,Finset.coe_image,← Set.range_comp']
  change wedgeBase n i a p U k = convexHull ℝ ((fun z : WedgeAxis n i → ℤ => fun j => (z j:ℝ)) '' _)
  rw [he]
  have ap : (0:ℝ)<a := by exact_mod_cast ha
  have rp : 0<R := Nat.mul_pos hU hk
  let emb := baseEmbedding n i
  have hi : emb '' ((Set.range fun u j => (xVertex n R u j:ℝ)) ×ˢ
      (Set.range fun b j => (tVertex i H b j:ℝ))) = pts := by
    ext x; constructor
    · rintro ⟨⟨_,_⟩,⟨⟨u,rfl⟩,⟨b,rfl⟩⟩,rfl⟩
      refine ⟨(u,b),?_⟩; funext j; cases j with
      | inl j => rfl
      | inr j => cases j <;> simp [emb,baseEmbedding,V]
    · rintro ⟨⟨u,b⟩,rfl⟩
      refine ⟨(_, _),⟨⟨u,rfl⟩,⟨b,rfl⟩⟩,?_⟩; funext j; cases j with
      | inl j => rfl
      | inr j => cases j <;> simp [emb,baseEmbedding,V]
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨⟨hn,hs,hf⟩,hz⟩ := hx
    change x (.inr none)=0 at hz
    have hs' : ∑ j, x (.inl j) ≤ (R:ℝ) := by
      unfold side at hs
      rw [hz,mul_zero,add_zero] at hs
      apply le_of_mul_le_mul_left _ ap
      simpa [R,Nat.cast_mul,mul_assoc] using hs
    have h₁ := simplex_base_hull n R rp (fun j => x (.inl j)) (fun j => hn _) hs'
    have h₂ := box_base_hull i H (fun j => x (.inr (some j))) (fun j =>
      ⟨hn _,by simpa [fiber,hz,H] using hf j⟩)
    rw [← hi,← LinearMap.image_convexHull,convexHull_prod]
    refine ⟨(_, _),⟨h₁,h₂⟩,?_⟩; funext l; cases l with
    | inl l => rfl
    | inr l => cases l with
      | none => exact hz.symm
      | some l => rfl
  · apply convexHull_min
    · rintro _ ⟨⟨u,b⟩,rfl⟩
      refine ⟨⟨?_,?_,?_⟩,by simp [V]⟩
      · intro l
        cases l with
        | inl j => simp [V,xVertex]; split <;> positivity
        | inr j => cases j with
          | none => simp [V]
          | some j => simp [V,tVertex]; split <;> positivity
      · cases u with
        | none => simp [V,side,xVertex]; positivity
        | some u => simp [V,side,xVertex,R,Nat.cast_mul,mul_assoc]
      · intro j
        simp [V,fiber,tVertex,H]
        split <;> first | rfl | positivity
    · apply (wedgeBody_convex ..).inter
      intro x hx y hy s t _ _ _
      change s*x (.inr none)+t*y (.inr none)=0
      change x (.inr none)=0 at hx
      change y (.inr none)=0 at hy
      rw [hx,hy,mul_zero,mul_zero,add_zero]

/-- Top slice of the wedge, at the common apex height of the horizontal simplex. -/
def wedgeTop (n i a p k : ℕ) : Set (WedgeAxis n i → ℝ) :=
  {v | (∀ j, v (.inl j)=0) ∧ v (.inr none)=(a:ℝ)*k/p ∧
    ∀ j, v (.inr (some j)) ∈ Set.Icc 0 (k:ℝ)}

/-- The entire closed wedge is the hull of its integral base and rational top box. -/
theorem wedgeBody_hull (n i a p U k : ℕ) (ha : 0<a) (hp : 0<p) (hU : 0<U) (hk : 0<k) :
    wedgeBody n i a p U k = convexHull ℝ (wedgeBase n i a p U k ∪ wedgeTop n i a p k) := by
  have ap : (0:ℝ)<a := by exact_mod_cast ha
  have pp : (0:ℝ)<p := by exact_mod_cast hp
  have up : (0:ℝ)<U := by exact_mod_cast hU
  have kp : (0:ℝ)<k := by exact_mod_cast hk
  let R : ℝ := U*k
  let H : ℝ := (1+(a:ℝ))*k
  let A : ℝ := a*(k:ℝ)/p
  have Ap : 0<A := div_pos (mul_pos ap kp) pp
  have Aeq : (p:ℝ)*A=(a:ℝ)*k := by dsimp [A]; field_simp
  have Hp : (k:ℝ)≤H := by dsimp [H]; nlinarith
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨hn,hs,hf⟩ := hx
    let y := x (.inr none)
    let w := y/A
    have wy : w*A=y := div_mul_cancel₀ _ Ap.ne'
    have key : (a:ℝ)*(∑ j, x (.inl j))+(p:ℝ)*U*y ≤ (a:ℝ)*R := by
      simpa only [side,Nat.cast_mul,y,R,mul_assoc] using hs
    have xsnon : 0≤∑ j, x (.inl j) := sum_nonneg (fun _ _ => hn _)
    have yA : y≤A := by
      apply le_of_mul_le_mul_left (a := (p:ℝ)*U) _ (mul_pos pp up)
      have hr : (p:ℝ)*U*A=(a:ℝ)*R := by calc
        _ = U*((p:ℝ)*A) := by ring
        _ = _ := by rw [Aeq]; dsimp [R]; ring
      rw [hr]; linarith [mul_nonneg ap.le xsnon]
    have w0 : 0≤w := div_nonneg (hn _) Ap.le
    have w1 : w≤1 := (div_le_one Ap).mpr yA
    have basebound : ∑ j, x (.inl j) ≤ (1-w)*R := by
      have hy : (p:ℝ)*U*y = (a:ℝ)*w*R := by calc
        _ = w*U*((p:ℝ)*A) := by rw [← wy]; ring
        _ = _ := by rw [Aeq]; dsimp [R]; ring
      rw [hy] at key
      exact le_of_mul_le_mul_left (by nlinarith only [key] : (a:ℝ)*_ ≤ a*((1-w)*R)) ap
    let width := (1-w)*H+w*k
    have widtheq : width = H-(p:ℝ)*y := by
      have : (p:ℝ)*y=w*((a:ℝ)*k) := by rw [← wy,← Aeq]; ring
      dsimp only [width,H]; rw [this]; ring
    have widthpos : 0<width := by
      dsimp [width]
      nlinarith [mul_nonneg (sub_nonneg.mpr w1) (sub_nonneg.mpr Hp)]
    let t (j : Fin i) := x (.inr (some j))/width
    have t0 (j) : 0≤t j := div_nonneg (hn _) widthpos.le
    have t1 (j) : t j≤1 := by
      apply (div_le_one widthpos).mpr
      rw [widtheq]
      have h := hf j
      dsimp only [fiber] at h
      push_cast at h
      dsimp only [H,y]; linarith only [h]
    let B : WedgeAxis n i → ℝ := Sum.elim (fun j => x (.inl j)/(1-w))
      (fun z => z.elim 0 (fun j => t j*H))
    let T : WedgeAxis n i → ℝ := Sum.elim (fun _ => 0) (fun z => z.elim A (fun j => t j*k))
    have bx : B ∈ wedgeBase n i a p U k := by
      refine ⟨⟨?_,?_,?_⟩,rfl⟩
      · intro l; cases l with
        | inl j => exact div_nonneg (hn _) (sub_nonneg.mpr w1)
        | inr z => cases z with
          | none => exact le_rfl
          | some j => exact mul_nonneg (t0 j) (kp.le.trans Hp)
      · have hb : (∑ j, x (.inl j)/(1-w)) ≤ R := by
          rw [← sum_div]
          by_cases h : w=1
          · simp [h,R]; positivity
          · apply (div_le_iff₀ (sub_pos.mpr (lt_of_le_of_ne w1 h))).mpr
            simpa [mul_comm] using basebound
        simpa [side,B,R,Nat.cast_mul,mul_assoc] using mul_le_mul_of_nonneg_left hb ap.le
      · intro j
        simpa [B,fiber,H,Nat.cast_mul] using mul_le_of_le_one_left (kp.le.trans Hp) (t1 j)
    have tx : T ∈ wedgeTop n i a p k :=
      ⟨fun _ => rfl,rfl,fun j => ⟨mul_nonneg (t0 j) kp.le,mul_le_of_le_one_left kp.le (t1 j)⟩⟩
    have hblend : (1-w) • B+w • T=x := by
      funext l; cases l with
      | inl j =>
        change (1-w)*(x (.inl j)/(1-w))+w*0 = _
        by_cases h : w=1
        · have hb := (single_le_sum (f := fun j => x (.inl j)) (fun j _ => hn _) (mem_univ j)).trans basebound
          rw [h] at hb; simp at hb; simp [h,hb.antisymm (hn _)]
        · field_simp; ring
      | inr z => cases z with
        | none => change (1-w)*0+w*A=y; simpa using wy
        | some j =>
          change (1-w)*(t j*H)+w*(t j*k)=_
          calc
            _ = t j*width := by dsimp only [width]; ring
            _ = _ := div_mul_cancel₀ _ widthpos.ne'
    rw [← hblend]
    let Z := wedgeBase n i a p U k ∪ wedgeTop n i a p k
    exact (convex_convexHull ℝ Z) (subset_convexHull ℝ Z (Or.inl bx))
      (subset_convexHull ℝ Z (Or.inr tx)) (sub_nonneg.mpr w1) w0 (by ring)
  · apply convexHull_min _ (wedgeBody_convex ..)
    rintro x (hb|ht)
    · exact hb.1
    obtain ⟨hx,hy,hf⟩ := ht
    refine ⟨?_,?_,?_⟩
    · intro l; cases l with
      | inl j => simp [hx]
      | inr z => cases z with
        | none => rw [hy]; exact Ap.le
        | some j => exact (hf j).1
    · simp [side,hx,hy,Nat.cast_mul,div_eq_mul_inv]
      field_simp; ring_nf; exact le_rfl
    · intro j
      change x (.inr (some j))+(p:ℝ)*x (.inr none) ≤ _
      rw [show x (.inr none)=A from hy,Aeq]
      push_cast; nlinarith only [(hf j).2]

theorem wedgeTop_rational (n i a p k : ℕ) :
    IsRationalPolytope (wedgeTop n i a p k) := by
  let V (b : Fin i → Bool) : WedgeAxis n i → ℚ := Sum.elim (fun _ => 0)
    (fun z => z.elim ((a:ℚ)*k/p) (fun j => (tVertex i k b j:ℚ)))
  let top (t : Fin i → ℝ) : WedgeAxis n i → ℝ :=
    Sum.elim (fun _ => 0) (fun z => z.elim ((a:ℝ)*k/p) t)
  let lin : (Fin i → ℝ) →ₗ[ℝ] (WedgeAxis n i → ℝ) := {
    toFun t := Sum.elim (fun _ => 0) (fun z => z.elim 0 t)
    map_add' x y := by funext l; cases l with
      | inl l => simp
      | inr l => cases l <;> simp
    map_smul' t x := by funext l; cases l with
      | inl l => simp
      | inr l => cases l <;> simp }
  let emb := lin.toAffineMap + AffineMap.const ℝ (Fin i → ℝ) (top 0)
  have hemb (t : Fin i → ℝ) : emb t=top t := by
    change lin t + top 0=top t
    funext l; cases l with
    | inl l => simp [lin,top]
    | inr z => cases z <;> simp [lin,top]
  let X := Set.range fun b j => (tVertex i k b j:ℝ)
  have him : emb '' X = Set.range (fun b => rationalPoint (V b)) := by
    rw [Set.image_congr' (s := X) hemb,← Set.range_comp']
    congr 1; funext b l; cases l with
    | inl l => simp [V,top,rationalPoint]
    | inr z => cases z <;> simp [V,top,rationalPoint]
  have hbox : convexHull ℝ X = {t : Fin i → ℝ | ∀ j, t j ∈ Set.Icc 0 (k:ℝ)} := by
    apply Set.Subset.antisymm
    · apply convexHull_min
      · rintro _ ⟨b,rfl⟩ j
        cases h : b j <;> simp [tVertex,h]
      · intro x hx y hy s t hs ht hst j
        exact convex_Icc (0:ℝ) (k:ℝ) (hx j) (hy j) hs ht hst
    · intro t ht; exact box_base_hull i k t ht
  have eq : wedgeTop n i a p k = convexHull ℝ (Set.range (fun b => rationalPoint (V b))) := by
    rw [← him,← AffineMap.image_convexHull,hbox]
    ext x; constructor
    · rintro ⟨hx,hy,hf⟩
      refine ⟨fun j => x (.inr (some j)),hf,?_⟩
      rw [hemb]; funext l; cases l with
      | inl l => exact (hx l).symm
      | inr z => cases z with
        | none => exact hy.symm
        | some j => rfl
    · rintro ⟨t,ht,rfl⟩
      rw [hemb]
      exact ⟨fun _ => rfl,rfl,ht⟩
  rw [eq]
  exact isRationalPolytope_of_vertex_range V

/-- All positively dilated wedge summands in the prescription are rational
polytopes, with the lattice base proved above. -/
theorem wedgeBody_rational (n i a p U k : ℕ) (ha : 0<a) (hp : 0<p) (hU : 0<U) (hk : 0<k) :
    IsRationalPolytope (wedgeBody n i a p U k) := by
  rw [wedgeBody_hull n i a p U k ha hp hU hk]
  exact (wedgeBase_integral n i a p U k ha hU hk).isRationalPolytope.hull_union
    (wedgeTop_rational n i a p k)

#print axioms wedgeBody_rational

#print axioms wedgeBody_hull
#print axioms wedgeBase_integral

#print axioms wedge_dilated_count
#print axioms wedgeBody_convex
#print axioms wedgeBody_strict_direction
#print axioms wedgeLatticeEquiv
end
end KiwiLean.Wave3_7
