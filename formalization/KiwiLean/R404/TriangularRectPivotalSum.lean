import KiwiLean.R404.TriangularRectRusso
import KiwiLean.R404.TriangularRectPivotalUpper
import KiwiLean.R404.DyadicPivotalCount

/-! # Summing the rectangular pivot costs

Sort the two coordinate-wise distances to the boundary. Their
weighted product is bounded by the sum of the two separable
terms. Each one-dimensional depth layer has at most two sites,
so the resulting exponent is (1-15/16)+(1-5/16)=3/4, also at corners.
-/

namespace KiwiLean.R404.Triangular.RectPivotal

open Set Real MeasureTheory
open KiwiLean.R404
open scoped ENNReal Classical BigOperators
noncomputable section

def lineDepth (n : ℕ) (u : ℤ) : ℝ := 1+((min u.toNat (((n:ℤ)-u).toNat) : ℕ) : ℝ)

theorem lineDepth_count (n : ℕ) {L : ℝ} (hL : 1≤L) :
    (((Finset.Icc (0:ℤ) (n:ℤ)).filter fun u => lineDepth n u<L).card:ℝ) ≤ 4*L := by
  let c : ℕ := ⌊L⌋₊
  let U := (Finset.Icc (0:ℤ) (n:ℤ)).filter fun u => lineDepth n u<L
  let V := Finset.Icc (0:ℤ) (c:ℤ)
  let W := Finset.Icc ((n:ℤ)-c) (n:ℤ)
  have sub : U⊆V∪W := by
    intro u hu
    obtain ⟨int,ht⟩ := Finset.mem_filter.mp hu
    obtain ⟨a,b⟩ := Finset.mem_Icc.mp int
    have low : min u.toNat (((n:ℤ)-u).toNat)≤c := by
      apply (Nat.le_floor_iff (by linarith only [hL])).mpr
      unfold lineDepth at ht
      linarith only [ht]
    rcases min_le_iff.mp low with le|le
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_Icc.mpr ⟨a,by omega⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_Icc.mpr ⟨by omega,b⟩))
  have C := (Finset.card_le_card sub).trans (Finset.card_union_le V W)
  have vcard : V.card=c+1 := by dsimp [V];rw [Int.card_Icc];omega
  have wcard : W.card=c+1 := by dsimp [W];rw [Int.card_Icc];omega
  rw [vcard,wcard] at C
  have H : (U.card:ℝ) ≤ (c:ℝ)+1+((c:ℝ)+1) := by exact_mod_cast C
  have lc : (c:ℝ)≤L := Nat.floor_le (by linarith only [hL])
  linarith only [H,lc,hL]

theorem lineDepth_sum (n : ℕ) {a : ℝ} (ha : 0≤a) (a1 : a<1) :
    (∑ u∈Finset.Icc (0:ℤ) (n:ℤ), (lineDepth n u)^(-a))≤
      4*dyadicCountConstant a 1*((n:ℝ)+1)^(1-a) := by
  have bound (u : ℤ) (hu : u∈Finset.Icc (0:ℤ) (n:ℤ)) : 1≤lineDepth n u ∧ lineDepth n u≤(n:ℝ)+1 := by
    unfold lineDepth
    obtain ⟨a,b⟩ := Finset.mem_Icc.mp hu
    have le : min u.toNat (((n:ℤ)-u).toNat)≤n := (min_le_left _ _).trans (by omega)
    have h : ((min u.toNat (((n:ℤ)-u).toNat):ℕ):ℝ) ≤ n := by exact_mod_cast le
    constructor
    · exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    · linarith only [h]
  exact dyadic_weight_sum _ _ ha a1 (by norm_num) (le_add_of_nonneg_left (Nat.cast_nonneg n)) bound
    (fun L h₁ _h₂ => by simpa only [Real.rpow_one] using lineDepth_count n h₁)

def rectRussoConstant (K : ℝ) : ℝ :=
  rectPivotalLocalConstant K*(2*(4*dyadicCountConstant (15/16) 1)*(4*dyadicCountConstant (5/16) 1))

theorem rectRussoConstant_pos {K : ℝ} (hk : 0<K) : 0<rectRussoConstant K := by
  have a := dyadicCountConstant_pos (a:=15/16) (b:=1) (by norm_num)
  have b := dyadicCountConstant_pos (a:=5/16) (b:=1) (by norm_num)
  unfold rectRussoConstant rectPivotalLocalConstant
  positivity

theorem rectMajorant_sum (w h : ℕ) (K : ℝ) :
    let : Fintype (axisRectangle 0 0 w h) := (axisRectangle_finite 0 0 w h).fintype
    (∑ i : axisRectangle 0 0 w h, rectMajorant w h K i.val) ≤
      rectRussoConstant K * (((max w h:ℕ):ℝ) + 1)^(3/4:ℝ) := by
  let : Fintype (axisRectangle 0 0 w h) := (axisRectangle_finite 0 0 w h).fintype
  let X : Finset ℤ := Finset.Icc 0 (w:ℤ)
  let Y : Finset ℤ := Finset.Icc 0 (h:ℤ)
  let B : Finset Site := X ×ˢ Y
  let C := rectPivotalLocalConstant K
  let L : ℝ := ((max w h:ℕ):ℝ)+1
  let a := fun u : ℤ => (lineDepth w u)^(-(15/16:ℝ))
  let b := fun u : ℤ => (lineDepth w u)^(-(5/16:ℝ))
  let c := fun v : ℤ => (lineDepth h v)^(-(15/16:ℝ))
  let d := fun v : ℤ => (lineDepth h v)^(-(5/16:ℝ))
  have C0 : 0≤C := by unfold C rectPivotalLocalConstant;positivity
  have H_B (x : Site) : x∈B ↔ x∈axisRectangle 0 0 w h := by
    simp only [B,X,Y,Finset.mem_product,Finset.mem_Icc,axisRectangle,Set.mem_prod,Set.mem_Icc,zero_add]
  have lo (n : ℕ) (u : ℤ) : 0≤lineDepth n u := by unfold lineDepth;positivity
  have aa (u : ℤ) : 0≤a u := Real.rpow_nonneg (lo _ _) _
  have bb (u : ℤ) : 0≤b u := Real.rpow_nonneg (lo _ _) _
  have cc (v : ℤ) : 0≤c v := Real.rpow_nonneg (lo _ _) _
  have dd (v : ℤ) : 0≤d v := Real.rpow_nonneg (lo _ _) _
  have pt (x : Site) (_hx : x∈B) :
      rectMajorant w h K x≤C*(a x.1*d x.2+b x.1*c x.2) := by
    unfold rectMajorant
    by_cases small : horizontalDepth w x≤verticalDepth h x
    · rw [nearestDepth,fartherDepth,min_eq_left small,max_eq_right small]
      apply le_trans (b := C*(a x.1*d x.2))
      ·
        simp only [C,a,d,lineDepth,horizontalDepth,verticalDepth,leftDepth,rightDepth,bottomDepth,
          topDepth,mul_assoc,le_refl]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg (bb _) (cc _))) C0)
    · have hsmall := le_of_not_ge small
      rw [nearestDepth,fartherDepth,min_eq_right hsmall,max_eq_left hsmall]
      apply le_trans (b := C*(b x.1*c x.2))
      ·
        rw [mul_comm (b x.1) (c x.2)]
        simp only [C,b,c,lineDepth,horizontalDepth,verticalDepth,leftDepth,rightDepth,bottomDepth,
          topDepth,mul_assoc,le_refl]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_nonneg (aa _) (dd _))) C0)
  change (∑ i : axisRectangle 0 0 w h, rectMajorant w h K i.val)≤
    rectRussoConstant K*L^(3/4:ℝ)
  rw [← Finset.sum_subtype B H_B (rectMajorant w h K)]
  have bound (n : ℕ) (le : n≤max w h) {e : ℝ} (e0 : 0≤e) (e1 : e<1) :
      (∑ u∈Finset.Icc (0:ℤ) (n:ℤ), (lineDepth n u)^(-e))≤4*dyadicCountConstant e 1*L^(1-e) := by
    have norm : (n:ℝ)+1≤L := by unfold L;exact_mod_cast (show n+1≤max w h+1 by omega)
    exact (lineDepth_sum n e0 e1).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) norm (sub_nonneg.mpr e1.le))
      (mul_nonneg (by norm_num) (dyadicCountConstant_pos e1).le))
  have Ax : (∑ u∈X,a u)≤4*dyadicCountConstant (15/16) 1*L^(1/16:ℝ) := by
    convert bound w (le_max_left w h) (e:=15/16) (by norm_num) (by norm_num) using 1; norm_num
  have Bx : (∑ u∈X,b u)≤4*dyadicCountConstant (5/16) 1*L^(11/16:ℝ) := by
    convert bound w (le_max_left w h) (e:=5/16) (by norm_num) (by norm_num) using 1; norm_num
  have Cy : (∑ v∈Y,c v)≤4*dyadicCountConstant (15/16) 1*L^(1/16:ℝ) := by
    convert bound h (le_max_right w h) (e:=15/16) (by norm_num) (by norm_num) using 1; norm_num
  have Dy : (∑ v∈Y,d v)≤4*dyadicCountConstant (5/16) 1*L^(11/16:ℝ) := by
    convert bound h (le_max_right w h) (e:=5/16) (by norm_num) (by norm_num) using 1; norm_num
  have L0 : 0<L := by unfold L;positivity
  have P₁ := mul_le_mul Ax Dy (Finset.sum_nonneg fun _ _ => dd _) (by
    have hg := dyadicCountConstant_pos (a:=15/16) (b:=1) (by norm_num)
    positivity)
  have P₂ := mul_le_mul Bx Cy (Finset.sum_nonneg fun _ _ => cc _) (by
    have hg := dyadicCountConstant_pos (a:=5/16) (b:=1) (by norm_num)
    positivity)
  have eq : L^(1/16:ℝ)*L^(11/16:ℝ)=L^(3/4:ℝ) := by rw [← Real.rpow_add L0];congr 1;norm_num
  calc
    _ ≤ ∑ z∈B, C*(a z.1*d z.2+b z.1*c z.2) := Finset.sum_le_sum pt
    _ = C*((∑ u∈X,a u)*(∑ v∈Y,d v)+(∑ u∈X,b u)*(∑ v∈Y,c v)) := by
      rw [← Finset.mul_sum]
      congr 1
      unfold B
      simp only [Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_product_right' X Y (fun u v => a u*d v),
        Finset.sum_product_right' X Y (fun u v => b u*c v)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add P₁ P₂) C0
    _ = C*(2*(4*dyadicCountConstant (15/16) 1)*(4*dyadicCountConstant (5/16) 1))*(L^(1/16:ℝ)*L^(11/16:ℝ)) := by ring
    _ = _ := by rw [eq];rfl

theorem RectArmPower.pivotal_sum {p : Set.Icc (0:ℝ) 1} {w h : ℕ} {K : ℝ}
    (H : RectArmPower p (max w h) K) (hw : 0<w) (hh : 0<h)
    (aspectW : w≤803*h) (aspectH : h≤803*w) :
    let : Fintype (axisRectangle 0 0 w h) := (axisRectangle_finite 0 0 w h).fintype
    (∑ i : axisRectangle 0 0 w h, rectPivotalProbability p w h i.val) ≤
      rectRussoConstant K * (((max w h:ℕ):ℝ) + 1)^(3/4:ℝ) := by
  let : Fintype (axisRectangle 0 0 w h) := (axisRectangle_finite 0 0 w h).fintype
  exact (Finset.sum_le_sum (fun i _ =>
    H.pivotal_pointwise hw hh aspectW aspectH i.property)).trans (rectMajorant_sum w h K)

theorem rect_crossing_probability_difference {w h : ℕ} (hw : 0<w) (hh : 0<h)
    (aspectW : w≤803*h) (aspectH : h≤803*w) (u v : Set.Icc (0:ℝ) 1) {K : ℝ}
    (hyp : ∀ p : Set.Icc (0:ℝ) 1,
      (p:ℝ)∈Ioo (min (u:ℝ) (v:ℝ)) (max (u:ℝ) (v:ℝ)) → RectArmPower p (max w h) K) :
    |(siteLaw v).real (horizontalRect 0 0 w h) - (siteLaw u).real (horizontalRect 0 0 w h)| ≤
      |(v:ℝ)-(u:ℝ)| *rectRussoConstant K*(((max w h:ℕ):ℝ)+1)^(3/4:ℝ) := by
  have proofFor (a b : Set.Icc (0:ℝ) 1) (lt : (a:ℝ)<(b:ℝ))
      (H : ∀ p : Set.Icc (0:ℝ) 1, (p:ℝ)∈Ioo (a:ℝ) (b:ℝ) → RectArmPower p (max w h) K) :
      |(siteLaw b).real (horizontalRect 0 0 w h)-(siteLaw a).real (horizontalRect 0 0 w h)|≤
        |(b:ℝ)-(a:ℝ)| *rectRussoConstant K*(((max w h:ℕ):ℝ)+1)^(3/4:ℝ) := by
    let : Fintype (axisRectangle 0 0 w h) := (axisRectangle_finite 0 0 w h).fintype
    obtain ⟨p,hp,e⟩ := rectRusso_ordered w h a b lt
    have S := (H p hp).pivotal_sum hw hh aspectW aspectH
    have nonneg : 0≤∑ i : axisRectangle 0 0 w h, rectPivotalProbability p w h i.val :=
      Finset.sum_nonneg (fun _ _ => measureReal_nonneg)
    rw [e,abs_of_nonneg (mul_nonneg (sub_nonneg.mpr lt.le) nonneg),abs_of_nonneg (sub_nonneg.mpr lt.le),
      mul_assoc]
    exact mul_le_mul_of_nonneg_left S (sub_nonneg.mpr lt.le)
  rcases lt_trichotomy (u:ℝ) (v:ℝ) with hr|hr|hr
  · exact proofFor u v hr (by simpa only [min_eq_left hr.le,max_eq_right hr.le] using hyp)
  · have eq : u=v := Subtype.ext hr
    simp [eq]
  · rw [abs_sub_comm ((siteLaw v).real (horizontalRect 0 0 w h)), abs_sub_comm (v:ℝ)]
    exact proofFor v u hr (by simpa only [min_eq_right hr.le,max_eq_left hr.le] using hyp)

#print axioms rectMajorant_sum
#print axioms RectArmPower.pivotal_sum
#print axioms rect_crossing_probability_difference

end
end KiwiLean.R404.Triangular.RectPivotal

