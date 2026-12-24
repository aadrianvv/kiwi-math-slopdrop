import KiwiLean.R007.SignWitness

/-! # Exact-size anti-concentration of a single signed step

A narrow interval of contrasts gives many disjoint copies at a common
slightly larger area by increasing the two counts in different splits.
Small sides can be enlarged by one and marked at the new last index.
-/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch
open Finset Filter Real SideCLT
open scoped Classical

theorem spread_count {n L J : ℕ} {C : ℝ} (hc : 0 < C) (h : PriceAt n C)
    (hl : (L:ℝ) ≤ 2*temperature n) (P : atArea n → Prop)
    (f : {u : atArea n // P u} × Fin J → atArea (n+L)) (hf : Function.Injective f) :
    (J:ℝ) * (∑ u, yes (P u)) ≤ C * exp 2 * partCount n := by
  have hc' := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_subtype,mul_comm] at hc'
  have he : (∑ u, yes (P u)) = (univ.filter P).card := by simp [yes]
  rw [he]
  refine le_trans (b := (Fintype.card (atArea (n+L)):ℝ)) (by exact_mod_cast hc') ?_
  rw [area_count_eq,mul_right_comm]
  apply (h (n+L)).trans
  apply mul_le_mul_of_nonneg_left _ (mul_pos hc (partCount_pos n)).le
  apply exp_le_exp.mpr
  rw [div_le_iff₀ (temperature_pos n),Nat.cast_add,add_comm,add_sub_cancel_right]
  exact hl

private def spread (i s t : ℕ) (u : DurfeeCode) : DurfeeCode :=
  if hi : i < u.d then
    ⟨u.d,inc ⟨i,hi⟩ s u.counts.1,inc ⟨i,hi⟩ t u.counts.2⟩
  else u

private def undoSpread (i s t : ℕ) (u : DurfeeCode) : DurfeeCode :=
  if hi : i < u.d then
    ⟨u.d,dec ⟨i,hi⟩ s u.counts.1,dec ⟨i,hi⟩ t u.counts.2⟩
  else u

def contrastAt (i : ℕ) (u : DurfeeCode) : ℤ := (countX i (flip u):ℤ)-countX i u

private theorem spread_facts {u : DurfeeCode} {i : ℕ} (hi : i < u.d) (s t : ℕ) :
    (spread i s t u).area = u.area + (i+1)*(s+t) ∧
    contrastAt i (spread i s t u) = contrastAt i u + t - s ∧
    undoSpread i s t (spread i s t u) = u := by
  simp only [spread,dite_eq_left hi]
  refine ⟨?_,?_,?_⟩
  · simp only [DurfeeCode.area,sizeOfArrays,arrayMass,weighted_inc]
    ring
  · simp [contrastAt,countX,flip,hi,inc]
    ring
  · simp [undoSpread,hi,dec_inc]

def smallStep {n : ℕ} (J : ℕ) (i : Fin n.sqrt) (u : atArea n) :=
  i.val < u.val.d ∧ (J:ℝ)*|(weightedStep u i:ℝ)| < temperature n

theorem small_step_count {C : ℝ} (hc : 0 < C) {n J : ℕ} (h : PriceAt n C)
    (hj : 0 < J) (i : Fin n.sqrt) (hi : (J:ℝ)*(i.val+1) ≤ temperature n) :
    (J:ℝ) * (∑ u, yes (smallStep J i u)) ≤ C * exp 2 * partCount n := by
  let A := {u : atArea n // smallStep J i u}
  let x := temperature n / ((J:ℝ)*(i.val+1))
  let t := ⌈x⌉₊
  let R := J*t
  have hx : 0 < (J:ℝ)*(i.val+1) := by positivity
  have ht (u : A) : |contrastAt i.val u.val.val| < (t:ℤ) := by
    have hu := u.property.2
    change (J:ℝ)*|((((i.val:ℤ)+1)*contrastAt i.val u.val.val:ℤ):ℝ)| < _ at hu
    push_cast at hu
    rw [abs_mul,abs_of_pos (by positivity : 0 < (i.val:ℝ)+1),← mul_assoc,mul_comm] at hu
    have h' := (lt_div_iff₀ hx).mpr hu |>.trans_le (Nat.le_ceil x)
    exact_mod_cast h'
  have hl : (((i.val+1)*R:ℕ):ℝ) ≤ 2*temperature n := by
    have ht' := Nat.ceil_lt_add_one (le_of_lt (by unfold x; have := temperature_pos n; positivity : 0 < x))
    have he := mul_le_mul_of_nonneg_right ht'.le hx.le
    rw [add_mul,one_mul,show x * ((J:ℝ)*(i.val+1)) = temperature n from div_mul_cancel₀ _ hx.ne'] at he
    unfold R t
    push_cast
    nlinarith only [he,hi]
  let f : A × Fin J → atArea (n+(i.val+1)*R) := fun z =>
    ⟨spread i.val (R-z.2.val*t) (z.2.val*t) z.1.val.val,by
      have hz := Nat.mul_le_mul_right t z.2.isLt.le
      change (spread i.val (R-z.2.val*t) (z.2.val*t) z.1.val.val).area = _
      rw [show (spread _ _ _ _).area = _ from (spread_facts z.1.property.1 _ _).1,
        Nat.sub_add_cancel hz,show z.1.val.val.area = n from z.1.val.property]⟩
  apply spread_count hc h hl (smallStep J i) f
  rintro ⟨u,b⟩ ⟨v,c⟩ he
  have h' := congrArg (fun z : atArea (n+(i.val+1)*R) => contrastAt i.val z.val) he
  dsimp only [f] at h'
  rw [(spread_facts u.property.1 _ _).2.1,(spread_facts v.property.1 _ _).2.1,
    Nat.cast_sub (Nat.mul_le_mul_right t b.isLt.le),
    Nat.cast_sub (Nat.mul_le_mul_right t c.isLt.le)] at h'
  have hbc : b = c := by
    have h₁ := abs_lt.mp (ht u)
    have h₂ := abs_lt.mp (ht v)
    rcases lt_trichotomy b.val c.val with hlt|heq|hlt
    · have hlt' := Nat.mul_le_mul_right t hlt
      rw [Nat.succ_mul] at hlt'
      omega
    · exact Fin.ext heq
    · have hlt' := Nat.mul_le_mul_right t hlt
      rw [Nat.succ_mul] at hlt'
      omega
  subst c
  have hh := congrArg (fun z : atArea (n+(i.val+1)*R) =>
    undoSpread i.val (R-b.val*t) (b.val*t) z.val) he
  dsimp only [f] at hh
  rw [(spread_facts u.property.1 _ _).2.2,(spread_facts v.property.1 _ _).2.2] at hh
  exact Prod.ext (Subtype.ext (Subtype.ext hh)) rfl

private def enlarge (L t : ℕ) (u : DurfeeCode) : DurfeeCode :=
  ⟨u.d+1,inc 0 (L-(2*u.d+1+(u.d+1)*t)) (Fin.lastCases 0 u.counts.1),Fin.lastCases t u.counts.2⟩

private theorem enlarge_area {L t : ℕ} (u : DurfeeCode) (h : 2*u.d+1+(u.d+1)*t ≤ L) :
    (enlarge L t u).area = u.area + L := by
  have he {d : ℕ} (x : Fin d → ℕ) (t : ℕ) :
      arrayMass (d:=d+1) (Fin.lastCases t x) = arrayMass x + (d+1)*t := by
    simp [arrayMass,Fin.sum_univ_castSucc]
  simp only [enlarge,DurfeeCode.area,sizeOfArrays]
  have hw := weighted_inc (0 : Fin (u.d+1)) (L-(2*u.d+1+(u.d+1)*t))
    (Fin.lastCases 0 u.counts.1) (fun j => j.val+1)
  change arrayMass _ = arrayMass (d:=u.d+1) (Fin.lastCases 0 u.counts.1) + _ at hw
  rw [hw,he,he,Fin.val_zero,zero_add,one_mul,mul_zero]
  rw [show (u.d+1)^2 = u.d^2 + 2*u.d + 1 by ring]
  omega

private theorem enlarge_inj {L t s : ℕ} {u v : DurfeeCode} (h : enlarge L t u = enlarge L s v) :
    u = v ∧ t = s := by
  rcases u with ⟨d,x,y⟩
  rcases v with ⟨e,a,b⟩
  have he : d+1 = e+1 := congrArg DurfeeCode.d h
  obtain rfl : d = e := by omega
  have h' := (Prod.mk.inj (eq_of_heq (DurfeeCode.mk.inj h).2))
  have hs : t = s := by simpa [enlarge] using congrFun h'.2 (Fin.last d)
  subst s
  have hy : y = b := by
    funext i
    simpa [enlarge] using congrFun h'.2 i.castSucc
  have hx : x = a := by
    have H := congrArg (dec (0:Fin (d+1)) (L-(2*d+1+(d+1)*t))) h'.1
    dsimp only [enlarge] at H
    rw [dec_inc,dec_inc] at H
    funext i
    simpa using congrFun H i.castSucc
  simp [hy,hx]

theorem short_side_count {C : ℝ} (hc : 0 < C) {n J k : ℕ} (h : PriceAt n C)
    (hk : ((2*k+1+(k+1)*J:ℕ):ℝ) ≤ 2*temperature n) :
    (J:ℝ) * (∑ u : atArea n, yes (u.val.d < k)) ≤ C * exp 2 * partCount n := by
  let L := 2*k+1+(k+1)*J
  let A := {u : atArea n // u.val.d < k}
  let f : A × Fin J → atArea (n+L) := fun z => ⟨enlarge L z.2.val z.1.val.val,by
    change (enlarge _ _ _).area = n + L
    rw [enlarge_area,show z.1.val.val.area = n from z.1.val.property]
    exact Nat.add_le_add (by have := z.1.property; omega)
      (Nat.mul_le_mul (Nat.succ_le_succ z.1.property.le) z.2.isLt.le)⟩
  apply spread_count hc h hk _ f
  intro u v huv
  have he := enlarge_inj (congrArg Subtype.val huv)
  exact Prod.ext (Subtype.ext (Subtype.ext he.1)) (Fin.ext he.2)

#print axioms small_step_count
#print axioms short_side_count
end KiwiLean.R007.Switch
