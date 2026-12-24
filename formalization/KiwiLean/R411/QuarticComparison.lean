import KiwiLean.R411.ThirdPerturbation

/-! # A four-point stationary comparison for n = 4 -/
noncomputable section
namespace KiwiLean.R411.Third
open Set Alternation
variable {x y c d r τ B : ℝ} {F : ℝ → ℝ}

def quartic (d c t : ℝ) :=
  8*(t-d)^4-8*(t-d)^2+1-c*(32*(t-d)^3-16*(t-d))
def quartic1 (d c t : ℝ) :=
  32*(t-d)^3-16*(t-d)-c*(96*(t-d)^2-16)
def quartic2 (d c t : ℝ) :=
  96*(t-d)^2-16-c*(192*(t-d))

theorem quartic_jets (d c : ℝ) :
    iteratedDeriv 1 (quartic d c) = quartic1 d c ∧
    iteratedDeriv 2 (quartic d c) = quartic2 d c ∧
    iteratedDeriv 3 (quartic d c) = fun t => 192*(t-d)-c*192 := by
  have he : iteratedDeriv 1 (quartic d c) = quartic1 d c := by
    funext t
    rw [iteratedDeriv_one]
    apply HasDerivAt.deriv
    unfold quartic quartic1
    have h := (hasDerivAt_id' t).sub_const d
    convert (((((h.pow 4).const_mul 8).sub ((h.pow 2).const_mul 8)).add_const 1).sub
      ((((h.pow 3).const_mul 32).sub (h.const_mul 16)).const_mul c)) using 1
    norm_num
    ring
  have hf : iteratedDeriv 2 (quartic d c) = quartic2 d c := by
    rw [show (2:ℕ)=1+1 from rfl,iteratedDeriv_succ,he]
    funext t
    apply HasDerivAt.deriv
    unfold quartic1 quartic2
    have h := (hasDerivAt_id' t).sub_const d
    convert ((((h.pow 3).const_mul 32).sub (h.const_mul 16)).sub
      ((((h.pow 2).const_mul 96).sub_const 16).const_mul c)) using 1
    norm_num
    ring
  refine ⟨he,hf,?_⟩
  rw [show (3:ℕ)=2+1 from rfl,iteratedDeriv_succ,hf]
  funext t
  apply HasDerivAt.deriv
  unfold quartic2
  have h := (hasDerivAt_id' t).sub_const d
  convert ((((h.pow 2).const_mul 96).sub_const 16).sub
    ((h.const_mul 192).const_mul c)) using 1
  norm_num
  ring

theorem quartic_samples (hf : JetClass 4 τ (-1) 1 F) (hd : d ∈ Icc (0:ℝ) 0.076)
    (hc : 0.16 ≤ c) (hr : |r| < 4.25*c) :
    Samples (quartic d c - fun t => r*F t) 4 := by
  let u := fun i : ℕ => d + (if i=0 then -0.924 else if i=1 then -0.383 else
    if i=2 then 0.383 else 0.924)
  have he (i : ℕ) (hi : i < 4) : u i ∈ Icc (-1:ℝ) 1 := by
    interval_cases i <;> norm_num [u,mem_Icc] <;> constructor <;> linarith [hd.1,hd.2]
  refine ⟨1,u,he,?_,?_⟩
  · intro i hi
    have hi' : i ≤ 2 := by omega
    interval_cases i <;> norm_num [u]; linarith
  intro i hi
  have hh : |r*F (u i)| < 4.25*c := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hf.2.1 _ (he i hi))).trans_lt hr
  have hp : 4.25*c ≤ (-1:ℝ)^i * quartic d c (u i) := by
    interval_cases i <;> norm_num [u,quartic] <;> linarith
  rw [one_mul,Pi.sub_apply,mul_sub]
  have hw : (-1:ℝ)^i * (r*F (u i)) < 4.25*c := by
    apply lt_of_le_of_lt (le_abs_self _)
    rwa [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  linarith only [hp,hw]

theorem quartic_compare (hl : 0 ≤ τ) (hf : JetClass 4 τ (-1) 1 F)
    (hx : x ∈ Icc (0.6:ℝ) 1) (hz : iteratedDeriv 2 F x = 0)
    (hB : 9 ≤ B) (hC : τ/12 ≤ B) : |iteratedDeriv 1 F x| ≤ B := by
  let y := min x 0.924
  let d := x-y
  let c := y/2-1/(12*y)
  let a := 16*y^3+4/(3*y)
  have hy : 0.6 ≤ y := le_min hx.1 (by norm_num)
  have hy' : y ≤ 0.924 := min_le_right _ _
  have hp : 0 < y := by linarith
  have hd : d ∈ Icc (0:ℝ) 0.076 :=
    ⟨sub_nonneg.mpr (min_le_left _ _),sub_le_iff_le_add'.mpr
      (by unfold y; rw [min_add]; exact le_min (by linarith) (by linarith [hx.2]))⟩
  have hc : 0.16 ≤ c := by unfold c; field_simp; nlinarith
  have ha : a ≤ 4.25*c*9 := by
    unfold a c
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ y^2-0.6^2 by nlinarith)
      (show 0 ≤ 0.924^2-y^2 by nlinarith)]
  have ha' : a ≤ 16 := by
    unfold a
    refine le_trans (b := 16*(0.924:ℝ)^3+4/(3*0.6)) ?_ (by norm_num)
    gcongr
  by_contra! h
  have hpos : 0 < |iteratedDeriv 1 F x| := by linarith
  let r := -a/iteratedDeriv 1 F x
  have hr : |r| = a/|iteratedDeriv 1 F x| := by
    unfold r
    rw [abs_div,abs_neg,abs_of_pos (by unfold a; positivity)]
  have hr' : |r| < 4.25*c := by
    rw [hr,div_lt_iff₀ hpos]
    exact ha.trans_lt (mul_lt_mul_of_pos_left (hB.trans_lt h) (by linarith))
  have hr'' : |r| * τ ≤ 192 := by
    rw [hr,div_mul_eq_mul_div,div_le_iff₀ hpos]
    linarith only [h,hC,mul_le_mul_of_nonneg_right ha' hl]
  let g := quartic d c - fun t => r*F t
  have hq : ContDiff ℝ (3:ℕ) (quartic d c) := by unfold quartic; fun_prop
  have hf' : ContDiff ℝ (3:ℕ) (fun t => r*F t) := contDiff_const.mul hf.1
  have hg (k : ℕ) (hk : k ≤ 3) (t : ℝ) : iteratedDeriv k g t =
      iteratedDeriv k (quartic d c) t - r*iteratedDeriv k F t := by
    unfold g
    rw [iteratedDeriv_sub (hq.of_le (by exact_mod_cast hk)).contDiffAt
      (hf'.of_le (by exact_mod_cast hk)).contDiffAt,iteratedDeriv_const_mul_field]
  obtain ⟨h1,h2,h3⟩ := quartic_jets d c
  apply excludes_double (k := 1) (quartic_samples hf hd hc hr') (hq.sub hf') (by decide)
    _ ⟨by linarith [hx.1],hx.2⟩
  · change iteratedDeriv 1 g x = 0
    rw [hg 1 (by decide),h1,show r*iteratedDeriv 1 F x = -a from
      div_mul_cancel₀ _ (abs_pos.mp hpos)]
    unfold quartic1 d c a
    field_simp
    ring
  · change iteratedDeriv 2 g x = 0
    rw [hg 2 (by decide),h2,hz,mul_zero,sub_zero]
    unfold quartic2 d c
    field_simp
    ring
  intro u hu v hv huv
  change iteratedDeriv 3 g u ≤ iteratedDeriv 3 g v
  rw [hg 3 le_rfl,hg 3 le_rfl,h3]
  have hh : |iteratedDeriv 3 F v-iteratedDeriv 3 F u| ≤ τ*|v-u| := hf.2.2 _ hv _ hu
  rw [abs_of_nonneg (sub_nonneg.mpr huv)] at hh
  have hi := le_abs_self (r*(iteratedDeriv 3 F v-iteratedDeriv 3 F u))
  rw [abs_mul] at hi
  linarith only [hi,mul_le_mul_of_nonneg_left hh (abs_nonneg r),
    mul_le_mul_of_nonneg_right hr'' (sub_nonneg.mpr huv)]

#print axioms quartic_compare
end KiwiLean.R411.Third
