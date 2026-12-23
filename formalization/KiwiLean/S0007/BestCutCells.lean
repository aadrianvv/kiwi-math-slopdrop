import KiwiLean.S0007.ExplicitCutStability

/-! Stability at the actual winning edge, with the two vertex-fiber labels
rather than merely scalar side totals. Every bound uses the same cut. -/
namespace KiwiLean.S0007
noncomputable section
open Finset
variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- The active size outside the two chosen labels. -/
def cellRemainder (a : Q → ℝ) (α β : Q) : ℝ := (∑ i,a i)-a α-a β

/-- Named bounds for the same two opposite clusters of a cut. -/
structure DenseCutPair (q n : ℝ) (a W : Q → ℝ) (M : ℝ) (L : Finset Q) (α β : Q) : Prop where
  left_mem : α∈L
  right_mem : β∈Lᶜ
  distinct : α≠β
  left_side_lower : 333*n/1000≤∑ i∈L,a i
  right_side_lower : 333*n/1000≤∑ i∈Lᶜ,a i
  left_side_upper : (∑ i∈L,a i)≤334*n/1000
  right_side_upper : (∑ i∈Lᶜ,a i)≤334*n/1000
  left_size_lower : 3329*n/10000≤a α
  right_size_lower : 3329*n/10000≤a β
  left_missing : (a α)^2-W α≤90*q^6
  right_missing : (a β)^2-W β≤90*q^6
  remaining_nonneg : 0≤cellRemainder a α β
  remaining_le : cellRemainder a α β≤530*q^2
  remaining_mass : weightMass W-W α-W β≤(cellRemainder a α β)^2
  cross_le : W α*W β/M≤(∑ i,a i)^2/8
  budget_lower : n^2/20≤(∑ i,a i)^2/8

private lemma side_defects {q n a b x A : ℝ} (hn : n=q^4) (hap : 0<a) (hbp : 0<b)
    (ha : a≤334*n/1000) (hb : 333*n/1000≤b) (hgap : b*(a^2-x)≤88*a*q^6)
    (hdom : a*(a-A)≤a^2-x) : a^2-x≤90*q^6 ∧ a-A≤265*q^2 := by
  have hratio : 88*a≤90*b := by linarith only [ha,hb,hbp]
  have cap := mul_le_mul_of_nonneg_right hratio (show 0≤q^6 by positivity)
  have hmult := mul_le_mul_of_nonneg_left hdom hbp.le
  have loss : b*(a-A)≤88*q^6 := by
    apply (mul_le_mul_iff_right₀ hap).mp
    nlinarith only [hmult,hgap]
  constructor
  · apply (mul_le_mul_iff_right₀ hbp).mp
    nlinarith only [hgap,cap]
  · apply (mul_le_mul_iff_right₀ hbp).mp
    have hb' := mul_le_mul_of_nonneg_right hb (show 0≤265*q^2 by positivity)
    rw [hn] at hb'; nlinarith only [loss,hb',show 0≤q^6 by positivity]

/-- The near-saturation and the known total active size already force two
large opposite labels, each missing at most `90*q^6` square mass. -/
theorem dense_cells_of_cut_gap (a W : Q → ℝ) {q n M : ℝ} (L : Finset Q)
    (hq : 10^10≤q) (hn : n=q^4) (ha : ∀ i,0≤a i) (hw : ∀ i,0≤W i)
    (hsq : ∀ i,W i≤(a i)^2) (hM : 0<M) (htot : weightMass W≤M)
    (hs : |(∑ i,a i)-2*n/3|≤13*q^3)
    (hgap : (∑ i,a i)^2/8-massOn W L*massOn W Lᶜ/M≤22*q^6) :
    ∃ α β,DenseCutPair q n a W M L α β := by
  classical
  let A := ∑ i∈L,a i
  let B := ∑ i∈Lᶜ,a i
  let x := ∑ i∈L,W i
  let y := ∑ i∈Lᶜ,W i
  let g := (A+B)^2/8-x*y/M
  have ab : A+B=∑ i,a i := Finset.sum_add_sum_compl L a
  have xy : x+y=weightMass W := Finset.sum_add_sum_compl L W
  have sqmass (S : Finset Q) : (∑ i∈S,W i)≤(∑ i∈S,a i)^2 :=
    (Finset.sum_le_sum fun i _ ↦ hsq i).trans (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ ha i)
  have Ap : 0≤A := sum_nonneg fun i _ ↦ ha i
  have Bp : 0≤B := sum_nonneg fun i _ ↦ ha i
  have xp : 0≤x := sum_nonneg fun i _ ↦ hw i
  have yp : 0≤y := sum_nonneg fun i _ ↦ hw i
  have ine := inverse_cut_budget Ap Bp xp yp (sqmass L) (sqmass Lᶜ) hM (xy.le.trans htot)
  change (A-B)^2≤8*g ∧ B*(A^2-x)≤4*A*g ∧ A*(B^2-y)≤4*B*g at ine
  have gap : g≤22*q^6 := by
    dsimp only [g]; rw [ab]; simpa only [massOn_sum] using hgap
  have qp : 0<q := by linarith only [hq]
  have np : 0<n := by rw [hn]; positivity
  have sep : |A-B|≤14*q^3 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]; nlinarith only [ine.1,gap,show 0≤q^6 by positivity]
  have small : 14*q^3≤n/3000 := by
    have hh := mul_le_mul_of_nonneg_right (show 42000≤q by linarith only [hq]) (show 0≤q^3 by positivity)
    rw [hn];nlinarith only [hh]
  rw [←ab] at hs
  obtain ⟨hl,hu⟩ := abs_le.mp hs
  obtain ⟨zl,zu⟩ := abs_le.mp sep
  have q3p : 0≤q^3 := by positivity
  have al : 333*n/1000≤A := by linarith only [hl,zl,small,q3p]
  have bl : 333*n/1000≤B := by linarith only [hl,zu,small,q3p]
  have au : A≤334*n/1000 := by linarith only [hu,zu,small,q3p,np]
  have bu : B≤334*n/1000 := by linarith only [hu,zl,small,q3p,np]
  have aP : 0<A := by linarith only [al,np]
  have bP : 0<B := by linarith only [bl,np]
  have nonempty (S : Finset Q) (h : 0<∑ i∈S,a i) : S.Nonempty := by
    by_contra! h'; rw [h'] at h; simp at h
  obtain ⟨α,hα,hα₁,hα₂,hα₃⟩ := dominant_cut_cluster a W ha hsq L (nonempty _ aP)
  obtain ⟨β,hβ,hβ₁,hβ₂,hβ₃⟩ := dominant_cut_cluster a W ha hsq Lᶜ (nonempty _ bP)
  have di : α≠β := fun he ↦ (Finset.mem_compl.mp hβ) (he ▸ hα)
  have cA := mul_le_mul_of_nonneg_left gap (show 0≤4*A by positivity)
  have cB := mul_le_mul_of_nonneg_left gap (show 0≤4*B by positivity)
  obtain ⟨ax,remA⟩ := side_defects hn aP bP au bl
    (show B*(A^2-x)≤88*A*q^6 by nlinarith only [ine.2.1,cA]) hα₁
  obtain ⟨byy,remB⟩ := side_defects hn bP aP bu al
    (show A*(B^2-y)≤88*B*q^6 by nlinarith only [ine.2.2,cB]) hβ₁
  have aα : a α≤A := single_le_sum (fun i _ ↦ ha i) hα
  have aβ : a β≤B := single_le_sum (fun i _ ↦ ha i) hβ
  have X : cellRemainder a α β=(A-a α)+(B-a β) := by
    unfold cellRemainder; rw [←ab]; ring
  have small₂ : 265*q^2≤n/10000 := by
    have big : 2650000≤q^2 := by nlinarith only [sq_nonneg (q-1),hq]
    have hh := mul_le_mul_of_nonneg_right big (sq_nonneg q)
    rw [hn];nlinarith only [hh]
  have left_rem : (∑ i∈L.erase α,W i)=x-W α := by
    have z := Finset.add_sum_erase L W hα; change W α+_=x at z; linarith only [z]
  have right_rem : (∑ i∈Lᶜ.erase β,W i)=y-W β := by
    have z := Finset.add_sum_erase Lᶜ W hβ; change W β+_=y at z; linarith only [z]
  rw [left_rem] at hα₃; rw [right_rem] at hβ₃
  change x-W α≤(A-a α)^2 at hα₃
  change y-W β≤(B-a β)^2 at hβ₃
  have crossprod := mul_le_mul (show W α≤x from single_le_sum (fun i _ ↦ hw i) hα)
    (show W β≤y from single_le_sum (fun i _ ↦ hw i) hβ) (hw β) xp
  have cross : x*y/M≤(∑ i,a i)^2/8 := by
    apply (div_le_iff₀ hM).mpr
    have hh := cut_budget_of_clusters a W ha hw hsq htot L
    rw [massOn_sum,massOn_sum] at hh
    calc _ ≤ _ := hh
         _ = _ := by ring
  have budget : n^2/20≤(∑ i,a i)^2/8 := by
    have hsum : (2*n/3 - n/1000)≤A+B := by linarith only [al,bl,np]
    have z := pow_le_pow_left₀ (by linarith only [np] : 0≤2*n/3-n/1000) hsum 2
    rw [←ab]; nlinarith only [z,sq_nonneg n]
  exact ⟨α,β,{
    left_mem := hα
    right_mem := hβ
    distinct := di
    left_side_lower := al
    right_side_lower := bl
    left_side_upper := au
    right_side_upper := bu
    left_size_lower := by linarith only [al,remA,small₂]
    right_size_lower := by linarith only [bl,remB,small₂]
    left_missing := hα₂.trans ax
    right_missing := hβ₂.trans byy
    remaining_nonneg := by rw [X]; exact add_nonneg (sub_nonneg.mpr aα) (sub_nonneg.mpr aβ)
    remaining_le := by rw [X];linarith only [remA,remB]
    remaining_mass := by rw [X,←xy]; nlinarith only [hα₃,hβ₃,mul_nonneg (sub_nonneg.mpr aα) (sub_nonneg.mpr aβ)]
    cross_le := (div_le_div_of_nonneg_right crossprod hM.le).trans cross
    budget_lower := budget }⟩

#print axioms dense_cells_of_cut_gap
end
end KiwiLean.S0007
