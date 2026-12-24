import KiwiLean.R404.TriangularRectPivotalGeometry
import KiwiLean.R404.TriangularPivotalUpperBasics

/-! # Pointwise rectangular Russo bound from only the 15/16 arms

A missing short test is replaced by the universal event. When
there is room, the actual four-arm box and the three-arm annulus
read disjoint sets of bits. This treats edges, corners, and
bounded ratios of the two depths without separate probabilistic
assumptions. -/

namespace KiwiLean.R404.Triangular.RectPivotal

open Set Real MeasureTheory
open KiwiLean.R404.Triangular.Pivotal
open scoped ENNReal Classical
noncomputable section

structure RectArmPower (p : Set.Icc (0:ℝ) 1) (L : ℕ) (K : ℝ) : Prop where
  constant : 1≤K
  four : ∀ (x : Site) (t : ℕ), 1≤t → t≤L →
    (siteLaw p).real {ω | FourBox ω x t}≤K*(t:ℝ)^(-(5/4:ℝ))
  three : ∀ (x : Site) (s t : ℕ), 2≤s → s≤t → t≤L →
    (siteLaw p).real {ω | ThreeAnnulus ω x s t}≤K*((s:ℝ)/(t:ℝ))^(5/16:ℝ)
  threeFlip : ∀ (x : Site) (s t : ℕ), 2≤s → s≤t → t≤L →
    (siteLaw p).real {ω | ThreeAnnulus (R398.flipColors ω) x s t}≤K*((s:ℝ)/(t:ℝ))^(5/16:ℝ)

def rectPivotalLocalConstant (K : ℝ) : ℝ :=
  K^2*(8:ℝ)^(5/4:ℝ)*(32768:ℝ)^(5/16:ℝ)

theorem RectArmPower.fartherThree_bound {p : Set.Icc (0:ℝ) 1} {L w h s t : ℕ} {K : ℝ}
    (H : RectArmPower p L K) (x : Site) (hs : 2≤s) (hst : s≤t) (ht : t≤L) :
    (siteLaw p).real {ω | fartherThree w h x s t ω}≤K*((s:ℝ)/(t:ℝ))^(5/16:ℝ) := by
  by_cases near : horizontalDepth w x≤verticalDepth h x
  · simpa only [fartherThree,ite_eq_left near] using H.three x s t hs hst ht
  · simpa only [fartherThree,ite_eq_right near] using H.threeFlip x s t hs hst ht

def rectMajorant (w h : ℕ) (K : ℝ) (x : Site) : ℝ :=
  rectPivotalLocalConstant K*(1+(nearestDepth w h x:ℝ))^(-(15/16:ℝ)) *
    (1+(fartherDepth w h x:ℝ))^(-(5/16:ℝ))

/-- A local witness for the pointwise upper bound. Its restricted support
allows the same estimate in conjunction with distant pivotal tests. -/
theorem RectArmPower.local_pivotal_bound {p : Set.Icc (0:ℝ) 1} {w h : ℕ} {K : ℝ}
    (H : RectArmPower p (max w h) K) (hw : 0<w) (hh : 0<h)
    (aspectW : w≤803*h) (aspectH : h≤803*w) {x : Site} (hx : x∈axisRectangle 0 0 w h) :
    ∃ G : Set Config, {ω | pivotalRect w h x ω} ⊆ G ∧
      ReadsSites (boxAround x ((max w h + 1)/4)) G ∧ (siteLaw p).real G ≤ rectMajorant w h K x := by
  let A := nearestDepth w h x+1
  let B := fartherDepth w h x+1
  let k := A/4
  let s := max 2 A
  let t := B/8192
  let E : Set Config := if 4≤A then {ω | FourBox ω x k} else univ
  let F : Set Config := if s≤t then {ω | fartherThree w h x s t ω} else univ
  have K0 : 0≤K := zero_le_one.trans H.constant
  have A1 : 1≤A := by dsimp [A];omega
  have B1 : 1≤B := by dsimp [B];omega
  have Ap : 0<(A:ℝ) := by exact_mod_cast A1
  have Bp : 0<(B:ℝ) := by exact_mod_cast B1
  have s2 : 2≤s := le_max_left _ _
  have sU : s≤2*A := by dsimp [s];omega
  have sep : k<s := by dsimp [k,s];omega
  have bd := fartherDepth_le hx
  have AB : A≤B := by unfold A B nearestDepth fartherDepth;omega
  have kL : k≤max w h := by dsimp [k];omega
  have tL : t≤max w h := by dsimp [t];omega
  have htW : 2*t<w := by dsimp [t,B];omega
  have htH : 2*t<h := by dsimp [t,B];omega
  have hkNear (large : 4≤A) : k<nearestDepth w h x := by dsimp [k,A] at *;omega
  have htFar (large : s≤t) : t<fartherDepth w h x := by dsimp [t,B] at *;omega
  have Eread : ReadsSites (boxAround x k) E := by
    by_cases large : 4≤A
    · simpa only [E,ite_eq_left large] using reads_fourBox x k
    · simp [ReadsSites,E,large]
  have Fread : ReadsSites (boxAround x t∩(boxAround x (s-1))ᶜ) F := by
    by_cases large : s≤t
    · simpa only [F,ite_eq_left large] using reads_fartherThree w h x s t
    · simp [ReadsSites,F,large]
  have off : Disjoint (boxAround x k) (boxAround x t∩(boxAround x (s-1))ᶜ) :=
    Set.disjoint_left.mpr fun _ l r => r.2
      (show latticeDist x _≤s-1 from (show latticeDist x _≤k from l).trans (by omega))
  have sub : {ω | pivotalRect w h x ω}⊆E∩F := by
    intro ω piv
    constructor
    · by_cases large : 4≤A
      · rw [show E={ω | FourBox ω x k} by simp only [E,ite_eq_left large]]
        exact pivotal_four_near hw hh piv (by dsimp [k];omega) (hkNear large)
      · simp [E,large]
    · by_cases large : s≤t
      · rw [show F={ω | fartherThree w h x s t ω} by simp only [F,ite_eq_left large]]
        exact pivotal_three_far hw hh piv s2 large (htFar large) htW htH
      · simp [F,large]
  refine ⟨E ∩ F, sub, ?_, ?_⟩
  · intro ω ν he
    exact and_congr (Eread ω ν (fun z hz => he z ((show latticeDist x z ≤ k from hz).trans (by
      dsimp [k]; omega)))) (Fread ω ν (fun z hz => he z ((show latticeDist x z ≤ t from hz.1).trans
        (by dsimp [t]; omega))))
  unfold rectMajorant
  have prod : (siteLaw p).real (E ∩ F) ≤ (siteLaw p).real E*(siteLaw p).real F :=
      (measureReal_inter_of_reads p (finite_boxAround x k) ((finite_boxAround x t).subset inter_subset_left)
        off Eread Fread).le
  have EA : (siteLaw p).real E≤K*((8:ℝ)^(5/4:ℝ)*(A:ℝ)^(-(5/4:ℝ))) := by
    by_cases large : 4≤A
    · rw [show E={ω | FourBox ω x k} by simp only [E,ite_eq_left large]]
      have c₀ : (A:ℝ)/8≤(k:ℝ) := by
        apply (div_le_iff₀ (by norm_num : (0:ℝ)<8)).mpr
        exact_mod_cast (show A≤k*8 by dsimp [k];omega)
      exact (H.four x k (by dsimp [k];omega) kL).trans
        (mul_le_mul_of_nonneg_left (negative_power_of_div_le Ap (by norm_num) (by norm_num) c₀) K0)
    · rw [show E=univ by simp only [E,ite_eq_right large],probReal_univ]
      have a8 : (A:ℝ)/8≤1 := (div_le_iff₀ (by norm_num : (0:ℝ)<8)).mpr (by
        exact_mod_cast (show A≤1*8 by omega))
      have c := negative_power_of_div_le Ap (by norm_num : (0:ℝ)<8) (by norm_num : (0:ℝ)≤5/4) a8
      rw [Real.one_rpow] at c
      exact c.trans (le_mul_of_one_le_left (by positivity) H.constant)
  have FB : (siteLaw p).real F≤K*((32768:ℝ)^(5/16:ℝ)*(A:ℝ)^(5/16:ℝ)*(B:ℝ)^(-(5/16:ℝ))) := by
    by_cases large : s≤t
    · rw [show F={ω | fartherThree w h x s t ω} by simp only [F,ite_eq_left large]]
      have tLow : (B:ℝ)/16384≤(t:ℝ) := by
        apply (div_le_iff₀ (by norm_num : (0:ℝ)<16384)).mpr
        exact_mod_cast (show B≤t*16384 by dsimp [t] at *;omega)
      have sUp : (s:ℝ)≤2*(A:ℝ) := by exact_mod_cast sU
      have pow := ratio_power_le (Nat.cast_nonneg s) (Nat.cast_nonneg t)
        (by positivity : 0≤(B:ℝ)/16384) (by norm_num : (0:ℝ)≤2) (by norm_num : (0:ℝ)≤5/16)
        sUp tLow (by positivity) Ap.le
      have base : ((B:ℝ)/16384)^(-(5/16:ℝ))=(16384:ℝ)^(5/16:ℝ)*(B:ℝ)^(-(5/16:ℝ)) := by
        rw [Real.div_rpow Bp.le (by norm_num : (0:ℝ)≤16384),Real.rpow_neg (by norm_num : (0:ℝ)≤16384),
          div_inv_eq_mul,mul_comm]
      rw [base] at pow
      have eq : (2:ℝ)^(5/16:ℝ)*(16384:ℝ)^(5/16:ℝ)=(32768:ℝ)^(5/16:ℝ) := by
        rw [← Real.mul_rpow (by norm_num : (0:ℝ)≤2) (by norm_num : (0:ℝ)≤16384)]
        norm_num
      have power : ((s:ℝ)/(t:ℝ))^(5/16:ℝ)≤(32768:ℝ)^(5/16:ℝ)*(A:ℝ)^(5/16:ℝ)*(B:ℝ)^(-(5/16:ℝ)) := by
        convert pow using 1
        rw [← eq]
        ring
      exact (H.fartherThree_bound x s2 large tL).trans (mul_le_mul_of_nonneg_left power K0)
    · rw [show F=univ by simp only [F,ite_eq_right large],probReal_univ]
      have hB : B≤32768*A := by dsimp [t] at large;omega
      have c₀ : (B:ℝ)/((32768:ℝ)*A)≤1 := (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast (show B≤1*(32768*A) by simpa using hB))
      have c := negative_power_of_div_le Bp (show (0:ℝ)<32768*A by positivity)
        (by norm_num : (0:ℝ)≤5/16) c₀
      rw [Real.one_rpow,Real.mul_rpow (by norm_num : (0:ℝ)≤32768) Ap.le] at c
      exact c.trans (le_mul_of_one_le_left (by positivity) H.constant)
  have M := mul_le_mul EA FB measureReal_nonneg (show 0≤K*((8:ℝ)^(5/4:ℝ)*(A:ℝ)^(-(5/4:ℝ))) by positivity)
  have exponent : (A:ℝ)^(-(5/4:ℝ))*(A:ℝ)^(5/16:ℝ)=(A:ℝ)^(-(15/16:ℝ)) := by
    rw [← Real.rpow_add Ap]
    congr 1
    norm_num
  have forms : (A:ℝ)=1+(nearestDepth w h x:ℝ) ∧ (B:ℝ)=1+(fartherDepth w h x:ℝ) := by
    unfold A B
    push_cast
    exact ⟨add_comm _ _,add_comm _ _⟩
  calc
    _ ≤ _ := prod.trans M
    _ = rectPivotalLocalConstant K*((A:ℝ)^(-(5/4:ℝ))*(A:ℝ)^(5/16:ℝ))*(B:ℝ)^(-(5/16:ℝ)) := by
      unfold rectPivotalLocalConstant
      ring
    _ = _ := by rw [exponent,forms.1,forms.2]

theorem RectArmPower.pivotal_pointwise {p : Set.Icc (0:ℝ) 1} {w h : ℕ} {K : ℝ}
    (H : RectArmPower p (max w h) K) (hw : 0<w) (hh : 0<h)
    (aspectW : w≤803*h) (aspectH : h≤803*w) {x : Site} (hx : x∈axisRectangle 0 0 w h) :
    rectPivotalProbability p w h x≤
      rectPivotalLocalConstant K*(1+(nearestDepth w h x:ℝ))^(-(15/16:ℝ)) *
        (1+(fartherDepth w h x:ℝ))^(-(5/16:ℝ)) := by
  obtain ⟨G,sub,_,price⟩ := H.local_pivotal_bound hw hh aspectW aspectH hx
  exact (measureReal_mono sub).trans price

#print axioms RectArmPower.local_pivotal_bound
#print axioms RectArmPower.pivotal_pointwise

end
end KiwiLean.R404.Triangular.RectPivotal

