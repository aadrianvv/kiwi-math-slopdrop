import KiwiLean.S0007.CutStability

/-! Explicit quantitative bridge for the global Kemeny maximizer proof.
Use q = n^(1/4) instead of fractional real powers, keeping all estimates
polynomial. All edges below belong to the same finite cut family. -/
namespace KiwiLean.S0007
noncomputable section
open Finset
variable {E : Type*}

/-- The actual quotient edge sum forces the total active size and the
best distinct edge cut into a small neighborhood. The fourth-root parameter
avoids a convergence or compactness premise. -/
theorem explicit_best_cut_with_budget {q n H s k K : ℝ} (F : Finset E) (u : E → ℝ)
    (hq : 10^10 ≤ q) (hn : n=q^4)
    (hH : q^2≤H) (hH' : H≤q^2+1)
    (hs : 0≤s) (hsn : s≤n) (hk : 0≤k) (hks : H*k≤s)
    (ht : (F.card:ℝ)+1=n-s+k)
    (hu : ∀ e∈F,0≤u e ∧ u e≤s^2/8)
    (hlower : n^3/54-n^2/3≤K)
    (hupper : K≤(∑ e∈F,u e)+n^2*H+3*n^3/H) :
    |s-2*n/3|≤13*q^3 ∧
    (32/100:ℝ)*n≤F.card ∧ (F.card:ℝ)≤(34/100:ℝ)*n ∧
    (F.card:ℝ)*(s^2/8)≤n^3/54+q^10/8 ∧ K≤n^3/54+(41/8:ℝ)*q^10 ∧
    ∃ e∈F, s^2/8-u e≤22*q^6 := by
  let t : ℝ := F.card
  let B := s^2/8
  let A := ∑ e∈F,u e
  have qpos : 0<q := by linarith only [hq]
  have qone : 1≤q := by linarith
  have q2pos : 0<q^2 := sq_pos_of_pos qpos
  have npos : 0<n := by rw [hn]; positivity
  have Hpos : 0<H := q2pos.trans_le hH
  have Bpos : 0≤B := by dsimp [B]; positivity
  have qt : q^2*k≤n := (mul_le_mul_of_nonneg_right hH hk).trans (hks.trans hsn)
  -- q² k ≤ q⁴ ⇒ k ≤ q², after one exact division.
  have kbd' : k≤q^2 := by
    rw [hn] at qt
    apply (mul_le_mul_iff_right₀ q2pos).mp
    nlinarith only [qt]
  have sumBound : A≤t*B := by
    dsimp [A,t,B]
    simpa using sum_le_sum (fun e he ↦ (hu e he).2)
  have tbd : t≤n-s+k := by dsimp [t]; linarith only [ht]
  have tBbd : t*B≤(n-s)*B+q^10/8 := by
    have kb := mul_le_mul kbd' (pow_le_pow_left₀ hs hsn 2)
      (sq_nonneg s) (sq_nonneg q)
    rw [hn] at kb
    dsimp [B]
    nlinarith only [mul_le_mul_of_nonneg_right tbd (sq_nonneg s),kb]
  have hdvd : n^3/H≤q^10 := by
    apply (div_le_iff₀ Hpos).2
    rw [hn]
    have hmul := mul_le_mul_of_nonneg_right hH (show 0≤q^10 by positivity)
    nlinarith only [hmul]
  have hq8_10 : q^8≤q^10 := by
    have h := mul_le_mul_of_nonneg_right (show 1≤q^2 by nlinarith [sq_nonneg (q-1)])
      (show 0≤q^8 by positivity)
    nlinarith only [h]
  have err : n^2*H+3*n^3/H≤5*q^10 := by
    have hmul := mul_le_mul_of_nonneg_left hH' (sq_nonneg n)
    have e₁ : n^2*H≤q^10+q^8 := by
      rw [hn] at hmul ⊢; nlinarith only [hmul]
    rw [show 3*n^3/H=3*(n^3/H) by ring]
    linarith only [e₁,hdvd,hq8_10]
  have lowloss : n^2/3≤q^10/3 := by rw [hn]; nlinarith only [hq8_10]
  have shapeIdentity : n^3/54-(n-s)*B=(3*s-2*n)^2*(3*s+n)/216 := by dsimp [B]; ring
  have shape_nonneg : 0≤n^3/54-(n-s)*B := by rw [shapeIdentity]; positivity
  have shapeGap : n^3/54-(n-s)*B≤7*q^10 := by
    nlinarith only [hlower,hupper,sumBound,tBbd,err,lowloss]
  have edgeGap : t*B-A≤7*q^10 := by
    nlinarith only [hlower,hupper,tBbd,err,lowloss,shape_nonneg]
  have hsquare : (s-2*n/3)^2≤168*q^6 := by
    have h := mul_nonneg (sq_nonneg (3*s-2*n)) (show 0≤3*s by positivity)
    have h' : (3*s-2*n)^2*n≤1512*q^10 := by
      nlinarith only [shapeGap,shapeIdentity,h]
    have rel : (s-2*n/3)^2*q^4≤168*q^6*q^4 := by rw [hn] at h' ⊢; nlinarith only [h']
    exact (mul_le_mul_iff_left₀ (show 0<q^4 by positivity)).mp rel
  have habs : |s-2*n/3|≤13*q^3 := by
    have hs' : |s-2*n/3|^2=(s-2*n/3)^2 := sq_abs _
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    nlinarith only [hsquare,hs',show 0≤q^6 by positivity]
  have hq3small : 13*q^3≤n/1000 := by
    rw [hn]
    have hh := mul_le_mul_of_nonneg_right (show 13000≤q by linarith) (show 0≤q^3 by positivity)
    nlinarith only [hh]
  have hq2small : q^2≤n/1000 := by
    rw [hn]
    have hh := mul_le_mul_of_nonneg_right (show 1000≤q^2 by nlinarith [sq_nonneg (q-1000)]) (sq_nonneg q)
    nlinarith only [hh]
  have hone : 1≤n/1000 := by rw [hn]; nlinarith [sq_nonneg (q^2-1000)]
  have tlow : (32/100:ℝ)*n≤t := by
    have hh := (abs_le.mp habs).2
    dsimp [t] at *; linarith only [ht,hk,hh,hq3small,hone,npos]
  have thigh : t≤(34/100:ℝ)*n := by
    have hh := (abs_le.mp habs).1
    dsimp [t] at *; linarith only [ht,kbd',hh,hq2small,hq3small,npos]
  have tpos : 0<t := by linarith
  have hF : F.Nonempty := card_pos.mp (by exact_mod_cast (show (0:ℝ)<(F.card:ℝ) from tpos))
  obtain ⟨e,he,hgap⟩ := near_saturating_tree_edge F hF u B (7*q^10) edgeGap
  have target : 7*q^10/t≤22*q^6 := by
    apply (div_le_iff₀ tpos).2
    have hh := mul_le_mul_of_nonneg_right tlow (show 0≤22*q^6 by positivity)
    rw [hn] at hh
    nlinarith only [hh,show 0≤q^10 by positivity]
  have tmax : t*B≤n^3/54+q^10/8 := by linarith only [tBbd,shape_nonneg]
  have Kmax : K≤n^3/54+(41/8:ℝ)*q^10 := by
    change K≤A+n^2*H+3*n^3/H at hupper
    linarith only [hupper,sumBound,tmax,err]
  exact ⟨habs,tlow,thigh,tmax,Kmax,e,he,hgap.trans target⟩

theorem explicit_best_cut {q n H s k K : ℝ} (F : Finset E) (u : E → ℝ)
    (hq : 10^10 ≤ q) (hn : n=q^4)
    (hH : q^2≤H) (hH' : H≤q^2+1)
    (hs : 0≤s) (hsn : s≤n) (hk : 0≤k) (hks : H*k≤s)
    (ht : (F.card:ℝ)+1=n-s+k)
    (hu : ∀ e∈F,0≤u e ∧ u e≤s^2/8)
    (hlower : n^3/54-n^2/3≤K)
    (hupper : K≤(∑ e∈F,u e)+n^2*H+3*n^3/H) :
    |s-2*n/3|≤13*q^3 ∧
    (32/100:ℝ)*n≤F.card ∧ (F.card:ℝ)≤(34/100:ℝ)*n ∧
    ∃ e∈F, s^2/8-u e≤22*q^6 := by
  obtain ⟨snear,tl,tu,_,_,e,he,hgap⟩ :=
    explicit_best_cut_with_budget F u hq hn hH hH' hs hsn hk hks ht hu hlower hupper
  exact ⟨snear,tl,tu,e,he,hgap⟩

#print axioms explicit_best_cut_with_budget
#print axioms explicit_best_cut
end
end KiwiLean.S0007
