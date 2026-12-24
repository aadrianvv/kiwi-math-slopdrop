import KiwiLean.R007.SideRelativeEstimate
import KiwiLean.R007.PrescribedMode
/-! Remove the arbitrary mark cutoffs in the graphical-ratio bound.
Here the two probabilities are genuinely conditioned on the same
size fibre of the independent geometric pair, not surrogate events. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch
open MeasureTheory ProbabilityTheory Finset Real

theorem late_half (d:ℕ):d≤2*(lateSites d).card:=by
  classical
  let L:=lateSites d
  let A:=Finset.univ.filter (fun i:Fin d=>¬Late i)
  have f:Set.MapsTo Fin.rev (A:Set (Fin d)) (L:Set (Fin d)):=by
    intro i hi
    have H:¬Late i:=by simpa [A] using hi
    have I:i.val<d:=i.isLt
    have J:Late i.rev:=by unfold Late at *;simp only [Fin.val_rev];omega
    simpa [L,lateSites] using J
  have B:A.card≤L.card:=Finset.card_le_card_of_injOn Fin.rev f (@Fin.revPerm d).injective.injOn
  have C:A.card+L.card=d:=by
    dsimp [A,L,lateSites]
    rw [add_comm,Finset.card_filter_add_card_filter_not,Finset.card_univ,Fintype.card_fin]
  change d≤2*L.card
  omega

theorem center_at_mode {D d:ℕ} (hD:0<D) (hd:d≤2*D):
    (d:ℝ)/8≤center (modeTilt D hD) (lateSites d) := by
  let q:=modeTilt D hD
  have M:(q:ℝ)^(2*D)=1/4:=by rw [Nat.mul_comm,pow_mul,modeTilt_half];norm_num
  have S:(∑_i∈lateSites d,(1/4:ℝ))≤center q (lateSites d):=by
    apply sum_le_sum;intro i _
    rw [←M]
    exact pow_le_pow_of_le_one q.property.1.le q.property.2.le (by have:=i.isLt;omega)
  simp only [sum_const,nsmul_eq_mul] at S
  have lc:(d:ℝ)≤2*((lateSites d).card:ℝ):=by exact_mod_cast late_half d
  linarith

theorem actual_side_deficit {n d D:ℕ} (hD:0<D) (hd:0<d) (top:d≤2*D)
    (u:ℝ) (hu:0≤u) (small:u+1≤(d:ℝ)/16):
    let q:=modeTilt D hD
    let C:=(pairLaw q d).real (eventAt n d Prior)
    let G:=(pairLaw q d).real (eventAt n d (Robust 1))
    C-G ≤ (32*(u+1)/(d:ℝ))*C + 34*Real.exp (-(u^2)/(2*((lateSites d).card:ℝ)/4)) := by
  intro q C G
  let m:=center q (lateSites d)
  let lo:=⌊m-u⌋₊
  let hi:=⌈m+u⌉₊
  let t:=Real.exp (-(u^2)/(2*((lateSites d).card:ℝ)/4))
  have b:(d:ℝ)/8≤m:=center_at_mode hD top
  have dl:0<(d:ℝ):=by exact_mod_cast hd
  have z:0≤m-u:=by linarith
  have p:0≤m+u:=by linarith
  have L:(lo:ℝ)≤m-u:=Nat.floor_le z
  have U:m+u≤hi:=Nat.le_ceil _
  have J:m-u<(lo:ℝ)+1:=Nat.lt_floor_add_one _
  have K:(hi:ℝ)<m+u+1:=Nat.ceil_lt_add_one p
  have lpos:(d:ℝ)/16≤lo:=by linarith
  have alone:0<(lo:ℝ):=by linarith
  have sub:eventAt n d (Robust 1)⊆eventAt n d Prior:=by
    rintro v ⟨x,rfl⟩
    refine ⟨⟨x.val,?_⟩,rfl⟩
    intro k hk
    have H:=x.property k hk
    simpa [Robust,Prior,gapTests] using (show cappedMass k x.val.val.1+0≤cappedMass k x.val.val.2 by
      change cappedMass k x.val.val.1+1*k≤cappedMass k x.val.val.2 at H;omega)
  have g:G≤C:=measureReal_mono sub
  have g0:0≤G:=measureReal_nonneg
  have c0:0≤C:=measureReal_nonneg
  have e0:0≤t:=(Real.exp_pos _).le
  have H:=side_relative_estimate q n d lo hi u hu L U
  change (lo:ℝ)*C≤(hi:ℝ)*G+((lo:ℝ)+d)*(2*t) at H
  have R:(lo:ℝ)*(C-G)≤(2*(u+1))*C+((lo:ℝ)+d)*(2*t):=by
    have A:((hi:ℝ)-lo)*G≤(2*(u+1))*G:=mul_le_mul_of_nonneg_right (by linarith only [J,K]) g0
    have B:=mul_le_mul_of_nonneg_left g (show 0≤2*(u+1) by positivity)
    linarith only [H,A,B]
  have C1:(2*(u+1))*C≤(lo:ℝ)*((32*(u+1)/(d:ℝ))*C):=by
    have A:2*(u+1)*(d:ℝ)≤(lo:ℝ)*(32*(u+1)):=by
      nlinarith only [mul_le_mul_of_nonneg_right lpos (show 0≤32*(u+1) by positivity)]
    have B:2*(u+1)≤(lo:ℝ)*(32*(u+1)/(d:ℝ)):=by
      rw [←mul_div_assoc];exact (le_div_iff₀ dl).mpr A
    exact (mul_le_mul_of_nonneg_right B c0).trans_eq (mul_assoc _ _ _)
  have C2:((lo:ℝ)+d)*(2*t)≤(lo:ℝ)*(34*t):=by
    nlinarith only [mul_le_mul_of_nonneg_right lpos e0]
  change C-G≤32*(u+1)/(d:ℝ)*C+34*t
  exact le_of_mul_le_mul_left ((R.trans (add_le_add C1 C2)).trans_eq (mul_add _ _ _).symm) alone
#print axioms center_at_mode
#print axioms actual_side_deficit
end KiwiLean.R007.Switch
