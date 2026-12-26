import KiwiLean.R033.SmallEndBits
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Sum
/-! Anti-concentration when only an adaptively chosen subset of switches
has a positive gap. Other coordinates may have arbitrary signs and sizes;
we fix their values on each fiber and only apply Sperner in the selected
cube. This permits random numbers of good pairs for atomic iid laws. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Finset Set Real
theorem partial_cube_sperner {α β ι:Type*} [Fintype α] [Fintype β] [Fintype ι]
    [DecidableEq α] [DecidableEq β] [DecidableEq ι] (e:α⊕β≃ι) (base:ℝ→ℝ) (inc:ι→ℝ→ℝ)
    (I:Set ℝ) {δ:ℝ} (hd:0≤δ) (gap:∀ i:α,∀ x∈I,2*δ < inc (e (.inl i)) x):
    (nearMin base inc I δ).card ≤ 2^(Fintype.card β)*(Fintype.card α).choose (Fintype.card α/2):=by
  classical
  let A:=nearMin base inc I δ
  let left:=fun (s:Finset ι)=>(e.symm.finsetCongr s).toLeft
  let right:=fun (s:Finset ι)=>(e.symm.finsetCongr s).toRight
  let g:=fun (i:α)=>inc (e (.inl i))
  let bg:=fun (t:Finset β) (x:ℝ)=>base x+∑j∈t,inc (e (.inr j)) x
  have E(s:Finset ι) (x:ℝ):bitValue base inc s x=bitValue (bg (right s)) g (left s) x:=by
    let v:=e.symm.finsetCongr s
    have H:v.map e.toEmbedding=s:=by
      change e.finsetCongr (e.symm.finsetCongr s)=s
      simpa only [Equiv.finsetCongr_symm] using e.finsetCongr.apply_symm_apply s
    have J:∑i∈s,inc i x=∑i∈v,inc (e i) x:=by
      rw [←H,Finset.sum_map];rfl
    unfold bitValue
    rw [J,Finset.sum_sum_eq_sum_toLeft_add_sum_toRight]
    dsimp only [v,bg,right,left,g]
    ring
  have F(t:Finset β):(A.filter (fun s=>right s=t)).card ≤ (Fintype.card α).choose (Fintype.card α/2):=by
    apply le_trans _ (nearMin_sperner (bg t) g I hd gap)
    apply Finset.card_le_card_of_injOn left
    · intro s hs
      obtain ⟨hs,rt⟩:=Finset.mem_filter.mp hs
      have P:=(Finset.mem_filter.mp hs).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      simpa only [E,rt] using P
    · intro s hs v hv eq
      apply e.symm.finsetCongr.injective
      rw [←(e.symm.finsetCongr s).toLeft_disjSum_toRight,←(e.symm.finsetCongr v).toLeft_disjSum_toRight]
      exact congrArg₂ Finset.disjSum eq ((Finset.mem_filter.mp hs).2.trans (Finset.mem_filter.mp hv).2.symm)
  change A.card ≤ _
  rw [Finset.card_eq_sum_card_fiberwise (s:=A) (f:=right) (t:=Finset.univ) (fun _ _=>Finset.mem_univ _)]
  exact (Finset.sum_le_sum (fun t _=>F t)).trans_eq (by simp)

theorem partial_cube_sqrt {β ι:Type*} [Fintype β] [Fintype ι] [DecidableEq β] [DecidableEq ι]
    (m:ℕ) (e:Fin (2*m)⊕β≃ι) (base:ℝ→ℝ) (inc:ι→ℝ→ℝ) (I:Set ℝ) {δ:ℝ} (hd:0≤δ)
    (gap:∀ i:Fin (2*m),∀x∈I,2*δ < inc (e (.inl i)) x):
    ((nearMin base inc I δ).card:ℝ)/(2:ℝ)^(Fintype.card ι)≤1/√((m:ℝ)+1):=by
  have H:=partial_cube_sperner e base inc I hd gap
  simp only [Fintype.card_fin,Nat.mul_div_cancel_left _ (by decide : 0<2)] at H
  have C:=Fintype.card_congr e
  simp only [Fintype.card_sum,Fintype.card_fin] at C
  apply le_trans _ (centralMass_sqrt m)
  unfold centralMass
  rw [←C,pow_add,pow_mul,show (2:ℝ)^2=4 by norm_num]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have HH:((nearMin base inc I δ).card:ℝ)≤(2:ℝ)^Fintype.card β*(Nat.centralBinom m:ℝ):=by exact_mod_cast H
  nlinarith only [mul_le_mul_of_nonneg_right HH (show (0:ℝ)≤4^m by positivity)]
#print axioms partial_cube_sqrt
end KiwiLean.R033
