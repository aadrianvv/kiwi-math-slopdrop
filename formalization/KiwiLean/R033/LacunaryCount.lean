import KiwiLean.R033.LacunaryMask
/-! An injection from exceptional masks into their restrictions to the
bad sites gives a full factor 1/2 for every good site, not a central
binomial coefficient as in the general antichain estimate. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal

theorem sparse_mask_fraction {N:ℕ} (B u:ℝ→ℝ) (I:Set ℝ) (v:Fin N→ℝ×ℝ) {a A d r δ:ℝ}
    (ha:0<a) (A0:0≤A) (d0:0≤d) (dr:d≤r) (r1:r<1)
    (rng:∀x∈I,d≤u x ∧ u x≤r) (thin:2*A*r≤a*(1-r)) (gap:2*δ<(a/2)*d^N):
    (uniformOn (Set.univ:Set (Finset (Fin N)))).real
      {s|chooseCopy s v∈spacedNear N B u I δ}≤(1/2:ℝ)^(goodSites N (boundedGood a A) v).card:=by
  classical
  let D:=goodSites N (boundedGood a A) v
  let b:Finset (Fin N):=Finset.univ\D
  let E:Finset (Finset (Fin N)):=univ.filter (fun s=>chooseCopy s v∈spacedNear N B u I δ)
  have bd:E.card≤b.powerset.card:=by
    apply Finset.card_le_card_of_injOn (fun s=>s∩b)
    · intro s _;exact Finset.mem_powerset.mpr Finset.inter_subset_right
    intro s hs t ht same
    apply sparse_mask_injective B u I v ha A0 d0 dr r1 rng thin gap s t
      (Finset.mem_filter.mp hs).2 (Finset.mem_filter.mp ht).2
    intro j hj
    have jb:j∈b:=by simp [b,D,goodSites,hj]
    have eq:=congrArg (fun z:Finset (Fin N)=>j∈z) same
    simpa only [Finset.mem_inter,jb,and_true] using Iff.of_eq eq
  have num:E.card≤2^b.card:=by simpa only [Finset.card_powerset] using bd
  have den:b.card+D.card=N:=by simpa only [b,Finset.card_univ,Fintype.card_fin] using
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D)
  have GE:({s|chooseCopy s v∈spacedNear N B u I δ}:Set (Finset (Fin N)))=(E:Set _):=by ext s;simp [E]
  rw [GE]
  simp only [measureReal_def,uniformOn_univ,Measure.count_apply_finset,ENNReal.toReal_div,ENNReal.toReal_natCast,
    Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,ENNReal.toReal_pow,ENNReal.toReal_ofNat]
  change (E.card:ℝ)/(2:ℝ)^N≤(1/2:ℝ)^D.card
  apply (div_le_div_of_nonneg_right (show (E.card:ℝ)≤(2:ℝ)^b.card by exact_mod_cast num) (by positivity)).trans_eq
  have dp:(2:ℝ)^N=(2:ℝ)^b.card*(2:ℝ)^D.card:=
    (congrArg (fun m:ℕ=>(2:ℝ)^m) den.symm).trans (pow_add _ _ _)
  rw [dp,div_pow,one_pow]
  field_simp
#print axioms sparse_mask_fraction
end KiwiLean.R033
