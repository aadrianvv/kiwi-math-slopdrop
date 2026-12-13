import KiwiLean.P6b.TwoPartCritical
import KiwiLean.P6b.TwoPartDensity
import KiwiLean.P6b.BoundedCore
import KiwiLean.P6b.ProbeSubsequence

/-! No sequence of competitors can beat the two-class lattice rule.
The tolerance for the finite missing-edge tests is chosen independently
of the codimension obtained in the bounded-loss step. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6a Deletion Extremes Spread Fibers Finset Filter
open scoped Topology Classical
noncomputable section

variable {V : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    [∀ j, Nonempty (V j)] {p ε : ℝ} {H : ℝ → ℝ} {lower : Bool} {x : ℕ → ℝ}

theorem tolerances (hl : 1/2 < p) (hu : p < 1) (hε : 0 < ε) :
    ∃ C τ : ℝ, 1 < C ∧ C < 1+ε ∧ C ≤ Real.exp (slope p) ∧
      0 < τ ∧ τ < 1 ∧ 1 < (1-τ)*C := by
  have he : 1 < Real.exp (slope p) := Real.one_lt_exp_iff.mpr (window_positive hl hu).1
  obtain ⟨C,hC,hC'⟩ := exists_between (lt_min (lt_add_of_pos_right (1:ℝ) hε) he)
  have hc := zero_lt_one.trans hC
  have ha : 1/C < 1 := (div_lt_one hc).mpr hC
  obtain ⟨τ,hτ,hτ'⟩ := exists_between (sub_pos.mpr ha)
  exact ⟨C,τ,hC,(lt_min_iff.mp hC').1,(lt_min_iff.mp hC').2.le,hτ,
    hτ'.trans (sub_lt_self _ (by positivity)),(div_lt_iff₀ hc).mp (by linarith only [hτ'])⟩

set_option maxHeartbeats 1300000 in
theorem no_violation (h : Scalar.Profile H) (hl : 1/2 < p) (hu : p < 1)
    (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj]
    (hn : Tendsto (fun j ↦ Fintype.card (V j)) atTop atTop)
    (hcap : ∀ᶠ j in atTop, density (G j) ≤ cap p (Fintype.card (V j)))
    (hcomp : ∀ᶠ j in atTop, Competitor lower p (G j) (x j))
    (hε : 0 < ε)
    (hbad : ∀ᶠ j in atTop, (1+ε)*best lower p (Fintype.card (V j)) <
      x j / movingB 1 H p (Fintype.card (V j))) : False := by
  have hlo : 1/(((1:ℕ):ℝ)+1) < p := by norm_num; exact hl
  have hhi : p < 1/((1:ℕ):ℝ) := by simpa using hu
  let r := Real.exp (-slope p)
  have hr : 0 < r := Real.exp_pos _
  have hfloor : ∀ᶠ j in atTop, r ≤ rel 1 H p (G j) := by
    filter_upwards [hcomp,hbad,hn.eventually (best_lower lower hl hu),
      hn.eventually (movingB_pos H (t := 1) le_rfl hlo hhi)] with j hj hv hb hm
    exact hb.trans ((le_mul_of_one_le_left (hr.le.trans hb)
      (le_add_of_nonneg_right hε.le)).trans
        (hv.le.trans (div_le_div_of_nonneg_right hj.le hm.le)))
  obtain ⟨hx,hs⟩ := density_of_cap_score h (t := 1) le_rfl hlo hhi G hn hcap hr hfloor
  have hn' : Tendsto (fun j ↦ (Fintype.card (V j):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  obtain ⟨C,τ,hC,hC',hC'',hτ,hτ',hCT⟩ := tolerances hl hu hε
  have hI : Fintype.card Bool = 1+1 := by decide
  obtain ⟨δ,P⟩ := params_exists h (t := 1) le_rfl hlo hhi true hI hC
  obtain ⟨hb,hba,hsum,_⟩ := pair_profile hl hu
  obtain ⟨d,hd,hprep⟩ := common_actual hb (by linarith) hτ hτ'
  have hv := branch_exponential h (t := 1) le_rfl hlo hhi G hn' hx (half_pos hr) hs
  obtain ⟨c,hm,he⟩ := branch_partitions h (t := 1) le_rfl hlo hhi true hI G hn' hx hv
  obtain ⟨φ,L,b,e,hφ,hm',he',hi,hc⟩ := bounded_core h (t := 1) le_rfl hlo hhi true hI G c
    hn' hx hm he (half_pos hr) hs (half_pos (lt_min P.hδ (half_pos hd)))
  have ht := hφ.tendsto_atTop
  have hnear : Near (V := fun j ↦ V (φ j)) 1 H p true (r/2) r (fun j ↦ G (φ j)) b :=
    ⟨hn'.comp ht,hx.comp ht,hm',he',ht.eventually hcap,half_pos hr,ht.eventually hs,
      hr,ht.eventually hfloor⟩
  obtain ⟨ψ,z,J,η,hψ,hη,hz,hz',hmz,hsize⟩ :=
    probe_subseq (V := fun j ↦ V (φ j)) (W := fun j ↦ Fin (Fintype.card (V (φ j))-L))
      (fun j ↦ G (φ j)) e b (branchMass 1 p true) hm'
  have hu' := hψ.tendsto_atTop
  have htop := ht.comp hu'
  exact independent_excluded (hnear.sub hu') P hprep hd hτ' hCT hC' hC''
    (W := fun j ↦ Fin (Fintype.card (V (φ (ψ j)))-L)) (fun j ↦ e (ψ j))
    (hu'.eventually hi) (hu'.eventually hc) (z := z) (J := J) hz hz' hmz hη hsize
    (htop.eventually hfloor) (htop.eventually hcomp) (htop.eventually hbad)

#print axioms tolerances
#print axioms no_violation
end
end KiwiLean.P6b.TwoPart
