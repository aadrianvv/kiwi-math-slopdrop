import KiwiLean.R007.WindowRestriction
import KiwiLean.R007.MarkedDyadicPath
import Mathlib.Data.Nat.Log
/-! An arbitrary terminal window needs no separate path CLT. Add
fictitious independent geometric letters only beyond its upper end,
couple one dyadic block of less than twice the window length, then
retain the true physical marginals of the original window and of the
entire externally marked white-noise experiment. The same envelope
controls all intermediate prefixes, for every even p≥96. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open MeasureTheory ProbabilityTheory Filter Real Finset KiwiLean.R007.BlockFourier KiwiLean.R033
open scoped ENNReal MeasureTheory ProbabilityTheory
theorem terminal_window_path {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    (n origin:ℕ)(hn:0<n)(h:ℕ→ℝ)(hp:∀i,0<h i)(cap:∀i<n,h i≤1)
    (J:Lp ℝ 2 (volume:Measure ℝ)→ₗᵢ[ℝ]Lp ℝ 2 P)
    (hJ:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P):
    let j:=windowLevel n;let l:=chunkLength j;let m:=chunkCount j;let Ω':=Ω×(Fin m→CellRow l)
    ∃Q:Measure Ω',IsProbabilityMeasure Q ∧ MeasurePreserving Prod.fst Q P ∧
       ∃X:Ω'→(Fin n→ℕ),MeasurePreserving X Q (blockLaw (fun i:Fin n=>expSuccess (h i.val) (hp _))) ∧
       ∃F:Ω'→ℝ,(∀z,0≤F z) ∧
       (∀z t,t≤n→|pref (observedError h hp (X z) (fun i:Fin n=>J (weightedCellLoad origin i.val h) z.1)) t|≤F z) ∧
       ∀p:ℕ,96≤p→Even p→Integrable (fun z=>(F z)^p) Q ∧
          (∫z,(F z)^p ∂Q)≤slabC p*((2*(n:ℝ))^((1/2:ℝ)-1/192))^p:=by
  intro j l m Ω'
  let H:=windowScale n h
  have P0(i:ℕ):0<H i:=scale_pos hp i
  have H0(i:ℕ)(hi:i<n):H i=h i:=ite_eq_left hi
  have dim:m*l=fullLength j:=(true_dyadic_shapes j).1
  have nd:n≤m*l:=((padded_shape hn).1).trans_eq dim.symm
  obtain ⟨Q,pQ,old,Xbig,cost⟩:=marked_dyadic_path j origin H P0 (fun i _=>scale_cap cap i) J hJ
  let X:=fun z:Ω'=>keepPrefix nd (originalPath z.2)
  let W:=fun w:Ω=>fun i:Fin (m*l)=>J (weightedCellLoad origin i.val H) w
  let F:=fun z:Ω'=>runAbs (observedError H P0 (originalPath z.2) (W z.1)) (m*l)
  have trueLaw:MeasurePreserving X Q (blockLaw (fun i:Fin n=>expSuccess (h i.val) (hp _))):=
    (true_kept_geom nd h hp).comp Xbig
  refine ⟨Q,pQ,old,X,trueLaw,F,fun z=>runAbs_nonneg _ _,?_,?_⟩
  · intro z t ht
    let u:=observedError H P0 (originalPath z.2) (W z.1)
    change |pref _ t|≤runAbs u (m*l)
    have Wkeep: (fun i:Fin n=>J (weightedCellLoad origin i.val h) z.1)=keepPrefix nd (W z.1):=by
      funext i
      change J (cellSD (h i.val) •unitCellLoad (origin+i.val)) z.1=J (cellSD (H i.val) •unitCellLoad (origin+i.val)) z.1
      rw [H0 i.val i.isLt]
    rw [Wkeep]
    have E:=kept_prefix_error nd h hp (originalPath z.2) (W z.1) t ht
    rw [E];exact pref_le_runAbs _ (ht.trans nd)
  · intro p large ev
    have E:=cost p large ev
    have cp:0≤slabC p:=by dsimp only [slabC];positivity [slabB_nonneg p]
    have L:(fullLength j:ℝ)≤2*(n:ℝ):=by exact_mod_cast (padded_shape hn).2
    exact ⟨E.1,E.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.rpow_le_rpow (Nat.cast_nonneg _) L (by norm_num)) p) cp)⟩
#print axioms terminal_window_path
end KiwiLean.R007.BlockApprox
