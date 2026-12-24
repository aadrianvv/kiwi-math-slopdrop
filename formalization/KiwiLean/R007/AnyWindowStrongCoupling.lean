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
def windowLevel (n:ℕ):ℕ:=Nat.log 2 n+1
theorem padded_shape {n:ℕ}(hn:0<n):
    n≤fullLength (windowLevel n) ∧ fullLength (windowLevel n)≤2*n:=by
  constructor
  · exact (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le
  · change 2^(Nat.log 2 n+1)≤2*n
    rw [pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hn.ne')
def windowScale (n:ℕ)(h:ℕ→ℝ)(j:ℕ):ℝ:=if j<n then h j else 1
theorem scale_pos {n:ℕ}{h:ℕ→ℝ}(hp:∀i,0<h i)(i:ℕ):0<windowScale n h i:=by
  unfold windowScale;split;exact hp i;norm_num
theorem scale_cap {n:ℕ}{h:ℕ→ℝ}(cap:∀i<n,h i≤1)(i:ℕ):windowScale n h i≤1:=by
  unfold windowScale;split
  next hi=>exact cap i hi
  next=>exact le_rfl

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
  have H0(i:ℕ)(hi:i<n):H i=h i:=if_pos hi
  have dim:m*l=fullLength j:=(true_dyadic_shapes j).1
  have nd:n≤m*l:=((padded_shape hn).1).trans_eq dim.symm
  obtain ⟨Q,pQ,old,Xbig,cost⟩:=marked_dyadic_path j origin H P0 (fun i _=>scale_cap cap i) J hJ
  let X:=fun z:Ω'=>keepPrefix nd (originalPath z.2)
  let W:=fun w:Ω=>fun i:Fin (m*l)=>J (weightedCellLoad origin i.val H) w
  let F:=fun z:Ω'=>runAbs (observedError H P0 (originalPath z.2) (W z.1)) (m*l)
  have ex(i:Fin n):expSuccess (H (i.castLE nd).val) (P0 _)=expSuccess (h i.val) (hp _):=by
    apply Subtype.ext;change 1-exp (-(H i.val))=1-exp (-(h i.val));rw [H0 i.val i.isLt]
  have trueLaw:MeasurePreserving X Q (blockLaw (fun i:Fin n=>expSuccess (h i.val) (hp _))):=by
    have q:=(keep_prefix_law nd (fun i:Fin (m*l)=>geometricMeasure (expSuccess (H i.val) (P0 _)))).comp Xbig
    change MeasurePreserving X Q (Measure.pi _) at q ⊢
    convert q using 1
    congr 1;funext i;rw [ex i]
  refine ⟨Q,pQ,old,X,trueLaw,F,fun z=>runAbs_nonneg _ _,?_,?_⟩
  · intro z t ht
    let u:=observedError H P0 (originalPath z.2) (W z.1)
    change |pref _ t|≤runAbs u (m*l)
    have E:pref (observedError h hp (X z) (fun i:Fin n=>J (weightedCellLoad origin i.val h) z.1)) t=pref u t:=by
      apply sum_congr rfl
      intro i hi
      have a:i<n:=(mem_range.mp hi).trans_le ht
      have b:i<m*l:=a.trans_le nd
      simp only [u,observedError,dif_pos a,dif_pos b,X,keepPrefix,W,weightedCellLoad,H0 i a]
    rw [E];exact pref_le_runAbs _ (ht.trans nd)
  · intro p large ev
    have E:=cost p large ev
    have cp:0≤slabC p:=by dsimp only [slabC];positivity [slabB_nonneg p]
    have L:(fullLength j:ℝ)≤2*(n:ℝ):=by exact_mod_cast (padded_shape hn).2
    exact ⟨E.1,E.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.rpow_le_rpow (Nat.cast_nonneg _) L (by norm_num)) p) cp)⟩
#print axioms terminal_window_path
end KiwiLean.R007.BlockApprox
