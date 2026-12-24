import KiwiLean.R404.Dec24PublishedNolinWindows
/-! Multipoint open circuit supplier with a single lower bound for an
arbitrary family of paths converging to the same scaled tilt. This is the
quantifier order needed in the microscopic arm-coupling theorem. Only
Nolin's ordinary RSW up to his length and his product lower bound plus
DGLZ's critical disk four-arm normalization enter; no arm estimate outside
its characteristic window is requested. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Filter MeasureTheory Clock RectPivotal
open scoped ENNReal Topology
private theorem strips_open {p:ℝ→Bias}{d q:ℝ}(dp:0<d)
    (H:∀ᶠ R:ℝ in atTop,∀ n:ℕ,3≤n→(n:ℝ)≤d*R →
       q≤(siteLaw (p R)).real (relaxedHorizontal (-1) (-1) (803*n) n)) :
    ∀ᶠ R:ℝ in atTop,∀ n:ℕ,1≤n→(n:ℝ)≤(d/2)*R →
       q≤(siteLaw (p R)).real (horizontalRect 0 0 (803*n) n) := by
  filter_upwards [H,eventually_ge_atTop (4/d)] with R prior big n hn hi
  have large := (div_le_iff₀ dp).mp big
  have : ((n+2:ℕ):ℝ)≤d*R := by push_cast;linarith only [large,hi]
  exact (prior _ (by omega) this).trans (measureReal_mono (strip_trim hn))

/-- The probability does not depend on the center, path, intermediate
lattice scale, or its mesh. `A` can exceed the near-critical window:
only the narrow strips used in the gluing must fit inside that window. -/
theorem uniform_circuit_from_height {d A q:ℝ}(dp:0<d) (A0:0<A)(qp:0<q) :
    ∃ Q:ℝ,0<Q ∧ ∀ (p:ℝ→Bias),
    (∀ᶠ R:ℝ in atTop,∀ n:ℕ,1≤n→(n:ℝ)≤d*R →
      q≤(siteLaw (p R)).real (horizontalRect 0 0 (803*n) n)) →
     ∀ᶠ R:ℝ in atTop,∀(c:Site)(t:ℕ),20≤t→(t:ℝ)≤A*R→
       Q≤(siteLaw (p R)).real (openSurroundingCircuit c t) := by
  let j:=max 20 ⌈(4*A)/d⌉₊
  refine ⟨(q^(2*j+1))^4,by positivity,?_⟩
  intro p h
  filter_upwards [h,eventually_ge_atTop (2/d)] with R strip large c t ht cap
  have dR:2≤d*R:=by have z:=(div_le_iff₀ dp).mp large;linarith only [z]
  have rp:0<R:=(div_pos (by norm_num) dp).trans_le large
  let m:=⌊d*R⌋₊
  have m1:1≤m:=(Nat.le_floor_iff (mul_pos dp rp).le).mpr (by norm_num;linarith only [dR])
  have mh:(m:ℝ)≤d*R:=Nat.floor_le (mul_pos dp rp).le
  have ml:d*R/2≤(m:ℝ):=by have h:=Nat.lt_floor_add_one (d*R);linarith only [h,dR]
  have window:StripWindow (p R) q m := ⟨qp,fun n h h'=>strip n h ((Nat.cast_le.mpr h').trans mh)⟩
  have hi:j≥20:=le_max_left _ _
  have jD:4*A≤(j:ℝ)*d:=(div_le_iff₀ dp).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))
  apply window.open_circuit m1 c ht hi
  have lr:=mul_le_mul_of_nonneg_right jD rp.le
  have jm:=mul_le_mul_of_nonneg_left ml (Nat.cast_nonneg j)
  exact_mod_cast (show 2*(t:ℝ)≤(j:ℝ)*(m:ℝ) by nlinarith only [lr,jm,cap])

/-- The open-circuit input of `ordinaryCircuit_of_rect_arms`, now from
literal published inputs instead of an all-intermediate-pivotal bound. -/
theorem multipoint_ordinary_circuits {ι σ:Type*} {z:ι→PhysicalPlane}{o:ι}{lam c K q g η ε b₀:ℝ}
    (f:σ→NearCriticalMultipointPath z o lam)(qprior:PublishedNolin ε K q g η)(bp:0<b₀)
    (sharp:Sharp (fun R=>Clock.weight (diskExit R)) c) :
    ∃ q:ℝ≥0,0<q ∧ ∀ j b,0<b→b<b₀→∀ᶠ R:ℝ in atTop,∀ (i:ι)(t:ℕ),
       20≤t→(t:ℝ)≤b*R/8→(q:ℝ≥0∞)≤siteLaw ((f j).p R) (openSurroundingCircuit ((f j).points R i) t) := by
  let Λ:=|lam|+1
  have lp:0<Λ:=by dsimp [Λ];positivity
  obtain ⟨d,hd,W⟩:=characteristic_uniform (L:=nolinLength ε) sharp lp qprior.positive_g
  obtain ⟨Q,hQ,uniform⟩:=uniform_circuit_from_height (d:=d/2) (half_pos hd) bp qprior.positive_q
  have eq:(Q.toNNReal:ℝ)=Q:=Real.coe_toNNReal _ hQ.le
  refine ⟨Q.toNNReal,by exact_mod_cast (show (0:ℝ)<(Q.toNNReal:ℝ) by rwa [eq]),?_⟩
  intro j b hb hb'
  have N:∀ᶠ R:ℝ in atTop,|((f j).p R:ℝ)-1/2|≤Λ*R^(-(3/4:ℝ)):=bounded_parameter (f j)
  have lor:Tendsto (fun R:ℝ=>Λ*R^(-(3/4:ℝ))) atTop (𝓝 0):=by simpa only [mul_zero] using
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/4)).const_mul Λ
  have H:=W (f j).p N (by
    filter_upwards [N,lor.eventually_lt_const qprior.near] with R lo hi ne
    exact qprior.product _ ne (lo.trans_lt hi))
  have S:=uniform (f j).p (strips_open hd (by
    filter_upwards [H] with R h n nn nr
    exact qprior.rsw _ true n nn (h.imp id (fun hh=>nr.trans hh))))
  filter_upwards [S,eventually_gt_atTop (0:ℝ)] with R gs rp i t ht htr
  have h:=mul_le_mul_of_nonneg_right hb'.le rp.le
  have A:=(gs ((f j).points R i) t ht (by nlinarith only [h,htr,mul_nonneg hb.le rp.le]))
  rw [←ENNReal.ofReal_coe_nnreal,eq,ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _),←measureReal_def]
  exact A
#print axioms multipoint_ordinary_circuits
end KiwiLean.R404.Triangular.OrdinaryArms
