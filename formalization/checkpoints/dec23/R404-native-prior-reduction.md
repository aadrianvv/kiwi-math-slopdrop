# #7 / R404 Stauffer: native-prior reduction (source, not verified)

This file stores a source overlay, **not a kernel receipt or a full badge**. Use with the same-date terminal/critical packet on `dot-lean-top50` (5da44baa500b6385478c2a5371ed4cbad5d62716), first audit (78c90a37fa2e53fad220624c6317bd786f2f2ff8), and the root positive-record three-file packet (`dot-lean-top50-r404-positive-draft`, ddfbb39bfc9ef5d7b0f0360a5af71082e301a4cf). Mathematically the target is existence, strict positivity, true critical normalization, and global weighted convergence of the actual per-site exact-size law. This overlay neither proves nor assumes that target as a single input.

New reduction: clipping four individually colored paths at their first visits upgrades *one* small origin-only four-arm window at bias width E to all compact physical parameter budgets (fixed constants). Russo plus a true critical disk asymptotic yields two-sided microscopic one-arm. A circuit meeting both an arm and a corridor, by two Harris inequalities, gives the missing large-scale lower direction. Half-arm/box conversion gives the full rectangle three-arm estimate in both colours at every intermediate p. The finite exterior record test, Fourier local estimates, positivity, origin-majorant estimates, physical cutoff selection, and exterior finite-cluster tail then follow from the listed priors. At the reference scale the bias budget is identically one; the critical point and the bounded-away-from-critical reference scales are handled separately.

The GPS law in the last module is the actual compact-quad trajectory convergence in its own clock, NOT a hypothesis about exact cluster sizes. A single good outer cutoff is chosen before the dimension, marks and rounding sequences; good disk radii later may depend on the marks. Six-arm control is required only on a small multiple of the correlation scale.

Independently unproved priors in this overlay: actual GPS weak trajectory theorem and a compatible state encoding; physical planar arc straightening; the small-width annular six-arm exponent greater than 2; off-critical exponential crossing decay at the inverse-bias scale; critical literal four-arm disk normalization and its disk/square matching, the cyclic-order comparison and near-critical color stability. The optional R398 native theorem supplies the one-arm disk prefactor; it does not supply these other hypotheses. Source scope intentionally makes no claim that the external four-arm disk or GPS convergence is in mathlib.

## Source files (all SOURCE ONLY in this packet)

### `KiwiLean/R404/Dec23FourArmFisherBootstrap.lean`

SHA-256 `ddc9b0e213784969a4fec66e86cb0bd6224753600925e56a96596ed1f4dac46e`.

```lean
import KiwiLean.R404.Dec23EuclideanMaxRadius
import KiwiLean.R404.TriangularFourInduction
import KiwiLean.R404.TriangularRectPivotalUpper

/-! A single uncoloured-order four-box power estimate, on the ordinary
intermediate parameters, is enough for the *two-sided* near-critical
one-arm law at every microscopic integer radius and the actual two-colour
rectangle Russo input. No near-critical arm lower bound, triple-path
probability, RSW or macroscopic limit is an assumption of this bootstrap.
The cost in `small` is a scalar and is made small by a fixed fractional
radius in any compact near-critical parameter window. -/
noncomputable section
open Set MeasureTheory Filter Real
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular.Pivotal
open KiwiLean.R398.Arm

private theorem flip_inside_span {p u : Icc (0:ℝ) 1} (hu : (u:ℝ)∈paramSpan p) :
    (unitInterval.symm u:ℝ)∈paramSpan (unitInterval.symm p) := by
  change 1-(u:ℝ)∈Ioo (min (1/2) (1-(p:ℝ))) (max (1/2) (1-(p:ℝ)))
  change (u:ℝ)∈Ioo (min (1/2) (p:ℝ)) (max (1/2) (p:ℝ)) at hu
  rcases le_total (p:ℝ) (1/2) with le|le
  · rw [min_eq_right le,max_eq_left le] at hu
    rw [min_eq_left (by linarith : 1/2≤1-(p:ℝ)),max_eq_right (by linarith : 1/2≤1-(p:ℝ))]
    exact ⟨by linarith only [hu.2],by linarith only [hu.1]⟩
  · rw [min_eq_left le,max_eq_right le] at hu
    rw [min_eq_right (by linarith : 1-(p:ℝ)≤1/2),max_eq_left (by linarith : 1-(p:ℝ)≤1/2)]
    exact ⟨by linarith only [hu.2],by linarith only [hu.1]⟩

/-- The flipped three-arm bound uses change of measure, not a tacit
alternation assumption about the arm colors. -/
theorem FourReady.rectangle {p q u : Icc (0:ℝ) 1} {r K M D : ℝ} {L:ℕ}
    (h:FourReady p r K M D) (env:CriticalEnvelope M D) (hK:1≤K)
    (close:|(q:ℝ)-(critical:ℝ)|≤|(p:ℝ)-(critical:ℝ)|)
    (hu:(u:ℝ)∈paramSpan q) (size:(L:ℝ)≤2*r) :
    RectPivotal.RectArmPower u L (tripleCoeff M D K) := by
  have pos := hK.trans (tripleCoeff_ge hK M D)
  have white := h.multi env hK close u hu
  have black := h.multi env hK (show |(unitInterval.symm q:ℝ)-(critical:ℝ)|≤|(p:ℝ)-(critical:ℝ)| by rwa [reflected_radius]) (unitInterval.symm u) (flip_inside_span hu)
  refine ⟨pos,fun x t ht st=>white.four x t ht ((Nat.cast_le.mpr st).trans size),
    fun x s t hs st hi=>white.three x s t hs st ((Nat.cast_le.mpr hi).trans size),?_⟩
  intro x s t hs st hi
  have me := (reads_threeAnnulus x s t).asColors.measurableSet ((finite_boxAround x t).subset inter_subset_left)
  have eq := (measurePreserving_flipColors u).measureReal_preimage me.nullMeasurableSet
  exact eq.trans_le (black.three x s t hs st ((Nat.cast_le.mpr hi).trans size))

/-- Uniform-in-radius absolute perturbation from criticality. The bound is
at the *actual* radius x, stronger than just testing x=bR for fixed b. -/
theorem FourReady.scaled_disk_error {p q : Icc (0:ℝ) 1} {r K M D x : ℝ}
    (h:FourReady p r K M D) (env:CriticalEnvelope M D) (hK:1≤K)
    (close:|(q:ℝ)-(critical:ℝ)|≤|(p:ℝ)-(critical:ℝ)|)
    (xlarge:65536≤x) (size:x≤r) :
    |x^armExponent*euclideanArmProb q x-x^armExponent*diskProb x|
      ≤ |(p:ℝ)-(critical:ℝ)|*(pivotalSumConstant (completeCoeff M D (tripleCoeff M D K))*r^(3/4:ℝ)) := by
  let V:=tripleCoeff M D K
  let B:=pivotalSumConstant (completeCoeff M D V)
  have xp:0<x := by linarith
  have Vk:1≤V:=hK.trans (tripleCoeff_ge hK M D)
  have B0:0≤B:=pivotalSumConstant_nonneg ((zero_le_one.trans Vk).trans (completeCoeff_ge _ _ _))
  have raw : |euclideanArmProb q x-euclideanArmProb critical x| ≤ |(q:ℝ)-(critical:ℝ)|*(B*x^(3/4-armExponent)) := by
    apply euclideanArm_pivotal_bound_abs xp critical q
    intro u hu
    have cl:|(u:ℝ)-(critical:ℝ)|≤|(p:ℝ)-(critical:ℝ)| := (closer ⟨hu.1.le,hu.2.le⟩).trans close
    obtain ⟨lo,hi⟩ := moderate (cl.trans h.range) (show (u:ℝ)∈closedSpan u from ⟨min_le_right _ _,le_max_right _ _⟩)
    have half:halfArm u x M := by
      intro y yp lim
      exact h.point env hK y yp (by linarith only [lim,size,yp]) u cl
    exact (env.armPower Vk lo hi ((h.multi env hK close u hu).mono size) half).pivotal_sum xlarge
  calc
    _ = |euclideanArmProb q x-euclideanArmProb critical x|*x^armExponent := by
      rw [←mul_sub,abs_mul,abs_of_nonneg (Real.rpow_nonneg xp.le _),criticalArmProb_eq,mul_comm]
    _ ≤ |(q:ℝ)-(critical:ℝ)|*(B*x^(3/4-armExponent))*x^armExponent :=
      mul_le_mul_of_nonneg_right raw (Real.rpow_nonneg xp.le _)
    _ = |(q:ℝ)-(critical:ℝ)|*(B*x^(3/4:ℝ)) := by
      rw [mul_assoc,mul_assoc,←Real.rpow_add xp,sub_add_cancel]
    _ ≤ _ := mul_le_mul close (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow xp.le size (by norm_num)) B0)
      (mul_nonneg B0 (Real.rpow_nonneg xp.le _)) (abs_nonneg _)

/-- The amplitude is bounded *below* uniformly for all positive box scales
up to a fixed fraction. Monotonicity transfers the asymptotic disk lower
bound at dL even when L is small. -/
theorem near_box_arms_all_integer_scales {c:ℝ} (hc:0<c)
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)) {M D K:ℝ}
    (env:CriticalEnvelope M D) (hK:1≤K):
    ∃ d k U:ℝ, 2≤d ∧ 0<k ∧ 0<U ∧ ∀ {p:Icc (0:ℝ) 1} {r:ℝ}
      (ready:FourReady p r K M D), |(p:ℝ)-(critical:ℝ)|*
        (pivotalSumConstant (completeCoeff M D (tripleCoeff M D K))*r^(3/4:ℝ))≤c/4 →
      ∀L:ℕ,0<L→d*(L:ℝ)≤r →
        k*(L:ℝ)^(-armExponent) ≤ (siteLaw p).real {ω | (L:ℝ≥0∞)≤clusterRadius ω} ∧
        (siteLaw p).real {ω | (L:ℝ≥0∞)≤clusterRadius ω} ≤ U*(L:ℝ)^(-armExponent) := by
  obtain ⟨r₀,good⟩:=eventually_atTop.mp (lim.eventually (eventually_gt_nhds (show c/2<c by linarith)))
  let d:ℝ:=max 65536 r₀
  have d0:65536≤d:=le_max_left _ _
  have dp:0<d:=by linarith
  have d2:2≤d:=by linarith
  have M0:0<M+1:=by linarith only [env.big,Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<65536) armExponent]
  refine ⟨d,(c/4)*d^(-armExponent),(M+1)*2^armExponent,d2,by positivity,by positivity,?_⟩
  intro p r h small L hp room
  have Lp:0<(L:ℝ):=by exact_mod_cast hp
  have L1:1≤(L:ℝ):=by exact_mod_cast hp
  have bigger:d≤d*(L:ℝ):=le_mul_of_one_le_right dp.le L1
  obtain ⟨sand1,sand2⟩:=box_arm_sandwich p hp
  have cmp:= (h.scaled_disk_error env hK (q:=p) le_rfl (d0.trans bigger) room).trans small
  have lim' := good (d*L) ((le_max_right _ _).trans bigger)
  have low:(c/4)*(d*(L:ℝ))^(-armExponent)≤euclideanArmProb p (d*L):=by
    rw [Real.rpow_neg (mul_pos dp Lp).le,←div_eq_mul_inv,div_le_iff₀ (Real.rpow_pos_of_pos (mul_pos dp Lp) _),mul_comm (euclideanArmProb _ _)]
    linarith only [(abs_le.mp cmp).1,lim']
  rw [Real.mul_rpow dp.le Lp.le,←mul_assoc] at low
  have sc:2*(L:ℝ)≤d*L:=mul_le_mul_of_nonneg_right d2 Lp.le
  have mono:euclideanArmProb p (d*L)≤euclideanArmProb p (2*L):=
    measureReal_mono (fun _ ⟨x,hx,far⟩=>⟨x,hx,sc.trans far⟩)
  refine ⟨low.trans (mono.trans sand1),?_⟩
  have bound:=h.point env hK ((L:ℝ)/2) (half_pos Lp) (by linarith only [sc,room,Lp]) p le_rfl
  have hi:euclideanArmProb p ((L:ℝ)/2)≤(M+1)*((L:ℝ)/2)^(-armExponent):=by
    rw [Real.rpow_neg (half_pos Lp).le,←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos (half_pos Lp) _),mul_comm]
    exact bound
  refine sand2.trans (hi.trans_eq ?_)
  rw [Real.div_rpow Lp.le (by norm_num : (0:ℝ)≤2),Real.rpow_neg (by norm_num : (0:ℝ)≤2),div_inv_eq_mul]
  ring

#print axioms FourReady.rectangle
#print axioms FourReady.scaled_disk_error
#print axioms near_box_arms_all_integer_scales
end KiwiLean.R404.Triangular.Pivotal
```

### `KiwiLean/R404/Dec23FisherWindowFromFourArms.lean`

SHA-256 `a2f6ced9a6a6a876446c2872c489421e6258c4f85f4d924152e76c02aae5028c`.

```lean
import KiwiLean.R404.Dec23FourArmFisherBootstrap
import KiwiLean.R404.Dec23OrdinaryStripGeometry
import KiwiLean.R404.Dec23FourierGeometry

/-! The full finite-scale Fisher input at one fixed *fraction* of the
observation scale follows from a single four-arm upper bound. That
fraction may depend on the compact near-critical parameter budget, not
on the observation radius, tested size, dyadic level or derivative. -/
noncomputable section
open Set MeasureTheory Filter Real
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular
open KiwiLean.R398.Arm Pivotal RectPivotal

def FourBoxWindow (p:ℝ→Icc (0:ℝ) 1) (Λ b K:ℝ) : Prop :=
  ∀ᶠ R:ℝ in atTop, |(p R:ℝ)-(critical:ℝ)|≤Λ*R^(-(3/4:ℝ)) ∧
    ∀u:Icc (0:ℝ) 1,(u:ℝ)∈paramSpan (p R) → FourPower u (b*R) K

theorem finite_radius_budget {C Λ b₀ e:ℝ} (C0:0≤C) (Λ0:0≤Λ) (b0:0<b₀) (e0:0<e):
    ∃ b:ℝ,0<b ∧ b≤b₀ ∧ Λ*C*b^(3/4:ℝ)≤e := by
  let L:=Λ*C+1
  let b:=min b₀ ((e/L)^(4/3:ℝ))
  have Lp:0<L:=by unfold L; positivity
  have bpos:0<b:=lt_min b0 (Real.rpow_pos_of_pos (div_pos e0 Lp) _)
  have pay:b^(3/4:ℝ)≤e/L:=by
    calc _ ≤ ((e/L)^(4/3:ℝ))^(3/4:ℝ):=Real.rpow_le_rpow bpos.le (min_le_right _ _) (by norm_num)
         _ = _ := by rw [←Real.rpow_mul (div_pos e0 Lp).le,show (4/3:ℝ)*(3/4)=1 by norm_num,Real.rpow_one]
  refine ⟨b,bpos,min_le_left _ _,?_⟩
  exact (mul_le_mul (by unfold L; linarith : Λ*C≤L) pay (Real.rpow_nonneg bpos.le _) Lp.le).trans_eq (by field_simp [Lp.ne'])

private theorem reflected_near {p:Icc (0:ℝ) 1} {x:ℝ} (h:|(p:ℝ)-(critical:ℝ)|≤x):
    |(unitInterval.symm p:ℝ)-1/2|≤x := (reflected_radius p).le.trans h

theorem strip_clip {p:Icc (0:ℝ) 1} {q:ℝ} {m:ℕ} (h:StripWindow p q m):
    StripWindow p (min q 1) m := ⟨lt_min h.pos zero_lt_one,fun n a b=>(min_le_left _ _).trans (h.lower n a b)⟩

theorem fisher_at_fraction_from_four_boxes {c η Λ b₀ K:ℝ} (hc:0<c) (hη:0<η) (disk:DiskPrefactor c η)
    (Λ0:0≤Λ) (b₀p:0<b₀) (K1:1≤K) {p:ℝ→Icc (0:ℝ) 1} (input:FourBoxWindow p Λ b₀ K):
    ∃ δ:ℝ,0<δ ∧ FisherGeometry (fun T => p (T/δ)) := by
  obtain ⟨M,D,env⟩:=criticalEnvelope_of_disk hc hη disk
  let V:=tripleCoeff M D K
  let B:=pivotalSumConstant (completeCoeff M D V)
  have V1:1≤V:=K1.trans (tripleCoeff_ge K1 M D)
  have B0:0≤B:=pivotalSumConstant_nonneg ((zero_le_one.trans V1).trans (completeCoeff_ge _ _ _))
  obtain ⟨b,bp,bb,pay⟩:=finite_radius_budget B0 Λ0 b₀p (lt_min zero_lt_one (show 0<c/4 by positivity))
  obtain ⟨d,k,U,d2,kp,Up,arms⟩:=near_box_arms_all_integer_scales hc (disk.limit hη) env K1
  have dp:0<d:=by linarith
  let δ:=b/d
  have δp:0<δ:=div_pos bp dp
  obtain ⟨a,q,ap,qp,_,strip⟩:=exists_stripWindow_scale Λ0 V1 bp
  let J:=max 100 ⌈3*δ/a⌉₊
  let v:ℝ:=min q 1
  let A:=v^(2*J+1)
  have A0:0<A:=pow_pos (lt_min qp zero_lt_one) _
  have A1:A≤1:=pow_le_one₀ (lt_min qp zero_lt_one).le (min_le_right _ _)
  have Jbig:100≤J:=le_max_left _ _
  have Ja:3*δ≤(J:ℝ)*a:= (div_le_iff₀ ap).mp ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 100 ⌈3*δ/a⌉₊)))
  have decay:Tendsto (fun R:ℝ=>Λ*R^(-(3/4:ℝ))) atTop (𝓝 0):=by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/4)).const_mul Λ
  have posScale:∀ᶠ R:ℝ in atTop, 2≤a*R:=
    ((tendsto_const_mul_atTop_of_pos ap).mpr tendsto_id).eventually (eventually_ge_atTop _)
  have usable:∀ᶠ R:ℝ in atTop,(1/4:ℝ)≤(p R:ℝ) ∧ (1/4:ℝ)≤1-(p R:ℝ) ∧
      ∀s:ℕ,0<s→((4*s:ℕ):ℝ)≤δ*R→FisherPublishedInputs s 80 (p R) U k (A^4) A (A^4) (A^4) A := by
    filter_upwards [input,posScale,eventually_gt_atTop (0:ℝ),decay.eventually (eventually_lt_nhds (show (0:ℝ)<1/4 by norm_num))]
      with R cond height Rp tiny
    have near:=cond.1
    have cost:|(p R:ℝ)-(critical:ℝ)|*(B*(b*R)^(3/4:ℝ))≤min 1 (c/4):=by
      calc _ ≤ (Λ*R^(-(3/4:ℝ)))*(B*(b*R)^(3/4:ℝ)):=mul_le_mul_of_nonneg_right near (mul_nonneg B0 (Real.rpow_nonneg (mul_pos bp Rp).le _))
           _ = Λ*B*b^(3/4:ℝ):=by rw [Real.mul_rpow bp.le Rp.le,Real.rpow_neg Rp.le]; field_simp [(Real.rpow_pos_of_pos Rp (3/4:ℝ)).ne']
           _ ≤ _ := pay
    have ready:FourReady (p R) (b*R) K M D:=⟨near.trans tiny.le,cost.trans (min_le_left _ _),fun u hu=>(cond.2 u hu).mono (mul_le_mul_of_nonneg_right bb Rp.le)⟩
    have span (q':Icc (0:ℝ) 1) (cl:|(q':ℝ)-(critical:ℝ)|≤|(p R:ℝ)-(critical:ℝ)|):
        ∀u:Icc (0:ℝ) 1,(u:ℝ)∈Ioo (min (q':ℝ) (1/2)) (max (q':ℝ) (1/2))→RectArmPower u ⌊b*R⌋₊ V:=by
      intro u hu
      refine ready.rectangle env K1 cl ?_ ?_
      simpa only [paramSpan,show (critical:ℝ)=1/2 from rfl,min_comm (q':ℝ),max_comm (q':ℝ)] using hu
      exact (Nat.floor_le (mul_pos bp Rp).le).trans (by linarith only [mul_pos bp Rp])
    let m:=⌊a*R⌋₊
    have m1:1≤m:=Nat.le_floor (by linarith)
    have red:=strip_clip (strip (by linarith only [height]) near (span (p R) le_rfl))
    have black:=strip_clip (strip (by linarith only [height]) (reflected_near near) (span (unitInterval.symm (p R)) (reflected_radius _).le))
    have hi:=abs_le.mp ready.range
    have ce:(critical:ℝ)=1/2:=rfl
    refine ⟨by linarith only [hi.1,ce],by linarith only [hi.2,ce],?_⟩
    intro s hs size
    have Lroom (L:ℕ) (lvl:L≤4*s):d*(L:ℝ)≤b*R:=by
      have Lhs:(L:ℝ)≤δ*R:=(by exact_mod_cast lvl : (L:ℝ)≤((4*s:ℕ):ℝ)).trans size
      calc _ ≤ d*(δ*R):=mul_le_mul_of_nonneg_left Lhs dp.le
           _ = b*R:=by unfold δ; field_simp
    have cmp:=arms ready (cost.trans (min_le_right _ _))
    apply fisher_from_true_strips (fun L hL lvl=>(cmp L hL (Lroom L lvl)).2) (fun L hL lvl=>(cmp L hL (Lroom L lvl)).1) red black hs m1 Jbig (by decide)
    have aHalf:a*R/2≤(m:ℝ):=by linarith only [Nat.lt_floor_add_one (a*R),height]
    have w := mul_le_mul_of_nonneg_right Ja Rp.le
    have v := mul_le_mul_of_nonneg_left aHalf (Nat.cast_nonneg J)
    have s6:(6*(s:ℝ))≤(J:ℝ)*(m:ℝ):=by push_cast at size; linarith only [size,w,v]
    exact_mod_cast s6
  refine ⟨δ,δp,U,k,A^4,A,A^4,A^4,A,1/4,Up.le,kp,by positivity,A0,A1,by positivity,by positivity,A0,by norm_num,?_⟩
  have time:Tendsto (fun T:ℝ=>T/δ) atTop atTop:=by
    simpa only [div_eq_mul_inv] using tendsto_id.atTop_mul_const (inv_pos.mpr δp)
  filter_upwards [time.eventually usable] with T ht
  refine ⟨ht.1,ht.2.1,fun s hs size=>ht.2.2 s hs ?_⟩
  have eq:δ*(T/δ)=T:=by field_simp [δp.ne']
  rwa [eq]

#print axioms fisher_at_fraction_from_four_boxes
end KiwiLean.R404.Triangular
```

### `KiwiLean/R404/Dec23ArmWindowPropagation.lean`

SHA-256 `6f7c2dc8231a08198832a630cdd82520a42b2785fe9fad29b1748cbfa0e4335f`.

```lean
import KiwiLean.R404.Dec23OrdinaryStripGeometry
import KiwiLean.R404.TriangularFreshInwardSearch
/-! An arm lower bound at a small physical fraction extends to a larger
fixed fraction using literal Harris gluing; monotonicity alone gives the
opposite inequality and would not suffice. The open annular circuit
intersects both the origin arm and the left-to-right corridor. -/
noncomputable section
open Set MeasureTheory Real
open scoped ENNReal Classical
namespace KiwiLean.R404.Triangular
open KiwiLean.R398.Arm Pivotal RectPivotal

private theorem extended_arm_subset {t L:ℕ} (ht:20≤t) (hL:t<L):
    (fullPlaneArm 0 (t+1) ∩ openSurroundingCircuit 0 t) ∩ horizontalRect 0 0 L (t/4) ⊆ fullPlaneArm 0 L := by
  rintro ω ⟨⟨⟨z,hz,wz⟩,C,openC⟩,x,y,hx,hy,w⟩
  have iy: L≤latticeDist 0 y:=by
    change L≤siteRadius (y-0)
    rw [sub_zero]
    apply le_trans _ (le_max_left y.1.natAbs y.2.natAbs)
    simpa [hy]
  have xB:=w.1.2
  have yb : 0≤x.2 ∧ x.2≤((t/4:ℕ):ℤ) := by simpa [axisRectangle] using xB.2
  have inner : x∈C.inside:=C.inner_box_inside ht (by
    apply mem_boxAround_zero.mpr
    change max x.1.natAbs x.2.natAbs ≤ t/4
    exact max_le (by simp [hx]) (by omega))
  have zout:z∉C.inside:=by intro he; have f:latticeDist 0 z≤t:=C.inside_subset_box he; omega
  have yout:y∉C.inside:=by intro he; have f:latticeDist 0 y≤t:=C.inside_subset_box he; omega
  obtain ⟨a,ha,wa⟩:=walk_hits_circuit wz (C.val.center_mem_inside C.property.1.1) zout
  obtain ⟨b,hb,wb⟩:=walk_hits_circuit (w.mono inter_subset_left) inner yout
  exact ⟨y,iy,(((wa.trans ((C.val.walk_vertices ha hb).mono openC)).trans (walk_reverse wb)).trans (w.mono inter_subset_left))⟩

/-- A one-arm lower estimate at t+1 costs just five RSW occurrences to
reach L, uniformly in the microscopic and macroscopic scales and in p. -/
theorem StripWindow.propagate_origin_arm {p:Icc (0:ℝ) 1} {q:ℝ} {m t L J:ℕ}
    (S:StripWindow p q m) (hm:1≤m) (ht:20≤t) (hJ:20≤J) (long:t<L)
    (shape:L≤J*(t/4)) (width:L≤J*m) (circ:2*t≤J*m) :
    (siteLaw p).real (fullPlaneArm 0 (t+1))*(q^(2*J+1))^5 ≤
      (siteLaw p).real (fullPlaneArm 0 L) := by
  let a:=q^(2*J+1)
  have ap:0≤a:=pow_nonneg S.pos.le _
  have one: a^4 ≤ (siteLaw p).real (openSurroundingCircuit 0 t):=S.open_circuit hm _ ht hJ circ
  have two: a ≤ (siteLaw p).real (horizontalRect 0 0 L (t/4)):=S.horizontal hm _ _ (by omega) (by omega) shape width
  have hA:IncreasingColors (fullPlaneArm 0 (t+1)):=by
    rintro ω ν ⟨z,hz,w⟩ inc
    exact ⟨z,hz,w.mono (fun i hi=>inc i hi)⟩
  have fA:=finite_boxAround 0 (t+1)
  have fB:=finite_circuitTestBand 0 t
  have fC:=axisRectangle_finite 0 0 L (t/4)
  have lA:=(reads_fullPlaneArm 0 (t+1)).asColors
  have lB:=readsColors_openSurroundingCircuit 0 t
  have lC:=local_reads (local_horizontalRect 0 0 L (t/4))
  have hB:=openSurroundingCircuit_increasing 0 t
  have hC:=upper_increasing (upper_horizontalRect 0 0 L (t/4))
  have AB:=siteLaw_finite_harris p fA fB lA lB hA hB
  have ABC:=siteLaw_finite_harris p (fA.union fB) fC (lA.inter lB) lC (hA.inter hB) hC
  change _*a^5≤_
  rw [pow_succ,←mul_assoc]
  exact ((mul_le_mul ((mul_le_mul_of_nonneg_left one measureReal_nonneg).trans AB) two ap measureReal_nonneg).trans ABC).trans
    (measureReal_mono (extended_arm_subset ht long))

#print axioms StripWindow.propagate_origin_arm
end KiwiLean.R404.Triangular
```

### `KiwiLean/R404/Dec23MacroscopicArmWindow.lean`

SHA-256 `f138745ff4f2a4ed4d595337c3ffe05ee21a0336157d99eb8ee9f90189f15541`.

```lean
import KiwiLean.R404.Dec23ArmWindowPropagation
/-! An all-scale lower estimate from one fraction of the window, with
no monotonicity assumption in the Bernoulli parameter. This is the
direction not provided by the earlier upper-only SpatialArmWindow. -/
noncomputable section
open Set Filter MeasureTheory Real
open scoped ENNReal Classical
namespace KiwiLean.R404.Triangular
open RectPivotal

theorem two_sided_arms_widen {a δ b q k U:ℝ} (ap:0<a) (δp:0<δ) (bp:0<b)
    (qp:0<q) (q1:q≤1) (kp:0<k) (Up:0<U):
    ∃ k' U':ℝ,0<k' ∧ 0<U' ∧ ∀ᶠ R:ℝ in atTop, ∀p:Set.Icc (0:ℝ) 1,
      StripWindow p q ⌊a*R⌋₊ →
      (∀ L:ℕ,0<L→(L:ℝ)≤δ*R→k*(L:ℝ)^(-armExponent) ≤ (siteLaw p).real (fullPlaneArm 0 L) ∧
        (siteLaw p).real (fullPlaneArm 0 L)≤U*(L:ℝ)^(-armExponent)) →
      ∀L:ℕ,0<L→(L:ℝ)≤b*R→k'*(L:ℝ)^(-armExponent) ≤ (siteLaw p).real (fullPlaneArm 0 L) ∧
        (siteLaw p).real (fullPlaneArm 0 L)≤U'*(L:ℝ)^(-armExponent) := by
  let u:=min (δ/4) (b/4)
  have up:0<u:=lt_min (by positivity) (by positivity)
  have uδ:u≤δ/4:=min_le_left _ _
  have ub:u≤b/4:=min_le_right _ _
  let Y:=max 1 (2*b/u)
  have Y1:1≤Y:=le_max_left _ _
  have Yp:0<Y:=zero_lt_one.trans_le Y1
  let J:=max 100 (max ⌈16*b/u⌉₊ ⌈4*b/a⌉₊)
  have J1:100≤J:=le_max_left _ _
  have Ju:16*b≤(J:ℝ)*u:=(div_le_iff₀ up).mp ((Nat.le_ceil _).trans
    (by exact_mod_cast ((le_max_left ⌈16*b/u⌉₊ ⌈4*b/a⌉₊).trans (le_max_right 100 _))))
  have Ja:4*b≤(J:ℝ)*a:=(div_le_iff₀ ap).mp ((Nat.le_ceil _).trans
    (by exact_mod_cast ((le_max_right ⌈16*b/u⌉₊ ⌈4*b/a⌉₊).trans (le_max_right 100 _))))
  let v:=q^(2*J+1)
  have vp:0<v:=pow_pos qp _
  have v1:v≤1:=pow_le_one₀ qp.le q1
  have v5:0<v^5:=pow_pos vp _
  have v5le:v^5≤1:=pow_le_one₀ vp.le v1
  have ae:0≤armExponent:=by norm_num [armExponent]
  have Yu:1≤Y^armExponent:=Real.one_le_rpow Y1 ae
  refine ⟨k*v^5,U*Y^armExponent,mul_pos kp v5,mul_pos Up (Real.rpow_pos_of_pos Yp _),?_⟩
  have blow (w:ℝ) (wp:0<w) (n:ℝ):∀ᶠ R:ℝ in atTop,n≤w*R:=
    ((tendsto_const_mul_atTop_of_pos wp).mpr tendsto_id).eventually (eventually_ge_atTop _)
  filter_upwards [blow u up 160,blow a ap 2,eventually_gt_atTop (0:ℝ)] with R uR aR Rp p strip local L Lp size
  let t:=⌊u*R⌋₊
  let m:=⌊a*R⌋₊
  have tHi:(t:ℝ)≤u*R:=Nat.floor_le (mul_pos up Rp).le
  have tLow:u*R<(t:ℝ)+1:=Nat.lt_floor_add_one _
  have mLow:a*R<(m:ℝ)+1:=Nat.lt_floor_add_one _
  have ht:20≤t:=Nat.le_floor (by linarith)
  have mh:1≤m:=Nat.le_floor (by linarith)
  have small:((t+1:ℕ):ℝ)≤δ*R:=by
    push_cast
    linarith only [mul_le_mul_of_nonneg_right uδ Rp.le,tHi,uR]
  have hL:0<(L:ℝ):=by exact_mod_cast Lp
  by_cases near:(L:ℝ)≤δ*R
  · obtain ⟨lo,hi⟩:=local L Lp near
    refine ⟨(mul_le_mul_of_nonneg_right (mul_le_of_le_one_right kp.le v5le) (by positivity)).trans lo,
      hi.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right Up.le Yu) (by positivity))⟩
  · have tl : t+1≤L:=by exact_mod_cast (small.trans (le_of_not_ge near))
    have fin := local (t+1) (Nat.succ_pos _) small
    have rr : 0<((t+1:ℕ):ℝ):=by positivity
    have wJ: (16*b)*R≤(J:ℝ)*(u*R):=by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right Ju Rp.le
    have wA: (4*b)*R≤(J:ℝ)*(a*R):=by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right Ja Rp.le
    have t8:t≤8*(t/4):=by omega
    have t16:u*R≤16*((t/4:ℕ):ℝ):=by
      have z: (t:ℝ)≤8*((t/4:ℕ):ℝ):=by exact_mod_cast t8
      linarith only [z,tLow,uR]
    have m2:a*R≤2*(m:ℝ):=by linarith
    have hshape:L≤J*(t/4):=by
      have z := mul_le_mul_of_nonneg_left t16 (Nat.cast_nonneg J)
      exact_mod_cast (show (L:ℝ)≤(J:ℝ)*((t/4:ℕ):ℝ) by nlinarith only [size,wJ,z])
    have hwidth:L≤J*m:=by
      have z := mul_le_mul_of_nonneg_left m2 (Nat.cast_nonneg J)
      exact_mod_cast (show (L:ℝ)≤(J:ℝ)*(m:ℝ) by nlinarith only [size,wA,z,hL])
    have hcirc:2*t≤J*m:=by
      have z:=mul_le_mul_of_nonneg_left m2 (Nat.cast_nonneg J)
      have v:=mul_le_mul_of_nonneg_right ub Rp.le
      exact_mod_cast (show 2*(t:ℝ)≤(J:ℝ)*(m:ℝ) by nlinarith only [tHi,v,wA,z,mul_pos bp Rp])
    have grow:=strip.propagate_origin_arm mh ht (by omega : 20≤J) (by omega) hshape hwidth hcirc
    have rpow:=Real.rpow_le_rpow_of_nonpos rr (show ((t+1:ℕ):ℝ)≤L by exact_mod_cast tl) (neg_nonpos.mpr ae)
    have shell : (siteLaw p).real (fullPlaneArm 0 L)≤(siteLaw p).real (fullPlaneArm 0 (t+1)) :=
      measureReal_mono (fun _ ⟨x,hx,w⟩=>⟨x,tl.trans hx,w⟩)
    have Ybound:(L:ℝ)≤Y*((t+1:ℕ):ℝ):=by
      have v:2*b≤Y*u:=(div_le_iff₀ up).mp (le_max_right _ _)
      have A:=mul_le_mul_of_nonneg_right v Rp.le
      have B:=mul_le_mul_of_nonneg_left tLow.le Yp.le
      push_cast
      nlinarith only [size,A,B,mul_pos bp Rp]
    have hi:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hL Ybound (neg_nonpos.mpr ae)) (Real.rpow_nonneg Yp.le armExponent)
    rw [Real.mul_rpow Yp.le rr.le,←mul_assoc,←Real.rpow_add Yp,add_neg_cancel,Real.rpow_zero,one_mul] at hi
    constructor
    · calc k*v^5*(L:ℝ)^(-armExponent) = (k*(L:ℝ)^(-armExponent))*v^5 := by ring
           _ ≤ _ := ((mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left rpow kp.le).trans fin.1) v5.le).trans grow)
    · exact shell.trans (fin.2.trans ((mul_le_mul_of_nonneg_left hi Up.le).trans_eq (by ring)))

#print axioms two_sided_arms_widen
end KiwiLean.R404.Triangular
```

### `KiwiLean/R404/Dec23UniformFisherWindow.lean`

SHA-256 `be2784e4a81c2116a3dca9c862004a88c49e69a996193e058fbb324eb5fbda24`.

```lean
import KiwiLean.R404.Dec23FisherWindowFromFourArms
import KiwiLean.R404.Dec23MacroscopicArmWindow

/-! Simultaneous all-centre one-arm bounds and both strip laws on any
fixed multiple of R, under one raw four-box upper bound. The constants
are chosen *before* all the Bernoulli parameters, not path by path. -/
noncomputable section
open Set Filter MeasureTheory Real
open scoped Classical ENNReal Topology
namespace KiwiLean.R404.Triangular
open KiwiLean.R398.Arm Pivotal RectPivotal

/-- The raw input contains no triple arms, conditional probabilities,
positive crossings or Fourier observations. The bound is required up to
2R for each ordinary probability parameter in the indicated window. -/
def UniformFourBoxWindow (Λ K : ℝ) : Prop :=
  ∀ᶠ R:ℝ in atTop, ∀p:Icc (0:ℝ) 1, |(p:ℝ)-(critical:ℝ)|≤Λ*R^(-(3/4:ℝ)) → FourPower p R K

/-- Output with only genuinely local probabilities, on the full macroscopic
scale. The strip mesh aR may be tiny, but is uniform in p. -/
structure JointFisherGeometry (Λ b a q k U : ℝ) : Prop where
  mesh : 0<a
  strip_pos : 0<q
  strip_le_one : q≤1
  lower_pos : 0<k
  upper_pos : 0<U
  laws : ∀ᶠ R:ℝ in atTop, ∀p:Icc (0:ℝ) 1, |(p:ℝ)-(critical:ℝ)|≤Λ*R^(-(3/4:ℝ)) →
    StripWindow p q ⌊a*R⌋₊ ∧ StripWindow (unitInterval.symm p) q ⌊a*R⌋₊ ∧
    ∀z:Site,∀L:ℕ,0<L→(L:ℝ)≤b*R→k*(L:ℝ)^(-armExponent)≤(siteLaw p).real (fullPlaneArm z L) ∧
      (siteLaw p).real (fullPlaneArm z L)≤U*(L:ℝ)^(-armExponent)

/-- Only one prefactor (native R398), plus a single genuine sharp
near-critical four-arm estimate. No endpoint or triple bound is assumed. -/
theorem joint_geometry_from_uniform_four_boxes {c η Λ K b:ℝ} (hc:0<c) (hη:0<η) (disk:DiskPrefactor c η)
    (Λ0:0≤Λ) (K1:1≤K) (bp:0<b) (input:UniformFourBoxWindow Λ K):
    ∃a q k U:ℝ,JointFisherGeometry Λ b a q k U := by
  obtain ⟨M,D,env⟩:=criticalEnvelope_of_disk hc hη disk
  let V:=tripleCoeff M D K
  let B:=pivotalSumConstant (completeCoeff M D V)
  have V1:1≤V:=K1.trans (tripleCoeff_ge K1 M D)
  have B0:0≤B:=pivotalSumConstant_nonneg ((zero_le_one.trans V1).trans (completeCoeff_ge _ _ _))
  obtain ⟨v,vp,v1,pay⟩:=finite_radius_budget B0 Λ0 (show (0:ℝ)<1 by norm_num) (lt_min zero_lt_one (show 0<c/4 by positivity))
  obtain ⟨d,k,U,d2,kp,Up,arms⟩:=near_box_arms_all_integer_scales hc (disk.limit hη) env K1
  have dp:0<d:=by linarith
  let δ:=v/d
  have δp:0<δ:=div_pos vp dp
  obtain ⟨a,q,ap,qp,_,strip⟩:=exists_stripWindow_scale Λ0 V1 vp
  let q':=min q 1
  have qp':0<q':=lt_min qp zero_lt_one
  have q1':q'≤1:=min_le_right _ _
  obtain ⟨k',U',kp',Up',wide⟩:=two_sided_arms_widen ap δp bp qp' q1' kp Up
  refine ⟨a,q',k',U',ap,qp',q1',kp',Up',?_⟩
  have decay:Tendsto (fun R:ℝ=>Λ*R^(-(3/4:ℝ))) atTop (𝓝 0):=by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/4)).const_mul Λ
  have posScale:∀ᶠ R:ℝ in atTop, 2≤a*R:=
    ((tendsto_const_mul_atTop_of_pos ap).mpr tendsto_id).eventually (eventually_ge_atTop _)
  filter_upwards [input,wide,posScale,eventually_gt_atTop (0:ℝ),decay.eventually (eventually_lt_nhds (show (0:ℝ)<1/4 by norm_num))]
    with R raw extend height Rp tiny p near
  have cost:|(p:ℝ)-(critical:ℝ)|*(B*(v*R)^(3/4:ℝ))≤min 1 (c/4):=by
    calc _ ≤ (Λ*R^(-(3/4:ℝ)))*(B*(v*R)^(3/4:ℝ)):=mul_le_mul_of_nonneg_right near (mul_nonneg B0 (Real.rpow_nonneg (mul_pos vp Rp).le _))
         _ = Λ*B*v^(3/4:ℝ):=by rw [Real.mul_rpow vp.le Rp.le,Real.rpow_neg Rp.le]; field_simp [(Real.rpow_pos_of_pos Rp (3/4:ℝ)).ne']
         _ ≤ _ := pay
  have ready:FourReady p (v*R) K M D:=by
    refine ⟨near.trans tiny.le,cost.trans (min_le_left _ _),?_⟩
    intro u hu
    exact (raw u ((closer (q:=u) (p:=p) ⟨hu.1.le,hu.2.le⟩).trans near)).mono
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right v1 Rp.le)
  have both (t:Icc (0:ℝ) 1) (cl:|(t:ℝ)-(critical:ℝ)|≤|(p:ℝ)-(critical:ℝ)|) : StripWindow t q' ⌊a*R⌋₊ := by
    apply strip_clip
    apply strip (by linarith only [height]) (cl.trans near)
    intro u hu
    apply ready.rectangle env K1 cl
    · simpa only [paramSpan,show (critical:ℝ)=1/2 from rfl,min_comm (t:ℝ),max_comm (t:ℝ)] using hu
    exact (Nat.floor_le (mul_pos vp Rp).le).trans (by linarith only [mul_pos vp Rp])
  have red:=both p le_rfl
  have cmp:=arms ready (cost.trans (min_le_right _ _))
  have full:=extend p red (by
    intro L hL s
    rw [origin_fullPlaneArm_eq_radius hL]
    apply cmp L hL
    calc _ ≤ d*(δ*R):=mul_le_mul_of_nonneg_left s dp.le
         _ = v*R:=by unfold δ; field_simp [dp.ne'])
  refine ⟨red,both _ (reflected_radius p).le,?_⟩
  intro z L hL h
  rw [fullPlaneArm_measureReal_eq_origin]
  exact full L hL h

#print axioms joint_geometry_from_uniform_four_boxes
end KiwiLean.R404.Triangular
```

### `KiwiLean/R404/Dec23FourBoxWindowExtension.lean`

SHA-256 `e6612daaefafda7afbc956d1ba9978523533d27adc477401b9d73becb091bcb1`.

```lean
import KiwiLean.R404.Dec23UniformFisherWindow
import KiwiLean.R404.TriangularClockWindow

/-! A single small-width four-arm window at the origin suffices for
every compact parameter budget at all translated boxes, up to 2R.
The large-scale loss is a fixed multiplicative constant, NOT an extra
power of R. The four arms are clipped individually inside their original
disjoint colored regions at first contact; no color switching is used. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular
open Pivotal KiwiLean.R398.Arm

theorem Pivotal.FourBox.restrict_radius {ω:Config} {x:Site} {k t:ℕ}
    (W:FourBox ω x k) (t1:1≤t) (tk:t≤k):FourBox ω x t:=by
  rcases eq_or_lt_of_le tk with eq|lt
  · rwa [eq]
  obtain ⟨A⟩:=W
  have stop (i:Fin 2 ⊕ Fin 2):∃ y,latticeDist x y=t ∧ Walk (A.region i ∩ boxAround x t) (A.source i) y:=by
    apply walk_first_hit_radius_prefix (A.walk i) ((A.starts i).trans t1)
    change ¬latticeDist x (A.target i)≤t
    rw [A.ends]
    exact not_le.mpr lt
  choose y far walk using stop
  refine ⟨⟨fun i=>A.region i ∩ boxAround x t,A.source,y,?_,?_,A.starts,far,walk⟩⟩
  · intro i j ne
    exact (A.disjoint ne).mono inter_subset_left inter_subset_left
  intro i u h
  exact ⟨(A.colored i h.1).1,h.2⟩

theorem Clock.boxMass_antitone {p:Icc (0:ℝ) 1} {k t:ℕ} (ht:1≤t) (h:t≤k):Clock.boxMass p k≤Clock.boxMass p t:=
  measureReal_mono (μ:=siteLaw p) (fun _ hw=>Pivotal.FourBox.restrict_radius hw ht h) (measure_ne_top _ _)

/-- Widen the small origin-only comparison to the exact uniform two-sided
physical budget required by the local mass, Fisher, positivity and GPS
suppliers. The Bernoulli parameter is unchanged when clipping k to t. -/
theorem Clock.Window.uniform {E K:ℝ} (H:Clock.Window E K) (Ep:0<E) (K1:1≤K)
    (Λ:ℝ) (Λ0:0≤Λ):∃K'≥1,UniformFourBoxWindow Λ K':=by
  obtain ⟨a,ap,_,pay⟩:=finite_radius_budget (show (0:ℝ)≤1 by norm_num) Λ0 (show (0:ℝ)<1 by norm_num) Ep
  have pay':Λ*a^(3/4:ℝ)≤E:=by simpa only [mul_one] using pay
  let C:=max 1 (4/a)
  have C1:1≤C:=le_max_left _ _
  have Cp:0<C:=zero_lt_one.trans_le C1
  have coeff:1≤C^(5/4:ℝ):=Real.one_le_rpow C1 (by norm_num)
  refine ⟨K*C^(5/4:ℝ),K1.trans (le_mul_of_one_le_right (zero_le_one.trans K1) coeff),?_⟩
  have height:∀ᶠ R:ℝ in atTop, 2≤a*R:=((tendsto_const_mul_atTop_of_pos ap).mpr tendsto_id).eventually (eventually_ge_atTop _)
  filter_upwards [height,eventually_gt_atTop (0:ℝ)] with R two Rp p close x k kp hkr
  let n:=⌊a*R⌋₊
  have n1:1≤n:=Nat.le_floor (by linarith)
  have hi:(n:ℝ)≤a*R:=Nat.floor_le (mul_pos ap Rp).le
  have lo:a*R/2≤(n:ℝ):=by linarith only [Nat.lt_floor_add_one (a*R),two]
  have gain (t:ℕ) (tr:(t:ℝ)≤a*R):|(p:ℝ)-(critical:ℝ)|*(t:ℝ)^(3/4:ℝ)≤E:=by
    calc _ ≤ (Λ*R^(-(3/4:ℝ)))*(a*R)^(3/4:ℝ):=mul_le_mul close (Real.rpow_le_rpow (Nat.cast_nonneg _) tr (by norm_num)) (by positivity) (by positivity)
         _ = Λ*a^(3/4:ℝ):=by rw [Real.mul_rpow ap.le Rp.le,Real.rpow_neg Rp.le]; field_simp [(Real.rpow_pos_of_pos Rp (3/4:ℝ)).ne']
         _ ≤ _ := pay'
  apply (Clock.four_prob_le_origin p x k).trans
  by_cases kn:k≤n
  · exact (H k kp p (gain _ ((Nat.cast_le.mpr kn).trans hi))).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (zero_le_one.trans K1) coeff) (by positivity))
  have kn':n≤k:=(lt_of_not_ge kn).le
  have np:0<(n:ℝ):=by exact_mod_cast n1
  have kpos:0<(k:ℝ):=by exact_mod_cast kp
  have ratio:(k:ℝ)≤C*(n:ℝ):=by
    have ac:4≤C*a:=(div_le_iff₀ ap).mp (le_max_right _ _)
    have s:=mul_le_mul_of_nonneg_right ac Rp.le
    have t:=mul_le_mul_of_nonneg_left lo Cp.le
    nlinarith only [hkr,s,t]
  have r:=Real.rpow_le_rpow kpos.le ratio (by norm_num : (0:ℝ)≤5/4)
  have cost:(n:ℝ)^(-(5/4:ℝ))≤C^(5/4:ℝ)*(k:ℝ)^(-(5/4:ℝ)):=by
    rw [Real.mul_rpow Cp.le np.le] at r
    rw [Real.rpow_neg np.le,Real.rpow_neg kpos.le,←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos kpos _),inv_mul_eq_div,div_le_iff₀ (Real.rpow_pos_of_pos np _)]
    exact r
  exact (Clock.boxMass_antitone n1 kn').trans ((H n n1 p (gain _ hi)).trans ((mul_le_mul_of_nonneg_left cost (zero_le_one.trans K1)).trans_eq (by ring)))

#print axioms Pivotal.FourBox.restrict_radius
#print axioms Clock.Window.uniform
end KiwiLean.R404.Triangular
```

### `KiwiLean/R404/Dec23RectFromUniformFour.lean`

SHA-256 `bb52f76bf798ef319a68c27723d070422917854ec7977b6908465f17ef381c1e`.

```lean
import KiwiLean.R404.Dec23UniformFisherWindow
import KiwiLean.R404.Dec23PositiveGeometry

/-! From raw four-box power to the positive record supplier. The
three-arm inputs in both colours come from the macroscopic one-arm law
already proved by two-direction physical gluing, not from a new assumed
annular exponent. In particular every intermediate parameter at full
reference scale is admissible, even if the earlier Russo radius is tiny. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical ENNReal Topology
namespace KiwiLean.R404.Triangular
open Pivotal RectPivotal KiwiLean.R398.Arm

private theorem halfArm_of_box_upper {p:Icc (0:ℝ) 1} {r U M:ℝ} (Up:0≤U) (Mbig:(4:ℝ)^armExponent≤M)
    (KU:U*(4:ℝ)^armExponent≤M)
    (upper:∀L:ℕ,0<L→(L:ℝ)≤r→(siteLaw p).real (fullPlaneArm 0 L)≤U*(L:ℝ)^(-armExponent)):
    halfArm p r M:=by
  intro x xp s
  have ae:0≤armExponent:=by norm_num [armExponent]
  by_cases small:x≤4
  · exact ((mul_le_of_le_one_right (Real.rpow_nonneg xp.le _) (show euclideanArmProb p x≤1 from measureReal_le_one)).trans
      ((Real.rpow_le_rpow xp.le small ae).trans Mbig)).trans (by linarith)
  let L:=⌊x/2⌋₊
  have Lp:0<L:=lt_of_lt_of_le Nat.zero_lt_one (Nat.le_floor (by linarith only [not_le.mp small] : (1:ℝ)≤x/2))
  have lpos:0<(L:ℝ):=by exact_mod_cast Lp
  have low : (L:ℝ)≤x/2:=Nat.floor_le (by positivity)
  have high : x/2<(L:ℝ)+1:=Nat.lt_floor_add_one _
  have xL:x≤4*(L:ℝ):=by linarith only [not_le.mp small,high]
  have subset:{ω|EuclideanArm x ω}⊆ {ω|EuclideanArm (2*(L:ℝ)) ω}:=by
    rintro ω ⟨z,hz,far⟩
    exact ⟨z,hz,by linarith only [far,low]⟩
  have prob:euclideanArmProb p x≤U*(L:ℝ)^(-armExponent):=by
    apply ((measureReal_mono (μ:=siteLaw p) subset (measure_ne_top _ _)).trans (box_arm_sandwich p Lp).1).trans
    rw [←origin_fullPlaneArm_eq_radius Lp]
    exact upper L Lp (by linarith only [low,s,xp])
  have gain:=mul_le_mul (Real.rpow_le_rpow xp.le xL ae) prob measureReal_nonneg (Real.rpow_nonneg (by positivity) _)
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤4) lpos.le] at gain
  have eq:(4:ℝ)^armExponent*(L:ℝ)^armExponent*(U*(L:ℝ)^(-armExponent))=U*(4:ℝ)^armExponent:=by
    rw [Real.rpow_neg lpos.le]
    field_simp [(Real.rpow_pos_of_pos lpos armExponent).ne']
  exact (gain.trans_eq eq).trans (KU.trans (by linarith))

private theorem rectangle_of_four_and_half {p:Icc (0:ℝ) 1} {r M D K:ℝ} (env:CriticalEnvelope M D) (K1:1≤K)
    (four:FourPower p r K) (white:halfArm p r M) (black:halfArm (unitInterval.symm p) r M)
    {L:ℕ} (size:(L:ℝ)≤2*r):RectArmPower p L (tripleCoeff M D K):=by
  have W:=four.toMulti env K1 white black
  have B:=four.flip.toMulti env K1 black (by simpa only [dual_dual] using white)
  refine ⟨K1.trans (tripleCoeff_ge K1 M D),fun x t ht st=>W.four x t ht ((Nat.cast_le.mpr st).trans size),
    fun x s t hs st hi=>W.three x s t hs st ((Nat.cast_le.mpr hi).trans size),?_⟩
  intro x s t hs st hi
  have me := (reads_threeAnnulus x s t).asColors.measurableSet ((finite_boxAround x t).subset inter_subset_left)
  exact ((measurePreserving_flipColors p).measureReal_preimage me.nullMeasurableSet).trans_le
    (B.three x s t hs st ((Nat.cast_le.mpr hi).trans size))

/-- Full-reference-scale actual rectangle arms, uniformly for *every*
near-critical p, not merely strictly between critical and one chosen p. -/
theorem uniform_full_rect_arms {c η Λ K:ℝ} (hc:0<c) (hη:0<η) (disk:DiskPrefactor c η)
    (Λ0:0≤Λ) (K1:1≤K) (raw:UniformFourBoxWindow Λ K):
    ∃A:ℝ,1≤A ∧ ∀ᶠ R:ℝ in atTop, ∀p:Icc (0:ℝ) 1, |(p:ℝ)-(critical:ℝ)|≤Λ*R^(-(3/4:ℝ)) →
      RectArmPower p ⌊R⌋₊ A:=by
  obtain ⟨a,q,k,U,G⟩:=joint_geometry_from_uniform_four_boxes hc hη disk Λ0 K1 (show (0:ℝ)<1 by norm_num) raw
  obtain ⟨M,D,env⟩:=criticalEnvelope_of_disk hc hη disk
  let M':=max M (max ((4:ℝ)^armExponent) (U*(4:ℝ)^armExponent))
  have Mle:M≤M':=le_max_left _ _
  have E:CriticalEnvelope M' D:=⟨env.big.trans Mle,env.pos,fun x xp=>(env.prior x xp).trans Mle,env.cost⟩
  refine ⟨tripleCoeff M' D K,K1.trans (tripleCoeff_ge K1 M' D),?_⟩
  filter_upwards [raw,G.laws,eventually_gt_atTop (0:ℝ)] with R four laws Rp p near
  have half (u:Icc (0:ℝ) 1) (h:|(u:ℝ)-(critical:ℝ)|≤Λ*R^(-(3/4:ℝ))) : halfArm u R M':=by
    apply halfArm_of_box_upper G.upper_pos.le ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
    intro L hL bound
    exact ((laws u h).2.2 0 L hL (by simpa only [one_mul] using bound)).2
  exact rectangle_of_four_and_half E K1 (four p near) (half _ near) (half _ (by rwa [reflected_radius]))
    ((Nat.floor_le Rp.le).trans (by linarith only [Rp]))

/-- The nonzero-density/positive-record conclusion of §8-9 is now reduced
to the same four-arm estimate as the Fourier control. No cluster-mass or
positive-atom input is assumed. -/
theorem positive_records_from_uniform_four_boxes {c η K:ℝ} (hc:0<c) (hη:0<η) (disk:DiskPrefactor c η)
    (K1:1≤K) (raw:UniformFourBoxWindow 1 K):PositiveRecordInputs:=by
  obtain ⟨a,q,k,U,G⟩:=joint_geometry_from_uniform_four_boxes hc hη disk (show (0:ℝ)≤1 by norm_num) K1 (show (0:ℝ)<3 by norm_num) raw
  obtain ⟨M,M1,rect⟩:=uniform_full_rect_arms hc hη disk (by norm_num) K1 raw
  obtain ⟨R₀,H⟩:=eventually_atTop.mp (G.laws.and rect)
  let l₀:=max 1 ⌈R₀⌉₊
  have lf {l:ℕ} (hl:l₀≤l): R₀≤(l:ℝ):=(Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right 1 ⌈R₀⌉₊).trans hl))
  have close {l:ℕ} {p:Icc (0:ℝ) 1} (hl:l₀≤l) (h:|(p:ℝ)-1/2|*(l:ℝ)^(3/4:ℝ)≤1):
      |(p:ℝ)-(critical:ℝ)|≤1*(l:ℝ)^(-(3/4:ℝ)):=by
    have lp:0<(l:ℝ):=Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hl))
    simpa [Real.rpow_neg lp.le,one_div] using ((le_div_iff₀ (Real.rpow_pos_of_pos lp (3/4:ℝ))).mpr h)
  have mid {p u:Icc (0:ℝ) 1} (h:(u:ℝ)∈betweenCritical p):|(u:ℝ)-(critical:ℝ)|≤|(p:ℝ)-(critical:ℝ)|:=by
    have hu:(u:ℝ)∈paramSpan p:=by
      simpa only [paramSpan,betweenCritical,show (critical:ℝ)=1/2 from rfl,min_comm (p:ℝ),max_comm (p:ℝ)] using h
    exact closer ⟨hu.1.le,hu.2.le⟩
  apply positiveRecordInputs_of_two_color_arms G.lower_pos G.upper_pos.le M1 l₀
  · intro l p hl h u hu
    have h' := close hl h
    have closeU:|(u:ℝ)-(critical:ℝ)|≤1*(l:ℝ)^(-(3/4:ℝ)):=by
      rcases hu with hu|hu
      · exact (mid hu).trans h'
      exact (mid hu).trans ((reflected_radius p).le.trans h')
    simpa only [Nat.floor_natCast] using (H l (lf hl)).2 u closeU
  · intro l p hl h z L hp bound
    exact (((H l (lf hl)).1 p (close hl h)).2.2 z L hp (by exact_mod_cast bound)).2
  · intro l p hl h z L hp bound
    exact (((H l (lf hl)).1 p (close hl h)).2.2 z L hp (by exact_mod_cast bound)).1

#print axioms uniform_full_rect_arms
#print axioms positive_records_from_uniform_four_boxes
end KiwiLean.R404.Triangular
```

### `KiwiLean/R404/Dec23OutsideFromRawRectangles.lean`

SHA-256 `46665b2ac0e95c194e683d5f32e715e6512fa18053c123f4716f86d72a0c1a4d`.

```lean
import KiwiLean.R404.Dec23FourBoxWindowExtension
import KiwiLean.R404.TriangularReferenceTails

/-! Untangle the ordinary arm part from the genuine off-critical
exponential rectangle test. At referenceRadius the bias budget is
exactly one. For bounded (i.e. not near-critical) reference radii
the arm bound is trivial, with one constant. At the critical point the
same constant controls every integer radius by going to a larger R.
This also supplies the finite outer-arm input for all compact-path
convergence, without a second copy of the off-critical hypotheses. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical ENNReal Topology
namespace KiwiLean.R404.Triangular
open Pivotal RectPivotal KiwiLean.R398.Arm

/-- Only exponential decay of the actual subcritical open rectangles or
supercritical blocking closed rectangles, outside the correlation scale.
No cluster event or one-arm estimate is included. -/
def OffCriticalCrossingDecay : Prop :=
  ∃B c:ℝ,0≤B ∧ 0<c ∧ ∀p:Icc (0:ℝ) 1,(p:ℝ)≠1/2→
    (∀ s:ℕ,0<s→(siteLaw p).real (openHorizontalCrossing s)≤B*Real.exp (-(c*((s:ℝ)/referenceRadius p)))) ∨
    (∀ s:ℕ,0<s→(siteLaw p).real (wideClosedCrossing s)≤B*Real.exp (-(c*((s:ℝ)/referenceRadius p))))

theorem JointFisherGeometry.all_reference_arms {a q k U:ℝ} (G:JointFisherGeometry 1 1 a q k U):
    ∃A:ℝ,0≤A ∧ ∀p:Icc (0:ℝ) 1,∀L:ℕ,0<L→((p:ℝ)=1/2 ∨ (L:ℝ)≤referenceRadius p)→
      (siteLaw p).real (fullPlaneArm 0 L)≤A*(L:ℝ)^(-armExponent):=by
  obtain ⟨r,H⟩:=eventually_atTop.mp G.laws
  let r₀:=max 1 r
  let A:=max U (r₀^armExponent)
  have rp:0<r₀:=zero_lt_one.trans_le (le_max_left _ _)
  have ae:0≤armExponent:=by norm_num [armExponent]
  have fromR (p:Icc (0:ℝ) 1) (L:ℕ) (lp:0<L) (R:ℝ) (rR:r≤R) (Rpos:0<R) (lr:(L:ℝ)≤R)
      (near:|(p:ℝ)-(critical:ℝ)|≤1*R^(-(3/4:ℝ))): (siteLaw p).real (fullPlaneArm 0 L)≤A*(L:ℝ)^(-armExponent):=by
    exact (((H R rR p near).2.2 0 L lp (by simpa only [one_mul] using lr)).2).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  refine ⟨A,G.upper_pos.le.trans (le_max_left _ _),?_⟩
  intro p L lp cases
  rcases cases with crit|sz
  · let R:=max r₀ (L:ℝ)
    apply fromR p L lp R ((le_max_right _ _).trans (le_max_left _ _)) (rp.trans_le (le_max_left _ _)) (le_max_right _ _)
    rw [show (critical:ℝ)=1/2 from rfl,crit,sub_self,abs_zero]
    positivity
  · let T:=referenceRadius p
    by_cases large:r₀≤T
    · have Tp:0<T:=rp.trans_le large
      apply fromR p L lp T ((le_max_right _ _).trans large) Tp sz
      unfold T referenceRadius
      rw [←Real.rpow_mul (abs_nonneg _),show (-(4/3:ℝ))*(-(3/4:ℝ))=1 by norm_num,Real.rpow_one,one_mul]
    have lpos:0<(L:ℝ):=by exact_mod_cast lp
    have bound: (L:ℝ)^armExponent≤A:=(Real.rpow_le_rpow lpos.le (sz.trans (le_of_not_ge large)) ae).trans (le_max_right _ _)
    refine (show (siteLaw p).real (fullPlaneArm 0 L)≤1 from measureReal_le_one).trans ?_
    rw [Real.rpow_neg lpos.le,←div_eq_mul_inv,one_le_div (Real.rpow_pos_of_pos lpos _)]
    exact bound

/-- The same exponents and constants serve all p and all spatial paths,
not only a single first-order near-critical parameter. -/
theorem outside_suppliers_of_four_and_crossings {c η K:ℝ} (hc:0<c) (hη:0<η) (disk:DiskPrefactor c η)
    (K1:1≤K) (raw:UniformFourBoxWindow 1 K) (tails:OffCriticalCrossingDecay):
    ReferenceRectangleInputs ∧ ∃A B h:ℝ,0≤A ∧ 0≤B ∧ 0<h ∧ ∀p:Icc (0:ℝ) 1,FiniteRadiusPowerInputs p A B h:=by
  obtain ⟨a,q,k,U,G⟩:=joint_geometry_from_uniform_four_boxes hc hη disk (show (0:ℝ)≤1 by norm_num) K1 (show (0:ℝ)<1 by norm_num) raw
  obtain ⟨A,A0,arms⟩:=G.all_reference_arms
  obtain ⟨B,h,B0,hp,decay⟩:=tails
  have ref (p:Icc (0:ℝ) 1) (pc:(p:ℝ)≠1/2):
      SubcriticalTailInputs p (referenceRadius p) A B h ∨ SupercriticalTailInputs p (referenceRadius p) A B h:=by
    rcases decay p pc with left|right
    · exact Or.inl ⟨fun L pos bound=>arms p L pos (Or.inr bound),left⟩
    exact Or.inr ⟨fun L pos bound=>arms p L pos (Or.inr bound),right⟩
  refine ⟨⟨A,B,h,A0,B0,hp,ref⟩,A,B,h,A0,B0,hp,?_⟩
  intro p
  by_cases pc:(p:ℝ)=1/2
  · exact Or.inl (fun L pos=>arms p L pos (Or.inl pc))
  exact Or.inr ⟨referenceRadius p,referenceRadius_ge_one p pc,ref p pc⟩

#print axioms JointFisherGeometry.all_reference_arms
#print axioms outside_suppliers_of_four_and_crossings
end KiwiLean.R404.Triangular
```

### `KiwiLean/R404/Dec23SpatialFromMacroLaws.lean`

SHA-256 `2409eb097107a087e97cf22f2852e77514878ce30b13ba0c9afcd85ad701aabb`.

```lean
import KiwiLean.R404.Dec23FourBoxWindowExtension
import KiwiLean.R404.Dec23RectFromUniformFour
import KiwiLean.R404.TriangularMultipointFourPower
import KiwiLean.R404.TriangularOrdinaryArmRatio
import KiwiLean.R404.TriangularRectRSWMacroArm
import KiwiLean.R404.TriangularSpatialArmWindow
import KiwiLean.R404.TriangularRemoveVolumeCutoff

/-! Native off-diagonal marks: all located microscopic arm errors,
inside-out conditional arm ratios, open blocking circuits, and Riemann
majorants implied by the *same* raw four-box bound. Only cofinal
macroscopic disk decisions are left for the quad limit. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical ENNReal NNReal Topology
namespace KiwiLean.R404.Triangular
open Pivotal RectPivotal KiwiLean.R398.Arm

def CofinalMacroDiskLaws : Prop :=
  ∀ (lam:ℝ) (P:Bool→NearCriticalSpatialPath lam) (L:ℝ),∃K≥max 1 L,
  ∀(m:ℕ),0<m→∀(y:Fin m→ℝ×ℝ),spatialInterior K y→MultipointMacroDiskLimits (fun j=>(P j).rounded y) K

private theorem width_inside_between {p u:Icc (0:ℝ) 1} (h:(u:ℝ)∈betweenCritical p):
    |(u:ℝ)-(critical:ℝ)|≤|(p:ℝ)-(critical:ℝ)|:=by
  have hu:(u:ℝ)∈paramSpan p:=by
    simpa only [paramSpan,betweenCritical,show (critical:ℝ)=1/2 from rfl,min_comm (p:ℝ),max_comm (p:ℝ)] using h
  exact closer ⟨hu.1.le,hu.2.le⟩

theorem common_rect_arms {ι σ:Type*} {z:ι→PhysicalPlane} {o:ι} {lam c η K:ℝ}
    (f:σ→NearCriticalMultipointPath z o lam) (hc:0<c) (hη:0<η) (disk:DiskPrefactor c η)
    (K1:1≤K) (raw:UniformFourBoxWindow (|lam|+1) K):
    ∃A≥1, ∀j,∀ᶠ R:ℝ in atTop,∀u:Icc (0:ℝ) 1,
      (u:ℝ)∈betweenCritical ((f j).p R) ∪ betweenCritical (unitInterval.symm ((f j).p R))→RectArmPower u ⌊1*R⌋₊ A:=by
  obtain ⟨A,Ap,H⟩:=uniform_full_rect_arms hc hη disk (by positivity) K1 raw
  refine ⟨A,Ap,?_⟩
  intro j
  filter_upwards [H,(f j).parameter_window_eventually] with R tests near u hu
  rw [one_mul]
  apply tests
  rcases hu with hu|hu
  · exact (width_inside_between hu).trans near
  exact (width_inside_between hu).trans ((reflected_radius _).le.trans near)

theorem multipoint_ports_from_raw_four {ι σ:Type*} {z:ι→PhysicalPlane} {o:ι} {lam c η K b:ℝ}
    (f:σ→NearCriticalMultipointPath z o lam) (hc:0<c) (hη:0<η) (disk:DiskPrefactor c η)
    (K1:1≤K) (raw:UniformFourBoxWindow (|lam|+1) K) (bp:0<b) (b1:b≤1/2):
    ∃ d ∈ Ioc (0:ℝ) b, ∃(C:ℝ) (q A:ℝ≥0),0≤C ∧ 0<q ∧ q<1 ∧ 1≤A ∧
      LocatedMicroscopicArmBound f d c C ∧ MultipointOrdinaryInputs f d q A:=by
  have four:MultipointFourPower f b K:=by
    intro j v vp vb
    filter_upwards [raw,(f j).parameter_window_eventually,eventually_gt_atTop (0:ℝ)] with R F near Rp u hu
    exact (F u ((closer (q:=u) (p:=(f j).p R) ⟨hu.1.le,hu.2.le⟩).trans near)).mono
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (show v≤1 by linarith) Rp.le)
  obtain ⟨d,hd,H,H1,multi,_⟩:=four.both bp K1 hc hη disk
  obtain ⟨M,D,env⟩:=criticalEnvelope_of_disk hc hη disk
  obtain ⟨w,hw,ready⟩:=multi.ready hd.1 H1 M D
  have Pw:=ready.armPower env H1
  let C₀:=pivotalSumConstant (completeCoeff M D H)
  have C0:0≤C₀:=pivotalSumConstant_nonneg ((zero_le_one.trans H1).trans (completeCoeff_ge _ _ _))
  have mic:=locatedMicroscopicArmBound_of_pivotal disk hc hη C0 (centeredArmPivotalGrowth_of_armPower Pw)
  obtain ⟨J,J1,test⟩:=common_rect_arms f hc hη disk K1 raw
  obtain ⟨q,qp,circ⟩:=ordinaryCircuit_of_rect_arms f hd.1 (show (0:ℝ)<1 by norm_num) J1 test
  let q':=min q (1/2:ℝ≥0)
  have qp':0<q':=lt_min qp (by norm_num)
  have q1':q'<1:=(min_le_right _ _).trans_lt (by norm_num)
  have cir':MultipointCircuitBounds f d q':=by
    intro j v v0 vd
    filter_upwards [circ j v v0 vd] with R H i t ht ts
    exact (by exact_mod_cast (min_le_left q (1/2:ℝ≥0)) : (q':ℝ≥0∞)≤q).trans (H i t ht ts)
  obtain ⟨v,hv,A,A1,ord⟩:=multi.ordinary hd.1 H1 hc hη disk cir'
  let r:=min v w
  have rp:0<r:=lt_min hv.1 hw.1
  have rv:r≤v:=min_le_left _ _
  have rw':r≤w:=min_le_right _ _
  refine ⟨r,⟨rp,(rv.trans hv.2).trans hd.2⟩,(4*((|lam|+1)*C₀+1)+c)/c,q',A,by positivity,qp',q1',A1,?_,ord.restrict rv⟩
  exact fun j u up ur=>mic j u up (ur.trans_le rw')

theorem mark_separation {m:ℕ} {K:ℝ} {y:Fin m→ℝ×ℝ} (Kp:0<K) (inside:spatialInterior K y):
    ∃b:ℝ,0<b ∧ b≤1/2 ∧ Pairwise (fun i j=>4*b<dist (spatialPhysicalMarks y i) (spatialPhysicalMarks y j)) ∧
      ∀i,dist (spatialPhysicalMarks y i) 0+b<K:=by
  let z:=spatialPhysicalMarks y
  have inj:Function.Injective z:=equilateralCoordinates_injective.comp inside.1
  have far:∀i,dist (z i) 0<K:=by
    intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · simpa [z,spatialPhysicalMarks,equilateralCoordinates_zero] using Kp
    simpa only [z,spatialPhysicalMarks,Fin.cons_succ,dist_zero_right] using inside.2 j
  let f (u:Fin (m+1)×Fin (m+1)):=if u.1=u.2 then 1 else dist (z u.1) (z u.2)/8
  let g (i:Fin (m+1)):=(K-dist (z i) 0)/2
  have fp:∀x,0<f x:=by
    intro x
    unfold f
    split_ifs with h
    · norm_num
    exact div_pos (dist_pos.mpr (fun e=>h (inj e))) (by norm_num)
  have gp:∀i,0<g i:=fun i=>half_pos (sub_pos.mpr (far i))
  let S:=Finset.univ.image f
  let T:=Finset.univ.image g
  have Sp:S.Nonempty:=Finset.univ_nonempty.image f
  have Tp:T.Nonempty:=Finset.univ_nonempty.image g
  have sp:0<S.min' Sp:=by obtain ⟨x,_,eq⟩:=Finset.mem_image.mp (Finset.min'_mem S Sp); rw [←eq]; exact fp x
  have tp:0<T.min' Tp:=by obtain ⟨x,_,eq⟩:=Finset.mem_image.mp (Finset.min'_mem T Tp); rw [←eq]; exact gp x
  let b:=min (1/2:ℝ) (min (S.min' Sp) (T.min' Tp))
  have bp:0<b:=lt_min (by norm_num) (lt_min sp tp)
  refine ⟨b,bp,min_le_left _ _,?_,?_⟩
  · intro i j ij
    have bound:b≤f (i,j):=(min_le_right _ _).trans ((min_le_left _ _).trans (Finset.min'_le S _ (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩)))
    have eq:f (i,j)=dist (z i) (z j)/8:=by simp [f,ij]
    rw [eq] at bound
    linarith only [bound,bp]
  intro i
  have bound:b≤g i:=(min_le_right _ _).trans ((min_le_right _ _).trans (Finset.min'_le T _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)))
  change b≤(K-dist (z i) 0)/2 at bound
  linarith only [bound,bp]

theorem good_spatial_cutoffs_from_macro_and_four {c η E K:ℝ} (hc:0<c) (hη:0<η) (disk:DiskPrefactor c η)
    (Ep:0<E) (K1:1≤K) (win:Clock.Window E K) (macroLaw:CofinalMacroDiskLaws):
    ∀(lam:ℝ) (P:Bool→NearCriticalSpatialPath lam) (L:ℝ),∃k≥L,GoodSpatialCutoff P k:=by
  intro lam P L
  obtain ⟨J,J1,raw⟩:=win.uniform Ep K1 (|lam|+1) (by positivity)
  obtain ⟨a,q,t,U,G⟩:=joint_geometry_from_uniform_four_boxes hc hη disk (by positivity) J1 (show (0:ℝ)<1 by norm_num) raw
  have near (j:Bool):∀ᶠ R:ℝ in atTop, |((P j).p R:ℝ)-(critical:ℝ)|≤(|lam|+1)*R^(-(3/4:ℝ)):=
    ((P j).rounded (fun _:Fin 1=>(0:ℝ×ℝ))).parameter_window_eventually
  have origin:SpatialOriginArmWindow P 1 U:=by
    apply SpatialOriginArmWindow.of_fullPlaneArm
    intro j
    filter_upwards [G.laws,near j] with R h n l pos size
    exact ((h ((P j).p R) n).2.2 0 l pos size).2
  obtain ⟨k,kl,macroP⟩:=macroLaw lam P L
  have kp:0<k:=zero_lt_one.trans_le ((le_max_left _ _).trans kl)
  obtain ⟨A,A0,Aarm⟩:=origin.cutoffMajorant (by norm_num) G.upper_pos.le k
  refine ⟨k,(le_max_right _ _).trans kl,A,A0,Aarm,?_⟩
  intro m mp y inside
  obtain ⟨b,bp,b1,sep,far⟩:=mark_separation kp inside
  obtain ⟨v,hv,C,q',A',C0,qp,q1,A1,mic,ord⟩:=multipoint_ports_from_raw_four (fun j=>(P j).rounded y) hc hη disk J1 raw bp b1
  refine ⟨v,c,C,q',A',hv.1,hc,C0,?_,?_,qp,q1,A1,mic,ord,macroP m mp y inside⟩
  · intro i j ij
    linarith only [sep ij,hv.2]
  intro i
  linarith only [far i,hv.2]

#print axioms multipoint_ports_from_raw_four
#print axioms good_spatial_cutoffs_from_macro_and_four
end KiwiLean.R404.Triangular
```

### `KiwiLean/R404/Dec23FisherWindowAtActualScale.lean`

SHA-256 `08bbe215b7c746405b460f3cbcca9c0c1701bc2c018c07d0516baa2631c49f63`.

```lean
import KiwiLean.R404.Dec23SpatialFromMacroLaws
import KiwiLean.R404.Dec23OutsideFromRawRectangles
import KiwiLean.R398.OuterFaceCycle
import KiwiLean.R398.GlobalLowest

/-! Native Fisher estimates at all original radii. No rescaling of
p or shell cutoff is left in either reference law or window law. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical ENNReal Topology
namespace KiwiLean.R404.Triangular
open Pivotal RectPivotal KiwiLean.R398.Arm

theorem JointFisherGeometry.fisher {a q k U Λ:ℝ} (G:JointFisherGeometry Λ 1 a q k U)
    {p:ℝ→Icc (0:ℝ) 1} (near:∀ᶠ R:ℝ in atTop, |(p R:ℝ)-(critical:ℝ)|≤Λ*R^(-(3/4:ℝ))) : FisherGeometry p:=by
  let J:=max 100 ⌈4/a⌉₊
  let A:=q^(2*J+1)
  have ap:=G.mesh
  have A0:0<A:=pow_pos G.strip_pos _
  have A1:A≤1:=pow_le_one₀ G.strip_pos.le G.strip_le_one
  have Ja:4≤(J:ℝ)*a:=(div_le_iff₀ ap).mp ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 100 ⌈4/a⌉₊)))
  have decay:Tendsto (fun R:ℝ=>Λ*R^(-(3/4:ℝ))) atTop (𝓝 0):=by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/4)).const_mul Λ
  have tall:∀ᶠ R:ℝ in atTop,2≤a*R:=((tendsto_const_mul_atTop_of_pos ap).mpr tendsto_id).eventually (eventually_ge_atTop _)
  refine ⟨U,k,A^4,A,A^4,A^4,A,1/4,G.upper_pos.le,G.lower_pos,by positivity,A0,A1,by positivity,by positivity,A0,by norm_num,?_⟩
  filter_upwards [near,G.laws,decay.eventually (eventually_lt_nhds (show (0:ℝ)<1/4 by norm_num)),tall,eventually_gt_atTop (0:ℝ)] with R nr H tiny height Rp
  obtain ⟨red,black,arms⟩:=H (p R) nr
  have bound:=abs_le.mp (nr.trans tiny.le)
  have ce:(critical:ℝ)=1/2:=rfl
  refine ⟨by linarith only [bound.1,ce],by linarith only [bound.2,ce],?_⟩
  intro s sp room
  let m:=⌊a*R⌋₊
  have m1:1≤m:=Nat.le_floor (by linarith)
  have m2:a*R/2≤(m:ℝ):=by linarith only [Nat.lt_floor_add_one (a*R),height]
  have size:6*s≤J*m:=by
    have big:=mul_le_mul_of_nonneg_right Ja Rp.le
    have h:=mul_le_mul_of_nonneg_left m2 (Nat.cast_nonneg J)
    push_cast at room
    exact_mod_cast (show 6*(s:ℝ)≤(J:ℝ)*(m:ℝ) by nlinarith only [room,big,h,Rp])
  have allL (L:ℕ) (lp:0<L) (ls:L≤4*s):k*(L:ℝ)^(-armExponent) ≤ (siteLaw (p R)).real {ω | (L:ℝ≥0∞)≤clusterRadius ω} ∧
      (siteLaw (p R)).real {ω | (L:ℝ≥0∞)≤clusterRadius ω}≤U*(L:ℝ)^(-armExponent):=by
    rw [←origin_fullPlaneArm_eq_radius lp]
    apply arms 0 L lp
    rw [one_mul]
    exact (by exact_mod_cast ls : (L:ℝ)≤((4*s:ℕ):ℝ)).trans room
  exact fisher_from_true_strips (fun L lp ls=>(allL L lp ls).2) (fun L lp ls=>(allL L lp ls).1) red black sp m1
    (le_max_left _ _) (by decide) size

theorem fisherGeometry_of_ClockWindow {c η E K lam:ℝ} (hc:0<c) (hη:0<η) (disk:DiskPrefactor c η)
    (Ep:0<E) (K1:1≤K) (win:Clock.Window E K) (P:NearCriticalSpatialPath lam):FisherGeometry P.p:=by
  obtain ⟨J,J1,raw⟩:=win.uniform Ep K1 (|lam|+1) (by positivity)
  obtain ⟨a,q,t,U,G⟩:=joint_geometry_from_uniform_four_boxes hc hη disk (by positivity) J1 (show (0:ℝ)<1 by norm_num) raw
  exact G.fisher ((P.rounded (fun _:Fin 1=>(0:ℝ×ℝ))).parameter_window_eventually)

/-- The nonspatial suppliers and all local Fourier controls for every path.
Only the common cutoff disk decisions and the large-scale sub/supercritical
crossing decay are outside this finite physical bootstrap. -/
theorem profile_suppliers_from_small_four_window {c η E K:ℝ} (hc:0<c) (hη:0<η) (disk:DiskPrefactor c η)
    (Ep:0<E) (K1:1≤K) (win:Clock.Window E K) (macroLaw:CofinalMacroDiskLaws) (tails:OffCriticalCrossingDecay):
    JointSpatialFourierInputs ∧ ReferenceFourierInputs ∧ ReferenceRectangleInputs ∧ PositiveRecordInputs:=by
  obtain ⟨J,J1,raw⟩:=win.uniform Ep K1 1 (by norm_num)
  have pos:=positive_records_from_uniform_four_boxes hc hη disk J1 raw
  obtain ⟨rect,A,B,h,A0,B0,hp,outside⟩:=outside_suppliers_of_four_and_crossings hc hη disk J1 raw tails
  have cuts:=good_spatial_cutoffs_from_macro_and_four hc hη disk Ep K1 win macroLaw
  have sides : ∀ s : ℕ, 0<s → CrosscutTwoSides s := fun _ hs r =>
    ⟨(r.trace_subset_both_closures hs).1,(r.trace_subset_both_closures hs).2,r.upper_lower_disjoint⟩
  have geo:=fun (lam:ℝ) (P:NearCriticalSpatialPath lam)=>fisherGeometry_of_ClockWindow hc hη disk Ep K1 win P
  refine ⟨?_,?_,rect,pos⟩
  · intro lam P
    exact ⟨A,B,h,A0,B0,hp,fun j=>Eventually.of_forall (fun R=>outside ((P j).p R)),cuts lam P,
      fun j=>exact_window_shells_of_geometry simpleOuterFaceBoundary sides (P j) (geo lam (P j))⟩
  exact exact_reference_fourier_of_geometry simpleOuterFaceBoundary sides
    (fun s _=>geo s (constantNearCriticalPath s))

#print axioms JointFisherGeometry.fisher
#print axioms profile_suppliers_from_small_four_window
end KiwiLean.R404.Triangular
```

### `KiwiLean/R404/Dec23GPSCommonCutoffs.lean`

SHA-256 `269eec7ed209e69a8a54fc1e222b12c33b53f036e874a252544e080ef09d3fd9`.

```lean
import KiwiLean.R404.Dec23SpatialFromMacroLaws
import KiwiLean.R404.TriangularGPSWeakTrajectory
import KiwiLean.R404.TriangularShortcutFixedGoodCutoff
import KiwiLean.R404.TriangularShortcutSixLocalExt

/-! One common macroscopic cutoff for *every* finite mark tuple, from the
actual one-time GPS weak convergence in its own clock. Four-arm, six-arm
and planar straightening enter as literal separate prior inputs; no
connectivity convergence, nonzero macroscopic disk, or spatial density
is assumed. The outer cutoff depends on lam and on the common state
law, NOT on the tuple, dimension or path. -/
noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal Topology
namespace KiwiLean.R404.Triangular
open Pivotal RectPivotal KiwiLean.R398.Arm

/-- The expected 2+β six-arm bound is needed only below one small fraction
of the physical scaling radius. Substantially weaker than a probability
bound on the conditional disk tests. -/
def LocalSixArmWindow : Prop :=
  ∀Λ:ℝ,0≤Λ→∃ d C β:ℝ,0<d ∧ d≤1 ∧ 0≤C ∧ 0<β ∧ ∀ᶠ R:ℝ in atTop,
    ∀p:Icc (0:ℝ) 1, |(p:ℝ)-(critical:ℝ)|≤Λ*R^(-(3/4:ℝ)) →
    ∀ (z:Site) (s t:ℕ),0<s→s<t→(t:ℝ)≤d*R→
      (siteLaw p).real {ω|AnnularShortcutSixArms ω z s t}≤C*((s:ℝ)/(t:ℝ))^(2+β)

private theorem cutoff_above {State:Type*} [PseudoMetricSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    (D:ShortcutQuadTopology State) (ν:ProbabilityMeasure State) (L:ℝ):
    ∃K≥max 1 L,D.goodOuterCutoff (ν:Measure State) K:=by
  by_contra! h
  let a:=max 1 L
  have no:∀ᵐ K ∂(volume:Measure ℝ), K∉Ioo a (a+1):=(D.ae_goodOuterCutoff (ν:Measure State)).mono
    (fun K good inside=>h K inside.1.le good)
  have bad:=measure_eq_zero_iff_ae_notMem.mpr no
  rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at bad
  linarith

theorem common_macro_disk_laws_from_GPS {State:Type*} [PseudoMetricSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    {D:ShortcutQuadTopology State} (E:ShortcutCompactQuadStateEncoding D) (law:ℝ→ProbabilityMeasure State)
    (clock:ℝ→ℝ) (gps:GPSWeakStateLimitInput E law clock) {c₄ c η e K:ℝ}
    (clock_asym:Tendsto (fun R:ℝ=>clock R*R^(5/4:ℝ)) atTop (𝓝 c₄))
    (arc:ShortcutArcStraightening PhysicalPlane) (six:LocalSixArmWindow)
    (hc:0<c) (hη:0<η) (disk:DiskPrefactor c η) (ep:0<e) (K1:1≤K) (win:Clock.Window e K):CofinalMacroDiskLaws:=by
  intro lam P L
  let ν:=law (2*c₄*lam)
  obtain ⟨Kcut,Kl,good⟩:=cutoff_above D ν L
  have Kp:0<Kcut:=zero_lt_one.trans_le ((le_max_left _ _).trans Kl)
  obtain ⟨J,J1,raw⟩:=win.uniform ep K1 (|lam|+1) (by positivity)
  refine ⟨Kcut,Kl,?_⟩
  intro m mp y inside
  letI : Nontrivial (Fin (m+1)):=Fin.nontrivial_iff_two_le.mpr (by omega)
  let f:=fun j=>(P j).rounded y
  obtain ⟨d,C,β,dp,d1,C0,βp,tests⟩:=six (|lam|+1) (by positivity)
  have sixp:MultipointShortcutSixPower f:=by
    apply MultipointShortcutSixPower.of_local_window
    intro j
    refine ⟨d,C,β,dp,d1,C0,βp,?_⟩
    filter_upwards [tests,(f j).parameter_window_eventually] with R H near
    exact H ((f j).p R) near
  obtain ⟨A,A1,rtest⟩:=common_rect_arms f hc hη disk J1 raw
  have unit:=sixp.shortcutUnitOrdinary (fun j=>blocking_of_rect_arms (f j).p (by positivity : 0≤|lam|+1) A1 (show (0:ℝ)<1 by norm_num) (f j).parameter_window_eventually (rtest j))
  have lower:=annulusLower_of_rect_arms f (show (0:ℝ)<1 by norm_num) A1 (fun j=>(rtest j).mono (fun R H u hu=>H u (Or.inl hu)))
  obtain ⟨W⟩:=ShortcutWeakMacroInputs.nonemptyOfGPSWeakStateLimit E law clock gps f clock_asym arc unit
    ⟨1,by norm_num,fun j i a b ap ab b1=>lower j i a b ap ab b1.le⟩
  obtain ⟨b,bp,_,sep,_⟩:=mark_separation Kp inside
  exact W.macroDiskLimits_of_good_cutoff bp Kp (by simp [spatialPhysicalMarks,equilateralCoordinates_zero]) sep good

#print axioms common_macro_disk_laws_from_GPS
end KiwiLean.R404.Triangular
```

### `KiwiLean/R404/Dec23NativePriorReduction.lean`

SHA-256 `57872e795caac437d7276865fa72734771a81fc39250ac5aca9a3e1ef18c929e`.

```lean
import KiwiLean.R404.Dec23GPSCommonCutoffs
import KiwiLean.R404.Dec23FisherWindowAtActualScale
import KiwiLean.R404.TriangularClockNormalization
import KiwiLean.R404.TriangularDerivedCriticalTail

/-! Full ranked conclusion under literature-scale primitives, not a
completed formalization of Stauffer. The record, Fisher, terminal-law,
Fourier, conditional ratio, volume tightness, and shape limits are all
derived rather than posited. The remaining explicit inputs refer only to
ordinary lattice arm/rectangle events, an actual quad trajectory weak
limit, and planar arc straightening. -/
noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal Topology ContDiff
namespace KiwiLean.R404.Triangular
open Pivotal RectPivotal KiwiLean.R398.Arm

def RankedStaufferProfile : Prop :=
  ∃ (cV : ℝ) (F : ℕ → ℝ → ℝ), 0 < cV ∧ CriticalCumulativeLimit cV ∧
      (∀ c, CriticalCumulativeLimit c → c = cV) ∧
      (∀ j, Continuous (F j)) ∧ (∀ x, 0 < F 0 x) ∧
      (∀ x ≠ 0, ContDiffAt ℝ ∞ (F 0) x) ∧ F 0 0 = sizeExponent*cV ∧
      (∀ j (H : ℝ), 0 ≤ H → ∃ B ≥ 0, ∀ x, |F j x| ≤ B*(1+|x|)^(-H)) ∧
      (∀ j (H : ℝ), 0 ≤ H → ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ p : Set.Icc (0:ℝ) 1,
        (1+|cardinalityParameter n p|)^H *
          |scaledCardinalityDiff j n p-F j (cardinalityParameter n p)| ≤ ε) ∧
      (∀ H : ℝ, 0 ≤ H → ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ p : Set.Icc (0:ℝ) 1,
        (1+|cardinalityParameter n p|)^H *
          |(n:ℝ)^(187/91:ℝ)*(fullVolumeMass p n/(n:ℝ))-F 0 (cardinalityParameter n p)| ≤ ε) ∧
      (∀ I : Set ℝ, IsCompact I → ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ p : Set.Icc (0:ℝ) 1,
        cardinalityParameter n p ∈ I →
          |(n:ℝ)^(187/91:ℝ)*(fullVolumeMass p n/(n:ℝ))/F 0 (cardinalityParameter n p)-1| ≤ ε) ∧
      ∀ j x, F j x = iteratedDeriv j (fun v => v^(-(1+sizeExponent)) * F 0 (x*v^parameterExponent)) 1

/-- The prior one-arm disk form is native in the optional adapter below.
The 4-arm disk law, critical order, near-critical stability, and GPS
crossing-clock normalization are distinct; none is silently conflated. -/
theorem ranked_profile_from_GPS_and_lattice_priors {State Traj:Type*}
    [PseudoMetricSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    [PseudoMetricSpace Traj] [MeasurableSpace Traj] [OpensMeasurableSpace Traj]
    {D:ShortcutQuadTopology State} (E:ShortcutCompactQuadStateEncoding D) (law:ℝ→ProbabilityMeasure State)
    (gps:GPSWeakTrajectoryInput (Traj:=Traj) E law Clock.fourArm)
    (arc:ShortcutArcStraightening PhysicalPlane) (six:LocalSixArmWindow) (tails:OffCriticalCrossingDecay)
    {c η:ℝ} (hc:0<c) (hη:0<η) (one:DiskPrefactor c η)
    {T:ℝ→Set Site} {C d b A δ B s K κ:ℝ} {Q N:Clock.OuterTest}
    (four:Clock.DiskInput T C d) (faces:Clock.ShapeInput Q N s K κ)
    (order:Clock.CriticalOrder b A) (stability:Clock.Stability δ B):RankedStaufferProfile:=by
  obtain ⟨e,ep,K',K1,win⟩:=stability.window four order
  obtain ⟨clock,_hc4,limit⟩:=Clock.normalized_clock four faces
  have macros:=common_macro_disk_laws_from_GPS E law Clock.fourArm gps.to_weakStateLimit limit arc six hc hη one ep K1 win
  obtain ⟨joint,ref,rect,positive⟩:=profile_suppliers_from_small_four_window hc hη one ep K1 win macros tails
  exact nearCritical_profile_with_derived_critical_tail joint ref rect positive

#print axioms ranked_profile_from_GPS_and_lattice_priors
end KiwiLean.R404.Triangular
```

### `optional/r404/KiwiLean/R404/Dec23NativePriorEndpoint.lean`

SHA-256 `c43784bcbf9fd08e28e341d5b7f2002de8cd3801c788ba6efbfe137ad75dfc96`.

```lean
import KiwiLean.R404.Dec23NativePriorReduction
import KiwiLean.R398.SharpOneArm
/-! Same full conditional rank-7 reduction, using the previously native
unconditional sharp one-arm prefactor. No varying percolation prior is
supplied by R398; this is not a full verification badge. -/
noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal Topology
namespace KiwiLean.R404.Triangular
open Pivotal RectPivotal KiwiLean.R398.Arm
theorem ranked_profile_from_published_non_one_arm_priors {State Traj:Type*}
    [PseudoMetricSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    [PseudoMetricSpace Traj] [MeasurableSpace Traj] [OpensMeasurableSpace Traj]
    {D:ShortcutQuadTopology State} (E:ShortcutCompactQuadStateEncoding D) (law:ℝ→ProbabilityMeasure State)
    (gps:GPSWeakTrajectoryInput (Traj:=Traj) E law Clock.fourArm)
    (arc:ShortcutArcStraightening PhysicalPlane) (six:LocalSixArmWindow) (tails:OffCriticalCrossingDecay)
    {T:ℝ→Set Site} {C d b A δ B s K κ:ℝ} {Q N:Clock.OuterTest}
    (four:Clock.DiskInput T C d) (faces:Clock.ShapeInput Q N s K κ)
    (order:Clock.CriticalOrder b A) (stability:Clock.Stability δ B):RankedStaufferProfile:=by
  obtain ⟨η,c,d',hη,hc,_,_,one,_⟩:=KiwiLean.R398.sharpOneArm
  exact ranked_profile_from_GPS_and_lattice_priors E law gps arc six tails hc (lt_min hη zero_lt_one) one four faces order stability

#print axioms ranked_profile_from_published_non_one_arm_priors
end KiwiLean.R404.Triangular
```

