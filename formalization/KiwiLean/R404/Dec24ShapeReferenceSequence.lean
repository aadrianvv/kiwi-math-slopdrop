import KiwiLean.R404.Dec24ShapeExactSequence
import KiwiLean.R404.Dec24ShapeScalarCompact

/-! K1613, §3: every positive target mass and real near-critical tilt
has a reference sequence of literal positive exact-size events. Shift
past the scalar local-limit positivity cutoff; no arbitrary conditional
probability on a zero-mass fiber is introduced. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

theorem exists_shapeReferenceSequence (llt : Shape.ScalarLLT) (lam v : ℝ) (hv : 0<v) :
    ∃ s : ShapeExactSequence lam v, (∀ i, ((s.p i:ℝ)-1/2)*(s.R i)^(3/4:ℝ)=lam) ∧
       (∀ i, (s.n i:ℝ)/(s.R i)^volumeExponent=v) ∧
       (∀ i : ℕ, (i:ℝ)+1≤v*(s.R i)^volumeExponent) := by
  let r (i : ℕ) := (((i:ℝ)+1)/v)^(1/volumeExponent)
  have rp (i : ℕ) : 0<r i := Real.rpow_pos_of_pos (div_pos (by positivity) hv) _
  have rLarge : Tendsto r atTop atTop := by
    have H : Tendsto (fun i : ℕ => ((i:ℝ)+1)/v) atTop atTop := by
      simpa only [div_eq_inv_mul] using ((tendsto_atTop_add_const_right _ (1:ℝ) tendsto_natCast_atTop_atTop).const_mul_atTop (inv_pos.mpr hv))
    exact (tendsto_rpow_atTop (one_div_pos.mpr volumeExponent_pos)).comp H
  have rvol (i : ℕ) : (r i)^volumeExponent=((i:ℝ)+1)/v := by
    unfold r
    rw [←Real.rpow_mul (by positivity)]
    rw [one_div_mul_eq_div,div_self volumeExponent_pos.ne',Real.rpow_one]
  let raw (i : ℕ) := 1/2+lam*(r i)^(-(3/4:ℝ))
  let p (i : ℕ) : Set.Icc (0:ℝ) 1 :=
    ⟨max 0 (min 1 (raw i)),le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  have rawlim : Tendsto raw atTop (𝓝 (1/2)) := by
    simpa only [raw,Function.comp_apply,mul_zero,add_zero] using
      ((tendsto_rpow_neg_atTop (show 0<(3/4:ℝ) by norm_num)).comp rLarge).const_mul lam |>.const_add (1/2)
  have hp : ∀ᶠ i in atTop, (p i:ℝ)=raw i := by
    filter_upwards [rawlim.eventually (lt_mem_nhds (show (0:ℝ)<1/2 by norm_num)),
      rawlim.eventually (gt_mem_nhds (show (1/2:ℝ)<1 by norm_num))] with i hl hh
    change max 0 (min 1 (raw i))=raw i
    rw [min_eq_right hh.le,max_eq_right hl.le]
  have hb : ∀ᶠ i in atTop, ((p i:ℝ)-1/2)*(r i)^(3/4:ℝ)=lam := by
    filter_upwards [hp] with i hi
    rw [hi]
    change (1/2+lam*(r i)^(-(3/4:ℝ))-1/2)*(r i)^(3/4:ℝ)=lam
    rw [add_sub_cancel_left,Real.rpow_neg (rp i).le,mul_assoc,inv_mul_cancel₀
      (Real.rpow_pos_of_pos (rp i) _).ne',mul_one]
  obtain ⟨l,lp,hl⟩ := Shape.scalar_lower_on_window llt (Λ:=|lam|+1) (u:=v) (v:=v)
    (by positivity) hv hv
  have eventuallyPositive : ∀ᶠ i in atTop, 0<fullVolumeMass (p i) (i+1) := by
    filter_upwards [rLarge.eventually hl,hb] with i hli hbi
    have bias : |(p i:ℝ)-1/2| * (r i)^(3/4:ℝ)≤|lam|+1 := by
      have H := congrArg abs hbi
      rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (rp i).le _)] at H
      linarith
    have size : v*(r i)^volumeExponent=((i+1:ℕ):ℝ) := by
      rw [rvol,Nat.cast_succ]; field_simp [hv.ne']
    have B := hli (p i) bias (i+1) size.le size.ge
    exact (mul_pos lp (Real.rpow_pos_of_pos (rp i) _)).trans_le B
  obtain ⟨N,hN⟩ := eventually_atTop.1 (eventuallyPositive.and hb)
  let shift (i : ℕ) := i+N
  have sh : Tendsto shift atTop atTop := tendsto_atTop.2 fun k =>
    (eventually_ge_atTop k).mono (fun i hi => hi.trans (Nat.le_add_right i N))
  have sb (i : ℕ) : ((p (shift i):ℝ)-1/2)*(r (shift i))^(3/4:ℝ)=lam := (hN _ (Nat.le_add_left N i)).2
  have ss (i : ℕ) : ((shift i+1:ℕ):ℝ)/(r (shift i))^volumeExponent=v := by
    rw [rvol,Nat.cast_succ]
    field_simp [hv.ne',show (shift i:ℝ)+1≠0 by positivity]
  let s : ShapeExactSequence lam v := ⟨r ∘ shift,p ∘ shift,fun i => shift i+1,fun i => rp _,rLarge.comp sh,
    tendsto_const_nhds.congr (fun i => (sb i).symm),tendsto_const_nhds.congr (fun i => (ss i).symm),
    fun i => (hN _ (Nat.le_add_left N i)).1⟩
  refine ⟨s,sb,ss,?_⟩
  intro i
  change (i:ℝ)+1≤v*(r (shift i))^volumeExponent
  rw [rvol]
  have R : v*((((shift i:ℕ):ℝ)+1)/v)=((shift i:ℕ):ℝ)+1 := by field_simp [hv.ne']
  rw [R]
  exact add_le_add_left (by exact_mod_cast Nat.le_add_right i N) _

theorem exists_shapeExactSequence (llt : Shape.ScalarLLT) (lam v : ℝ) (hv : 0<v) :
    Nonempty (ShapeExactSequence lam v) := ⟨(exists_shapeReferenceSequence llt lam v hv).choose⟩

#print axioms exists_shapeExactSequence
end KiwiLean.R404.Triangular
end
