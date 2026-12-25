import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.SpecificLimits.Basic

/-! A moving cutoff can cross atoms in approximating laws. Only the
single level of the limiting law is required to have zero mass.
Open/closed outer sandwiches avoid any non-atomicity assumption on
the rest of the distribution. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.PartitionSmooth
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology

theorem weak_moving_Ici_probability {ι:Type*}{l:Filter ι}
    (μs:ι→ProbabilityMeasure ℝ)(μ:ProbabilityMeasure ℝ)
    (weak:Tendsto μs l (𝓝 μ))(q:ι→ℝ){t:ℝ}(pos:Tendsto q l (𝓝 t))
    (noatom:(μ:Measure ℝ) {t}=0):
    Tendsto (fun i=>(μs i:Measure ℝ) (Ici (q i))) l (𝓝 ((μ:Measure ℝ) (Ici t))) :=by
  let e:=fun n:ℕ=>1/((n:ℝ)+1)
  have ep(n:ℕ):0<e n:=by dsimp[e];positivity
  have E:Tendsto e atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have anti:Antitone e:=by
    intro i j h
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (Nat.add_le_add_right h 1)
  let a:=fun n=>t-e n
  let b:=fun n=>t+e n
  have A:Tendsto a atTop (𝓝 t):=by simpa only [a,sub_zero] using tendsto_const_nhds.sub E
  have B:Tendsto b atTop (𝓝 t):=by simpa only [b,add_zero] using tendsto_const_nhds.add E
  have monA:Monotone a:=fun i j h=>sub_le_sub_left (anti h) _
  have antiB:Antitone b:=fun i j h=>by dsimp[b];linarith only [anti h]
  have inter:(⋂n,Ici (a n))=Ici t:=by
    ext x;constructor
    · intro hx;by_contra hb
      have hxt:x<t:=lt_of_not_ge hb
      obtain ⟨n,hn⟩:=(A.eventually_const_lt hxt).exists
      exact (not_le_of_gt hn) (mem_iInter.mp hx n)
    · intro hx;apply mem_iInter.mpr;intro n
      exact (sub_le_self _ (ep n).le).trans hx
  have union:(⋃n,Ioi (b n))=Ioi t:=by
    ext x;constructor
    · intro hx;obtain ⟨n,hn⟩:=mem_iUnion.mp hx
      exact (lt_add_of_pos_right _ (ep n)).trans hn
    · intro hx;apply mem_iUnion.mpr
      exact (B.eventually_lt_const hx).exists
  have topLim:Tendsto (fun n=>(μ:Measure ℝ) (Ici (a n))) atTop (𝓝 ((μ:Measure ℝ) (Ici t))):=by
    rw [←inter]
    exact tendsto_measure_iInter_atTop (fun _=>measurableSet_Ici.nullMeasurableSet)
      (fun i j h=>Ici_subset_Ici.mpr (monA h)) ⟨0,measure_ne_top _ _⟩
  have lowLim:Tendsto (fun n=>(μ:Measure ℝ) (Ioi (b n))) atTop (𝓝 ((μ:Measure ℝ) (Ioi t))):=by
    rw [←union]
    exact tendsto_measure_iUnion_atTop (fun i j h=>Ioi_subset_Ioi (antiB h))
  have eq:(μ:Measure ℝ) (Ioi t)=(μ:Measure ℝ) (Ici t):=by
    have H:Ioi t∪{t}=Ici t:=by
      ext x
      simp only [mem_union,mem_Ioi,mem_singleton_iff,mem_Ici]
      constructor
      · rintro (h|h)
        · exact h.le
        · exact h.symm.le
      · intro h
        rcases lt_or_eq_of_le h with lt|eq
        · exact Or.inl lt
        · exact Or.inr eq.symm
    have E:Disjoint (Ioi t) ({t}:Set ℝ):=by simp
    rw [←H,measure_union E (measurableSet_singleton _),noatom,add_zero]
  rw [eq] at lowLim
  apply tendsto_of_le_liminf_of_limsup_le
  · have le_each(n:ℕ):(μ:Measure ℝ) (Ioi (b n))≤l.liminf (fun i=>(μs i:Measure ℝ) (Ici (q i))):=by
      have L:=ProbabilityMeasure.le_liminf_measure_open_of_tendsto weak (G_open:=isOpen_Ioi (a:=b n))
      apply L.trans
      apply liminf_le_liminf
      · filter_upwards [pos.eventually_lt_const (show t<b n by dsimp[b];linarith [ep n])] with i hi
        exact measure_mono (fun x hx=>hi.le.trans (show b n<x from hx).le)
      · exact isBounded_ge_of_bot
      · exact isCobounded_ge_of_top
    exact le_of_tendsto_of_tendsto lowLim tendsto_const_nhds (Eventually.of_forall le_each)
  · have le_each(n:ℕ):l.limsup (fun i=>(μs i:Measure ℝ) (Ici (q i)))≤(μ:Measure ℝ) (Ici (a n)):=by
      have L:=ProbabilityMeasure.limsup_measure_closed_le_of_tendsto weak (F_closed:=isClosed_Ici (a:=a n))
      apply le_trans _ L
      apply limsup_le_limsup
      · filter_upwards [pos.eventually_const_lt (show a n<t by dsimp[a];linarith [ep n])] with i hi
        exact measure_mono (Ici_subset_Ici.mpr hi.le)
      · exact isCobounded_le_of_bot
      · exact isBounded_le_of_top
    exact le_of_tendsto_of_tendsto tendsto_const_nhds topLim (Eventually.of_forall le_each)
  · exact isBounded_le_of_top
  · exact isBounded_ge_of_bot

theorem weak_moving_Ici_finite {ι:Type*}{l:Filter ι}
    (μs:ι→FiniteMeasure ℝ)(μ:FiniteMeasure ℝ)
    (weak:Tendsto μs l (𝓝 μ))(q:ι→ℝ){t:ℝ}(pos:Tendsto q l (𝓝 t))
    (noatom:(μ:Measure ℝ) {t}=0):
    Tendsto (fun i=>(μs i:Measure ℝ) (Ici (q i))) l (𝓝 ((μ:Measure ℝ) (Ici t))) :=by
  by_cases z:μ=0
  · subst μ
    have M:=weak.mass
    simp only [FiniteMeasure.zero_mass] at M
    have Z:=ENNReal.tendsto_coe.mpr M
    have H: Tendsto (fun i=>(μs i:Measure ℝ) univ) l (𝓝 0):=by
      simpa only [FiniteMeasure.ennreal_mass,ENNReal.coe_zero] using Z
    simp only [FiniteMeasure.toMeasure_zero,Measure.coe_zero,Pi.zero_apply]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H (fun _=>zero_le) (fun _=>measure_mono (subset_univ _))
  have N:=FiniteMeasure.tendsto_normalize_of_tendsto weak z
  have nn:(μ.normalize:Measure ℝ) {t}=0:=by
    rw [FiniteMeasure.toMeasure_normalize_eq_of_nonzero μ z,Measure.smul_apply,noatom,smul_zero]
  have V:=weak_moving_Ici_probability (fun i=>(μs i).normalize) μ.normalize N q pos nn
  have M:=ENNReal.tendsto_coe.mpr weak.mass
  have Z:=ENNReal.Tendsto.mul M (Or.inr (measure_ne_top (μ.normalize:Measure ℝ) _)) V (Or.inr ENNReal.coe_ne_top)
  have id (ρ:FiniteMeasure ℝ)(s:Set ℝ):(ρ:Measure ℝ) s=(ρ.mass:ℝ≥0∞)*(ρ.normalize:Measure ℝ) s:=by
    nth_rw 1 [ρ.self_eq_mass_smul_normalize]
    simp only [FiniteMeasure.toMeasure_smul,ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,Measure.smul_apply]
    rfl
  rw [←id μ] at Z
  exact Z.congr (fun i=>(id (μs i) _).symm)

#print axioms weak_moving_Ici_finite
end KiwiLean.R007.PartitionSmooth
