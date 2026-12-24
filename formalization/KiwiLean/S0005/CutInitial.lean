import KiwiLean.S0005.CutLaunch

/-! # Local cut events yield cut times accumulating at zero -/
noncomputable section
namespace KiwiLean.S0005.Cut
open MeasureTheory Real Set Filter Topology
set_option autoImplicit false

def divides (f : Curve) (t : ℝ) :=
  ∀ u ∈ Icc 0 t, ∀ v ∈ Icc t 1, f u = f v → u = t ∧ v = t

def InitialCuts (f : Curve) :=
  ∀ ε : ℝ, 0 < ε → ∃ t ∈ Ioo (0:ℝ) 1, t < ε ∧ divides f t

variable {Ω : Type*} {W : ℝ → Ω → ℂ} {s a t : ℝ}

theorem extend_cut {ω : Ω} (hs : s ∈ Ioc (0:ℝ) 1) (ap : 1 ≤ a)
    (ht : t ∈ Ioo (0:ℝ) 1) (z : W 0 ω = 0)
    (c : ContinuousOn (fun u => W u ω) (Icc (0:ℝ) 1))
    (near : ∀ u ∈ Icc 0 t, ‖history (segment W 0 s) 1 ω u‖ ≤ a)
    (cut : divides (history (segment W 0 s) 1 ω) t)
    (far : ω ∈ watch W (a^2*s) s 1) :
    divides (fun u => W u ω) (t*s) := by
  have sp := hs.1
  have ts : t*s < s := mul_lt_of_lt_one_left sp ht.2
  have eq (x : ℝ) (hx : x ∈ Icc 0 s) :
      W x ω = (√s:ℂ) * history (segment W 0 s) 1 ω (x/s) := by
    simpa only [z,sub_zero] using seg_value W ω sp hx
  intro u hu v hv same
  have du : u/s ∈ Icc 0 t :=
    ⟨div_nonneg hu.1 sp.le,(div_le_iff₀ sp).mpr hu.2⟩
  have eu := eq u ⟨hu.1,hu.2.trans ts.le⟩
  change W u ω = W v ω at same
  rcases le_total v s with h | h
  · have ev := eq v ⟨hu.1.trans (hu.2.trans hv.1),h⟩
    have dv : v/s ∈ Icc t 1 := ⟨(le_div_iff₀ sp).mpr hv.1,(div_le_one sp).mpr h⟩
    have g := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr sp).ne')
      (eu.symm.trans (same.trans ev))
    obtain ⟨x,y⟩ := cut _ du _ dv g
    exact ⟨(div_eq_iff sp.ne').mp x,(div_eq_iff sp.ne').mp y⟩
  have lo := (watch_iff sp.le le_rfl c).mp far v ⟨h,hv.2⟩
  rw [← same,eu,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),
    mul_pow,sq_sqrt sp.le] at lo
  have up := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (near _ du) 2) sp.le
  exfalso
  nlinarith only [lo,up,mul_pos (sq_pos_of_pos (zero_lt_one.trans_le ap)) sp]

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem LocalCut.initial (p : LocalCut μ W) (h : Brownian μ W) :
    ∀ᵐ ω ∂μ, InitialCuts (fun u => W u ω) := by
  obtain ⟨a,ap,A,m,q,b⟩ := p
  have d : 1 ≤ a^2 := by nlinarith
  have g := launch h ap m q (fun f ha c z => by
    obtain ⟨_,_,_,x,_⟩ := b f ha c z
    exact x)
  filter_upwards [h.start,h.continuous,g.recurrent h] with ω z c many
  intro ε ep
  obtain ⟨i,⟨⟨o,_⟩,far⟩,lt⟩ := (many.and_eventually
    ((instant_limit d).eventually (gt_mem_nhds ep))).exists
  have sp := instant_pos (a^2) i
  have hi := (instant_mem d i).2
  obtain ⟨t,ht,near,_,cut⟩ := b _ o (seg_cont c le_rfl sp.le hi) (seg_zero ..)
  have ts := mul_lt_of_lt_one_left sp ht.2
  exact ⟨_,⟨mul_pos ht.1 sp,ts.trans_le hi⟩,ts.trans lt,
    extend_cut ⟨sp,hi⟩ ap ht z c near cut far⟩

#print axioms LocalCut.initial
end KiwiLean.S0005.Cut
