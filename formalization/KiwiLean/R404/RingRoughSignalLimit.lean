import KiwiLean.R404.RingRoughSignalLaw

/-! No limiting law on the whole tape is required. Each scalar
prefix probability has a limit, so eventually the common uniform draw
falls on the same side of each of the finitely many relevant ends. -/
noncomputable section
namespace KiwiLean.R404.GPSRoom.Signals
open Set MeasureTheory Filter
open scoped Classical Topology

variable {ν : ℕ → Measure Tape}

def PrefixLimits (ν : ℕ → Measure Tape) : Prop :=
  ∀ n u, ∃ l : ℝ, Tendsto (fun k => (ν k).real (word n u)) atTop (𝓝 l)

theorem PrefixLimits.left (lim : PrefixLimits ν) (n : ℕ) (u : Tape) :
    ∃ l : ℝ, Tendsto (fun k => lower (ν k) n u) atTop (𝓝 l) := by
  induction n with
  | zero => exact ⟨0,tendsto_const_nhds⟩
  | succ n ih =>
    obtain ⟨l,prev⟩ := ih
    obtain ⟨r,next⟩ := lim (n+1) (Function.update u n false)
    cases e : u n
    · simpa only [lower,e,Bool.false_eq_true,ite_false,add_zero] using
        (show ∃ a : ℝ, Tendsto (fun k => lower (ν k) n u) atTop (𝓝 a) from ⟨l,prev⟩)
    exact ⟨l+r,by simpa only [lower,e,ite_true,first_eq] using prev.add next⟩

theorem limit_bit {f : ℕ → ℝ} {a : ℝ} (h : Tendsto f atTop (𝓝 a)) :
    ∀ᵐ x ∂uniform, ∀ᶠ p : ℕ × ℕ in atTop, (f p.1 ≤ x ↔ f p.2 ≤ x) := by
  have off : ∀ᵐ x ∂uniform, x ≠ a := by
    apply ae_restrict_of_ae
    simp [ae_iff]
  filter_upwards [off] with x ne
  rcases ne.lt_or_gt with lo | hi
  · have far := h.eventually_const_lt lo
    filter_upwards [KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.left_mesh.eventually far,KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.right_mesh.eventually far]
      with p l r
    exact iff_of_false l.not_ge r.not_ge
  have far := h.eventually_lt_const hi
  filter_upwards [KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.left_mesh.eventually far,KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.right_mesh.eventually far]
    with p l r
  exact iff_of_true l.le r.le

variable [∀ k, IsProbabilityMeasure (ν k)]

theorem PrefixLimits.steady_word (lim : PrefixLimits ν) (n : ℕ) (u : Tape) :
    ∀ᵐ x ∂uniform, ∀ᶠ p : ℕ × ℕ in atTop,
      (sample (ν p.1) x ∈ word n u ↔ sample (ν p.2) x ∈ word n u) := by
  obtain ⟨_,l⟩ := lim.left n u
  obtain ⟨_,r⟩ := lim n u
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ico (a:=(0:ℝ)) (b:=1)),
    limit_bit l,limit_bit (l.add r)] with x inside a b
  filter_upwards [a,b] with p lo hi
  have eq (k) : sample (ν k) x ∈ word n u ↔ x ∈ bucket (ν k) n u := by
    rw [← sample_word,mem_inter_iff,and_iff_left inside]
    rfl
  rw [eq,eq]
  exact and_congr lo (by simpa only [not_le] using not_congr hi)

#print axioms PrefixLimits.steady_word
end KiwiLean.R404.GPSRoom.Signals
