import KiwiLean.R406.Harnack

/-! The largest possible multiplicative change over a fixed displacement
is approached simultaneously at every translate of a maximizing sequence.
In particular its logarithm is homogeneous for integer dilations. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set MeasureTheory Real Filter
open scoped ENNReal Topology ComplexConjugate

structure Profile (k F : ℝ → ℝ) : Prop where
  kernel : PhaseKernel k
  law : Reproduced k F
  pos : ∀ x, 0 < F x
  mono : Monotone F

def ratio (F : ℝ → ℝ) (u s : ℝ) := F (s + u) / F s

def peak (F : ℝ → ℝ) (u : ℝ) := sSup (range (ratio F u))

namespace Profile
variable {k F : ℝ → ℝ} (p : Profile k F)
include p

lemma ratio_pos (u s : ℝ) : 0 < ratio F u s := div_pos (p.pos _) (p.pos _)

lemma ratio_bdd (u : ℝ) : BddAbove (range (ratio F u)) := by
  obtain ⟨C, -, b⟩ := p.kernel.shift u
  refine ⟨C, ?_⟩
  rintro _ ⟨s,rfl⟩
  exact (div_le_iff₀ (p.pos s)).mpr (p.law.translate (fun t => (p.pos t).le) b s)

lemma ratio_le (u s : ℝ) : ratio F u s ≤ peak F u :=
  le_csSup (p.ratio_bdd u) (mem_range_self s)

lemma peak_pos (u : ℝ) : 0 < peak F u :=
  (p.ratio_pos u 0).trans_le (p.ratio_le u 0)

lemma peak_mono : Monotone (peak F) := by
  intro u v uv
  apply csSup_le (range_nonempty _)
  rintro _ ⟨s,rfl⟩
  exact (div_le_div_of_nonneg_right (p.mono (add_le_add_right uv s))
    (p.pos s).le).trans (p.ratio_le v s)

lemma ratio_seq (u : ℝ) :
    ∃ s : ℕ → ℝ, Tendsto (fun n => ratio F u (s n)) atTop (𝓝 (peak F u)) := by
  obtain ⟨v,-,hv,ev⟩ := exists_seq_tendsto_sSup (range_nonempty _) (p.ratio_bdd u)
  choose s hs using ev
  exact ⟨s,by simpa only [peak,hs] using hv⟩

lemma ratio_sub (u s : ℝ) :
    0 ≤ peak F u * F s - F (s + u) :=
  sub_nonneg.mpr ((div_le_iff₀ (p.pos s)).mp (p.ratio_le u s))

lemma ratio_translate {u : ℝ} {s : ℕ → ℝ}
    (hs : Tendsto (fun n => ratio F u (s n)) atTop (𝓝 (peak F u))) (x : ℝ) :
    Tendsto (fun n => ratio F u (s n + x)) atTop (𝓝 (peak F u)) := by
  obtain ⟨C, cp, b⟩ := p.kernel.shift x
  obtain ⟨D, -, d⟩ := p.kernel.shift (-x)
  have bd (t : ℝ) : peak F u - ratio F u (t+x) ≤
      C * D * (peak F u - ratio F u t) := by
    have H := (p.law.difference (peak F u) u).translate (p.ratio_sub u) b t
    have T := p.law.translate (fun z => (p.pos z).le) d (t+x)
    rw [add_neg_cancel_right] at T
    have L := mul_le_mul_of_nonneg_right H (p.pos t).le
    have U := mul_le_mul_of_nonneg_left T (mul_nonneg cp.le (p.ratio_sub u t))
    unfold ratio
    have tt := p.pos t
    have tx := p.pos (t+x)
    field_simp
    linarith
  have H := (tendsto_const_nhds (x := peak F u)).sub
    ((tendsto_const_nhds (x := C * D)).mul (tendsto_const_nhds.sub hs :
      Tendsto (fun n => peak F u - ratio F u (s n)) _ _))
  simp only [sub_self,mul_zero,sub_zero] at H
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le H tendsto_const_nhds
    (fun n => sub_le_comm.mp (bd (s n))) (fun n => p.ratio_le _ _)

lemma ratio_add (x y t : ℝ) :
    ratio F (x+y) t = ratio F x t * ratio F y (t+x) := by
  unfold ratio
  rw [←add_assoc]
  have tt := p.pos t
  have tx := p.pos (t+x)
  field_simp

lemma ratio_nat {u : ℝ} {s : ℕ → ℝ}
    (hs : Tendsto (fun n => ratio F u (s n)) atTop (𝓝 (peak F u))) (m : ℕ) :
    Tendsto (fun n => ratio F (m*u) (s n)) atTop (𝓝 (peak F u ^ m)) := by
  induction m with
  | zero =>
    simp [ratio,(p.pos _).ne']
  | succ m ih =>
    simp only [Nat.cast_succ,add_mul,one_mul,p.ratio_add,pow_succ]
    exact ih.mul (p.ratio_translate hs _)

lemma peak_nat (u : ℝ) (m : ℕ) : peak F (m*u) = peak F u ^ m := by
  obtain ⟨s,hs⟩ := p.ratio_seq u
  refine le_antisymm ?_ (le_of_tendsto (p.ratio_nat hs m) (Eventually.of_forall
    fun n => p.ratio_le _ _))
  apply csSup_le (range_nonempty _)
  rintro _ ⟨t,rfl⟩
  induction m with
  | zero => simp [ratio,(p.pos _).ne']
  | succ m ih =>
    simp only [Nat.cast_succ,add_mul,one_mul,p.ratio_add,pow_succ]
    exact mul_le_mul ih (p.ratio_le _ _) (p.ratio_pos _ _).le
      (pow_nonneg (p.peak_pos _).le _)

end Profile
end KiwiLean.R406
