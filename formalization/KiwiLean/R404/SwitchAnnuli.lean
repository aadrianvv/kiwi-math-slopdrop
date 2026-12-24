import KiwiLean.R404.Dec23CriticalPaperLimits
import KiwiLean.R404.Dec23AnnularBothGates

/-! Scale propagation for the actual balanced four-arm and asymmetric
six-arm events. One fixed aspect ratio per event suffices. Successive
shells are separated by a gap, so their probabilities multiply exactly. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Switch
open Set Filter MeasureTheory KiwiLean.R398.Arm Pivotal ArmMenger
open scoped Classical Topology

def AnnularTest (k : ℕ) (e : ℝ) : Prop :=
  ∃ L : ℕ, 2 ≤ L ∧ ∀ᶠ s : ℕ in atTop,
    phaseCost critical k 0 s (L*s) ≤ (2*(L:ℝ))^(-e)

structure AnnularTests : Prop where
  four : AnnularTest 2 (9/8)
  six : AnnularTest 4 (33/16)

theorem shift_price (k : ℕ) (z : Site) (s t : ℕ) :
    phaseCost critical k z s t ≤ phaseCost critical k 0 s t := by
  have sub : phaseEvent k z s t ⊆ shiftConfig z ⁻¹' phaseEvent k 0 s t := by
    rintro ω ⟨A⟩
    let V := fun i => {x | z+x ∈ A.region i}
    have move (x : Site) : latticeDist 0 (-z+x) = latticeDist z x := by
      rw [latticeDist,latticeDist,sub_zero,sub_eq_add_neg,add_comm (-z)]
    have eq (x : Site) : latticeDist 0 x = latticeDist z (z+x) := by simp [latticeDist]
    refine ⟨⟨V,fun i => -z+A.source i,fun i => -z+A.target i,?_,?_,?_,?_,?_⟩⟩
    · exact fun _ _ ne => disjoint_left.mpr fun _ h h' => disjoint_left.mp (A.disjoint ne) h h'
    · intro i x hx
      obtain ⟨⟨col,out⟩,inside⟩ := A.colored i hx
      refine ⟨⟨?_,fun h => out (((eq x).symm.trans_le h))⟩,(eq x).trans_le inside⟩
      cases i <;> exact col
    · exact fun i => (move _).trans_le (A.starts i)
    · exact fun i => (move _).trans (A.ends i)
    intro i
    apply (A.walk i).add_left (-z)
    intro x hx
    change z+(-z+x) ∈ A.region i
    simpa only [add_neg_cancel_left] using hx
  have rd : ReadsColors (boxAround 0 t ∩ (boxAround 0 (s-1))ᶜ) (phaseEvent k 0 s t) :=
    fun {_ _} h => shell_reads _ _ _ _ _ _ (fun _ hx => h hx)
  exact (measureReal_mono sub).trans_eq (PhysicalArm.prob_preimage critical z
    (rd.measurableSet ((finite_boxAround 0 t).subset inter_subset_left)))

theorem shrink_inner {k s u t : ℕ} (su : s < u) (ut : u ≤ t) :
    phaseEvent k 0 s t ⊆ phaseEvent k 0 u t := by
  rintro ω ⟨A⟩
  let Q := recut A su ut
  refine ⟨{ Q with colored := ?_ }⟩
  intro i x hx
  obtain ⟨⟨⟨col,_⟩,out⟩,inside⟩ := Q.colored i hx
  exact ⟨⟨col,out⟩,inside⟩

private theorem product {k s u v t : ℕ} (su : s ≤ u) (gap : u < v) (vt : v ≤ t) :
    phaseCost critical k 0 s t ≤ phaseCost critical k 0 s u * phaseCost critical k 0 v t := by
  rw [← separate_shells critical 0 gap]
  refine measureReal_mono ?_
  intro ω h
  obtain ⟨A⟩ := h
  exact ⟨⟨clip_outer_bundle A su (gap.trans_le vt)⟩,shrink_inner (su.trans_lt gap) vt ⟨A⟩⟩

private theorem easy {e : ℝ} (ep : 0 ≤ e) {k s t d : ℕ} (tp : 0 < t) (fit : t ≤ d*s) :
    phaseCost critical k 0 s t ≤ (d:ℝ)^e * ((s:ℝ)/t)^e := by
  apply (show phaseCost critical k 0 s t ≤ 1 from measureReal_le_one).trans
  rw [← Real.mul_rpow (by positivity) (by positivity),← mul_div_assoc]
  exact Real.one_le_rpow ((one_le_div (by positivity)).mpr (by exact_mod_cast fit)) ep

theorem AnnularTest.power {k : ℕ} {e : ℝ} (test : AnnularTest k e) (ep : 0 ≤ e) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ z : Site, ∀ s t : ℕ, 1 ≤ s → s ≤ t →
      phaseCost critical k z s t ≤ K*((s:ℝ)/t)^e := by
  obtain ⟨L,lp,trial⟩ := test
  obtain ⟨S,fromS⟩ := eventually_atTop.mp (trial.and (eventually_ge_atTop 1))
  have sp := (fromS S le_rfl).2
  let d := 2*L
  have dp : 1 ≤ d := by dsimp [d]; omega
  have pos : 0 < (d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have late (t : ℕ) (m : ℕ) (s : ℕ) (ss : S ≤ s) (st : s ≤ t) (small : t-s ≤ m) :
      phaseCost critical k 0 s t ≤ (d:ℝ)^e * ((s:ℝ)/t)^e := by
    induction m generalizing s with
    | zero => exact easy ep (by omega) ((show t ≤ s by omega).trans (Nat.le_mul_of_pos_left _ dp))
    | succ m ih =>
      by_cases fit : t ≤ d*s
      · exact easy ep (by omega) fit
      have ls : s ≤ L*s := Nat.le_mul_of_pos_left _ (by omega)
      have wide : L*s < d*s := by rw [show d = 2*L from rfl,mul_assoc]; omega
      have sub := ih (d*s) (by omega) (by omega) (by omega)
      have step : phaseCost critical k 0 s (L*s) ≤ (d:ℝ)^(-e) := by
        simpa only [d,Nat.cast_mul,Nat.cast_ofNat] using (fromS s ss).1
      apply (product ls wide (show d*s ≤ t by omega)).trans
      apply (mul_le_mul step sub (show 0 ≤ phaseCost critical k 0 (d*s) t from measureReal_nonneg)
        (by positivity)).trans_eq
      rw [Nat.cast_mul d s,mul_div_assoc,Real.mul_rpow pos.le (by positivity),Real.rpow_neg pos.le]
      field_simp
  have ds : 1 ≤ d*S := one_le_mul_of_one_le_of_one_le dp sp
  refine ⟨((d*S:ℕ):ℝ)^e,Real.one_le_rpow (by exact_mod_cast ds) ep,?_⟩
  intro z s t hp st
  apply (shift_price k z s t).trans
  by_cases small : t ≤ d*S*s
  · exact easy ep (by omega) small
  have grow : s ≤ S*s := Nat.le_mul_of_pos_left _ sp
  have fit : S*s ≤ t := (Nat.le_mul_of_pos_left _ dp).trans (by rw [←mul_assoc]; omega)
  have move : phaseCost critical k 0 s t ≤ phaseCost critical k 0 (S*s) t := by
    rcases grow.eq_or_lt with eq|lt
    · exact le_of_eq (congrArg (fun r => phaseCost critical k 0 r t) eq)
    exact measureReal_mono (shrink_inner lt fit)
  apply (move.trans (late t t _ (Nat.le_mul_of_pos_right _ hp) fit (Nat.sub_le ..))).trans_eq
  rw [Nat.cast_mul S s,Nat.cast_mul d S,mul_div_assoc,Real.mul_rpow (Nat.cast_nonneg S) (by positivity),
    Real.mul_rpow pos.le (Nat.cast_nonneg S),mul_assoc]

#print axioms shift_price
#print axioms AnnularTest.power
end KiwiLean.R404.Triangular.Switch
