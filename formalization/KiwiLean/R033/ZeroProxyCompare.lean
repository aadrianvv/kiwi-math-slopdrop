import KiwiLean.R033.ZeroInitialPrice
import KiwiLean.R033.ZeroShellPrice

/-! A zero-wall pass implies the two compact decisions whenever the
cut heights are small. Conversely the decisions under the soft wall
force the whole path below the low cap. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM

theorem zero_proxy_compare (F : FBM.{0} (1/2)) {h k : ℕ} (size : firstDyadSite k ≤ h)
    {D J δ L η : ℝ} (dp : 0 < D) (loc : log 2+J ≤ cutClock k)
    (gap : D * exp (-2*(cutClock k-(log 2+J))) ≤ δ/2)
    (lp : 0 ≤ L) (hp : 0 < η) (bp : 0 < δ) (decay : L*exp (-η*J) ≤ δ) :
    let E := zeroProxy F h J (zeroInitial F k J (δ/2))
    let B := zeroCutBad F h k D
    symmetricFourEvent F h 0 η ⊆ E ∪ B ∧
    symmetricFourEvent F h L η ∩ E ⊆ zeroShellCap F h L η δ ∪ B := by
  intro E B
  let c := log ((h:ℝ)+2)
  let f := fun t => L * exp (-η * min (t-log 2) (c-t))
  let g := fun t => min δ (f t)
  let S := escapeWindow h
  let A := physicalSignedEvent F h S f f
  let P := physicalSignedEvent F h S g g
  let Z := physicalSignedEvent F h S (fun _ => 0) (fun _ => 0)
  let T := zeroInitial F k J (δ/2) ∩ zeroTerminalPair F h J
  let R := fun z => ∀ sg, initialHeight F h k sg z ≤ D
  have wide : log 2+J ≤ c := by
    refine loc.trans (Real.log_le_log (actualStart_pos k) ?_)
    rw [actualStart_eq]
    exact add_le_add_left (by exact_mod_cast size) 2
  have low (z : DyadicWorld F) (rz : R z) (hz : z ∈ Z) : z ∈ T := by
    have read := (physicalSignedEvent_read F h S (fun _ => 0) z).mp hz
    constructor
    · apply (physicalSignedEvent_read ..).mpr
      intro sg t ht
      have u := (abs_le.mp (zeroInitial_error F size dp loc gap (rz sg) ht.2)).1
      have q := read sg t ⟨ht.1,ht.2.trans wide⟩
      change wallRead F (firstDyadSite k) sg z t ≤ δ/2
      linarith only [u,q]
    rw [zeroTerminalPair_read]
    intro sg t ht
    exact read sg t ⟨by unfold c at wide; linarith only [wide,ht.1],ht.2⟩
  have high (z : DyadicWorld F) (rz : R z) (hz : z ∈ A) (ez : z ∈ T) : z ∈ P := by
    apply (physicalSignedEvent_read ..).mpr
    intro sg t ht
    have read := (physicalSignedEvent_read F h S f z).mp hz sg t ht
    refine le_min ?_ read
    rcases le_total t (log 2+J) with left|a
    · have u := (abs_le.mp (zeroInitial_error F size dp loc gap (rz sg) left)).2
      have q := (physicalSignedEvent_read F (firstDyadSite k) (Icc (log 2) (log 2+J))
        (fun _ => δ/2) z).mp ez.1 sg t ⟨ht.1,left⟩
      linarith only [u,q]
    rcases le_total (c-J) t with right|b
    · exact ((zeroTerminalPair_read F h J z).mp ez.2 sg t ⟨right,ht.2⟩).trans bp.le
    have far : J ≤ min (t-log 2) (c-t) := le_min (by linarith only [a]) (by linarith only [b])
    exact read.trans ((mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left far (neg_nonpos.mpr hp.le))) lp).trans decay)
  have both (z : Fin 3 → DyadicWorld F) (hb : z ∉ B) : R (z 0) ∧ R (z 1) :=
    ⟨fun sg => le_of_not_ge (fun e => hb (Or.inl ⟨sg,e⟩)),
      fun sg => le_of_not_ge (fun e => hb (Or.inr ⟨sg,e⟩))⟩
  have eq : symmetricFourEvent F h 0 η = endsEvent Z Z := by
    simp only [symmetricFourEvent,zero_mul,physical_wall_ends,Z,S,escapeWindow]
  rw [eq,symmetricFourEvent,physical_wall_ends,zeroShellCap,physical_wall_ends]
  constructor
  · intro z hz
    by_cases b : z ∈ B
    · exact Or.inr b
    exact Or.inl ⟨low _ (both z b).1 hz.1,low _ (both z b).2 hz.2⟩
  rintro z ⟨hz,ez⟩
  by_cases b : z ∈ B
  · exact Or.inr b
  exact Or.inl ⟨high _ (both z b).1 hz.1 ez.1,high _ (both z b).2 hz.2 ez.2⟩

#print axioms zero_proxy_compare
end KiwiLean.R033
