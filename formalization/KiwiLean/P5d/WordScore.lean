import KiwiLean.P5d.RestartTail

/-! A common finite stopping interface. Letters may be individual
vectors or complete continuous paths on successive intervals. No
extension to an infinite iid sequence of path segments is required. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory
noncomputable section

variable {E Ω : Type} [MeasurableSpace E] [MeasurableSpace Ω]
    {F : ℕ → (ℕ → E) → ℕ} {X : Ω → ℕ → E} {μ : Measure Ω}
    {n k m : ℕ}

def shiftWord (k : ℕ) (x : ℕ → E) (i : ℕ) := x (k+i)

structure WordScore (F : ℕ → (ℕ → E) → ℕ) : Prop where
  start : ∀ x, F 0 x = 0
  mono : ∀ {i j}, i ≤ j → ∀ x, F i x ≤ F j x
  step : ∀ i x, F (i+1) x ≤ F i x + 1
  locality : ∀ {i : ℕ} {x y : ℕ → E}, (∀ j < i, x j = y j) → F i x = F i y
  split : ∀ i j x, F (i+j) x ≤ F i x + F j (shiftWord i x)
  measurable : ∀ i u, MeasurableSet {x | u ≤ F i x}

structure WordIID (X : Ω → ℕ → E) (μ : Measure Ω) (n : ℕ) : Prop where
  measurable : Measurable X
  independent : iIndepFun (fun i : Fin n ↦ fun ω ↦ X ω i.val) μ
  identical : ∀ i j : Fin n, IdentDistrib (fun ω ↦ X ω i.val) (fun ω ↦ X ω j.val) μ μ

def wordPrefix (F : ℕ → (ℕ → E) → ℕ) (X : Ω → ℕ → E) (i : ℕ) (ω : Ω) :=
  F i (X ω)

def wordSuffix (F : ℕ → (ℕ → E) → ℕ) (X : Ω → ℕ → E) (n i : ℕ) (ω : Ω) :=
  F (n-i) (shiftWord i (X ω))

private def offset (h : k+m ≤ n) (i : Fin m) : Fin n := ⟨k+i.val,by omega⟩

private theorem offset_injective (h : k+m ≤ n) : Function.Injective (offset h) := by
  intro i j hij
  exact Fin.ext (Nat.add_left_cancel (show k+i.val = k+j.val from congrArg (fun z : Fin n ↦ z.val) hij))

theorem WordIID.same_window (h : WordIID X μ n) (hk : k+m ≤ n) :
    IdentDistrib (fun ω (i : Fin m) ↦ X ω (k+i.val)) (fun ω (i : Fin m) ↦ X ω i.val) μ μ := by
  let left := offset hk
  let right := offset (show 0+m ≤ n by omega)
  have he (i : Fin m) : right i = (⟨i.val,by omega⟩ : Fin n) :=
    Fin.ext (Nat.zero_add _)
  have hi : Function.Injective (fun i : Fin m ↦ (⟨i.val,by omega⟩ : Fin n)) := by
    intro i j hij
    exact Fin.ext (congrArg (fun z : Fin n ↦ z.val) hij)
  exact IdentDistrib.pi (X := fun i : Fin m ↦ fun ω ↦ X ω (k+i.val))
    (Y := fun i : Fin m ↦ fun ω ↦ X ω i.val)
    (fun i ↦ by
      have hh := h.identical (left i) (right i)
      rw [he i] at hh
      exact hh)
    (h.independent.precomp (offset_injective hk)) (h.independent.precomp hi)

variable [Zero E]

def extendWord (x : Fin m → E) (j : ℕ) := if hj : j < m then x ⟨j,hj⟩ else 0

theorem extendWord_measurable (m : ℕ) : Measurable (extendWord (E := E) (m := m)) := by
  apply measurable_pi_iff.mpr
  intro j
  by_cases hj : j < m
  · simp only [extendWord,dite_eq_left hj]
    exact measurable_pi_apply _
  · simp only [extendWord,dite_eq_right hj]
    exact measurable_const

theorem WordScore.eval_window (h : WordScore F) (x : ℕ → E) (m : ℕ) :
    F m (extendWord (fun i : Fin m ↦ x i.val)) = F m x := by
  apply h.locality
  intro i hi
  simp only [extendWord,dite_eq_left hi]

theorem WordScore.prefix_measurable (h : WordScore F)
    (hx : ∀ i < m, Measurable (fun ω ↦ X ω i)) (u : ℕ) :
    MeasurableSet {ω | u ≤ F m (X ω)} := by
  let W (ω : Ω) (i : Fin m) := X ω i.val
  have hw : Measurable W := measurable_pi_iff.mpr (fun i ↦ hx i.val i.isLt)
  have he : (fun ω ↦ F m (X ω)) = fun ω ↦ F m (extendWord (W ω)) :=
    funext (fun ω ↦ (h.eval_window (X ω) m).symm)
  have hh : {ω | u ≤ F m (X ω)} = (extendWord ∘ W) ⁻¹' {x | u ≤ F m x} := by
    ext ω
    exact iff_of_eq (congrArg (u ≤ ·) (congrFun he ω))
  rw [hh]
  exact (h.measurable m u).preimage ((extendWord_measurable m).comp hw)

theorem WordScore.window_law (h : WordScore F) (hx : WordIID X μ n)
    (hk : k+m ≤ n) (u : ℕ) :
    μ.real {ω | u ≤ F m (shiftWord k (X ω))} =
      μ.real {ω | u ≤ F m (X ω)} := by
  have hd := hx.same_window hk
  have hh := (hd.comp (extendWord_measurable m)).measure_mem_eq (h.measurable m u)
  have he : (fun ω ↦ F m (extendWord (fun i : Fin m ↦ X ω (k+i.val)))) =
      fun ω ↦ F m (shiftWord k (X ω)) :=
    funext (fun ω ↦ h.eval_window (shiftWord k (X ω)) m)
  have hf : (fun ω ↦ F m (extendWord (fun i : Fin m ↦ X ω i.val))) =
      fun ω ↦ F m (X ω) := funext (fun ω ↦ h.eval_window (X ω) m)
  change μ {ω | u ≤ F m (extendWord (fun i : Fin m ↦ X ω (k+i.val)))} =
    μ {ω | u ≤ F m (extendWord (fun i : Fin m ↦ X ω i.val))} at hh
  simp_rw [fun ω ↦ congrFun he ω,fun ω ↦ congrFun hf ω] at hh
  exact congrArg ENNReal.toReal hh

theorem WordScore.cut_independent (h : WordScore F) (hx : WordIID X μ n)
    (hk : k ≤ n) (u v : ℕ) :
    IndepSet (firstHit (reaches (wordPrefix F X) u) k)
      (reaches (wordSuffix F X n) v k) μ := by
  let M (i : Fin n) := MeasurableSpace.comap (fun ω ↦ X ω i.val) inferInstance
  have hm (i : Fin n) : M i ≤ ‹MeasurableSpace Ω› :=
    ((measurable_pi_apply i.val).comp hx.measurable).comap_le
  have hd : Disjoint {i : Fin n | i.val < k} {i : Fin n | k ≤ i.val} :=
    Set.disjoint_left.mpr (fun i hi hj ↦ not_lt_of_ge (show k ≤ i.val from hj) hi)
  apply (indep_iSup_of_disjoint hm hx.independent.iIndep hd).indepSet_of_measurableSet
  · let _ : MeasurableSpace Ω := ⨆ i ∈ {r : Fin n | r.val < k}, M i
    apply firstHit_measurable
    intro j hj
    apply h.prefix_measurable (X := X) (m := j)
    intro l hl
    let i : Fin n := ⟨l,by omega⟩
    exact Measurable.of_comap_le
      (le_iSup₂_of_le i (show i ∈ {r : Fin n | r.val < k} from hl.trans_le hj) le_rfl)
  · let _ : MeasurableSpace Ω := ⨆ i ∈ {r : Fin n | k ≤ r.val}, M i
    apply h.prefix_measurable (X := fun ω ↦ shiftWord k (X ω)) (m := n-k)
    intro l hl
    let i : Fin n := ⟨k+l,by omega⟩
    exact Measurable.of_comap_le
      (le_iSup₂_of_le i (show i ∈ {r : Fin n | k ≤ r.val} from Nat.le_add_right k l) le_rfl)

theorem WordScore.restart (h : WordScore F) (hx : WordIID X μ n) :
    Restart μ n (wordPrefix F X) (wordSuffix F X n) where
  start ω := h.start (X ω)
  mono _ hi ω := h.mono hi (X ω)
  step i _ ω := h.step i (X ω)
  measurable i _ u := (h.measurable i u).preimage hx.measurable
  split i hi ω := by
    have hh := h.split i (n-i) (X ω)
    rw [Nat.add_sub_of_le hi] at hh
    exact hh
  fresh i hi v := by
    let _ : IsProbabilityMeasure μ := hx.independent.isProbabilityMeasure
    change μ.real {ω | v ≤ F (n-i) (shiftWord i (X ω))} ≤ μ.real {ω | v ≤ F n (X ω)}
    rw [h.window_law hx (Nat.add_sub_of_le hi).le]
    exact measureReal_mono (fun ω hω ↦ le_trans hω (h.mono (Nat.sub_le n i) (X ω)))
      (measure_ne_top μ _)
  independent _ hi := h.cut_independent hx hi

#print axioms WordScore.restart
end
end KiwiLean.P5d
