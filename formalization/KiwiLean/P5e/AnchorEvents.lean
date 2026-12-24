import KiwiLean.P5e.AnchorBasic
import KiwiLean.P5e.RestartPieces

/-! The enlarged special event is a property of the stopped piece,
not of the path after its exit. A compact projection is used again:
one does not need to choose the inserted times measurably. -/
namespace KiwiLean.P5e.Bonus
open MeasureTheory Restart Set
open scoped NNReal ENNReal
noncomputable section

def vertical (L : ℝ) : Set Stopped := {p | L ≤ p.2 p.1 1}

def Embedded (H L : ℝ) : Set Stopped :=
  {p | ∃ (n : ℕ) (u : ℕ → ℝ≥0),
    4*H ≤ (n:ℝ) ∧ Ladder p.2 n u ∧ u n ≤ p.1 ∧
    0 ≤ p.2 (u 0) 0 ∧ 1-L ≤ p.2 (u 0) 1 ∧
    ∀ c, p.2 (u n) c + 1 ≤ p.2 p.1 c}

theorem vertical_meas (L : ℝ) : MeasurableSet (vertical L) :=
  (isClosed_le continuous_const
    (show Continuous (fun p : Stopped ↦ p.2 p.1 1) by fun_prop)).measurableSet

private abbrev Box (m : ℕ) := ℕ → Icc (0:ℝ≥0) (m:ℝ≥0)

private def Fits (L : ℝ) (n m : ℕ) (z : Stopped × Box m) : Prop :=
  Ladder z.1.2 n (fun i ↦ z.2 i) ∧ (z.2 n : ℝ≥0) ≤ z.1.1 ∧
  0 ≤ z.1.2 (z.2 0) 0 ∧ 1-L ≤ z.1.2 (z.2 0) 1 ∧
  ∀ c, z.1.2 (z.2 n) c + 1 ≤ z.1.2 z.1.1 c

private theorem closed_and {X : Type*} [TopologicalSpace X] {P Q : X → Prop}
    (h : IsClosed {x | P x}) (g : IsClosed {x | Q x}) :
    IsClosed {x | P x ∧ Q x} := h.inter g

private theorem closed_every {X : Type*} [TopologicalSpace X] {I : Sort*}
    {P : X → I → Prop} (h : ∀ i, IsClosed {x | P x i}) :
    IsClosed {x | ∀ i, P x i} := by
  rw [show {x | ∀ i, P x i} = ⋂ i, {x | P x i} by ext; simp]
  exact isClosed_iInter h

private theorem fits_closed (L : ℝ) (n m : ℕ) :
    IsClosed {z : Stopped × Box m | Fits L n m z} := by
  let X := Stopped × Box m
  have ht (i : ℕ) : Continuous (fun z : X ↦ (z.2 i:ℝ≥0)) :=
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
  have he (i : ℕ) (r : Fin 2) : Continuous (fun z : X ↦ z.1.2 (z.2 i) r) :=
    (continuous_apply r).comp (continuous_fst.snd.eval (ht i))
  have hf (r : Fin 2) : Continuous (fun z : X ↦ z.1.2 z.1.1 r) :=
    (continuous_apply r).comp (continuous_fst.snd.eval continuous_fst.fst)
  unfold Fits Ladder
  refine closed_and (closed_and ?_ ?_) (closed_and ?_ (closed_and ?_ (closed_and ?_ ?_)))
  · exact closed_every fun i ↦ closed_every fun _ ↦ isClosed_le (ht i) (ht (i+1))
  · exact closed_every fun i ↦ closed_every fun _ ↦ closed_every fun c ↦
      isClosed_le ((he i c).add continuous_const) (he (i+1) c)
  · exact isClosed_le (ht n) continuous_fst.fst
  · exact isClosed_le continuous_const (he 0 0)
  · exact isClosed_le continuous_const (he 0 1)
  exact closed_every fun c ↦ isClosed_le ((he n c).add continuous_const) (hf c)

theorem embedded_meas (H L : ℝ) : MeasurableSet (Embedded H L) := by
  have he : Embedded H L = ⋃ (n : ℕ) (_ : 4*H ≤ (n:ℝ)) (m : ℕ),
      Prod.fst '' {z : Stopped × Box m | Fits L n m z} := by
    ext p
    constructor
    · rintro ⟨n,u,hn,hu,ht,h₀,h₁,h₂⟩
      obtain ⟨m,hm⟩ := exists_nat_gt (u n)
      let w : Box m := fun i ↦ ⟨u (min i n),zero_le,
        (hu.mono (min_le_right i n) le_rfl).trans hm.le⟩
      have hw (i : ℕ) (hi : i ≤ n) : (w i:ℝ≥0) = u i := by simp [w,min_eq_left hi]
      refine mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨hn,mem_iUnion.mpr ⟨m,(p,w),?_,rfl⟩⟩⟩
      change Ladder p.2 n (fun i ↦ (w i:ℝ≥0)) ∧ (w n:ℝ≥0) ≤ p.1 ∧
        0 ≤ p.2 (w 0) 0 ∧ 1-L ≤ p.2 (w 0) 1 ∧ ∀ c, p.2 (w n) c + 1 ≤ p.2 p.1 c
      rw [hw 0 (Nat.zero_le _),hw n le_rfl]
      refine ⟨⟨?_,?_⟩,ht,h₀,h₁,h₂⟩
      · intro i hi
        change (w i:ℝ≥0) ≤ w (i+1)
        rw [hw i hi.le, hw (i+1) hi]
        exact hu.1 i hi
      intro i hi c
      change p.2 (w i) c + 1 ≤ p.2 (w (i+1)) c
      rw [hw i hi.le,hw (i+1) hi]
      exact hu.2 i hi c
    intro hp
    obtain ⟨n,h⟩ := mem_iUnion.mp hp
    obtain ⟨hn,h⟩ := mem_iUnion.mp h
    obtain ⟨m,h⟩ := mem_iUnion.mp h
    obtain ⟨⟨q,w⟩,hw,rfl⟩ := h
    exact ⟨n,fun i ↦ (w i:ℝ≥0),hn,hw⟩
  rw [he]
  exact MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iUnion fun m ↦
      (isClosedMap_fst_of_compactSpace _ (fits_closed L n m)).measurableSet

#print axioms embedded_meas
end
end KiwiLean.P5e.Bonus