import KiwiLean.P5e.RegularLineage

/-! Give each lineage its affine local time coordinate, keeping both
endpoints. Every node has a single common translation for its entire
path, independently of any selected points or graph. -/
namespace KiwiLean.P5e.Pieces
open KiwiLean.P5d
noncomputable section

variable {N d R : ℕ}

def lineageClock (u : ℕ → Fin N) (t : ↥unitInterval) : ℕ → ℝ
  | 0 => (t:ℝ)
  | j+1 => (N:ℝ)*lineageClock u t j - ((u j).val:ℝ)

theorem lineageClock_strict (hn : 0 < N) (u : ℕ → Fin N) (j : ℕ) :
    StrictMono (fun t ↦ lineageClock u t j) := by
  induction j with
  | zero => exact fun _ _ h ↦ h
  | succ j ih =>
    intro x y h
    change lineageClock u x (j+1) < lineageClock u y (j+1)
    rw [lineageClock,lineageClock]
    exact sub_lt_sub_right (mul_lt_mul_of_pos_left (ih h) (by positivity)) _

theorem node_succ (hn : 0 < N) (u : ℕ → Fin N) (f : WalkPath d) (j : ℕ) :
    node hn u f (j+1) = segment hn (u j) (node hn u f j) := by
  induction j generalizing f u with
  | zero => rfl
  | succ j ih =>
    rw [node,ih]
    rfl

theorem lineageClock_step (hn : 0 < N) (u : ℕ → Fin N) (t : ↥unitInterval) (j : ℕ)
    (ht : lineageClock u t (j+1) ∈ Set.Icc (0:ℝ) 1) :
    (blockTime hn (u j) ⟨lineageClock u t (j+1),ht⟩ : ℝ) = lineageClock u t j := by
  change (((u j).val:ℝ) + lineageClock u t (j+1))/N = _
  rw [lineageClock,div_eq_iff (by positivity)]
  ring

theorem normalized (A : VectorD d →L[ℝ] Plane) (hn : 0 < R^2)
    (u : ℕ → Fin (R^2)) (f : WalkPath d) (j : ℕ) :
    ∃ z : Plane, ∀ t : ↥unitInterval, lineageClock u t j ∈ Set.Icc (0:ℝ) 1 →
      project A (node hn u f j) (lineageClock u t j) = z + (R:ℝ)^j • A (f t) := by
  induction j with
  | zero =>
    refine ⟨0,fun t _ ↦ ?_⟩
    rw [lineageClock,node,point_eq,pow_zero,one_smul,zero_add]
  | succ j ih =>
    obtain ⟨z,hz⟩ := ih
    let g := node hn u f j
    let a := A (g (blockTime hn (u j) 0))
    refine ⟨(R:ℝ) • (z-a),fun t ht ↦ ?_⟩
    let v : ↥unitInterval := ⟨lineageClock u t (j+1),ht⟩
    let w := blockTime hn (u j) v
    have hw : (w:ℝ) = lineageClock u t j := lineageClock_step hn u t j ht
    have hm : lineageClock u t j ∈ Set.Icc (0:ℝ) 1 := by rw [← hw]; exact w.property
    have he := hz t hm
    rw [← hw,point_eq] at he
    change A (g w) = _ at he
    rw [node_succ]
    change project A (segment hn (u j) g) (v:ℝ) = _
    rw [point_eq]
    change A (Real.sqrt ((R^2:ℕ):ℝ) • (g w - g (blockTime hn (u j) 0))) = _
    rw [map_smul,map_sub,Nat.cast_pow,Real.sqrt_sq (Nat.cast_nonneg _),he]
    change (R:ℝ) • (z + (R:ℝ)^j • A (f t) - a) = _
    rw [pow_succ',← smul_smul,← smul_add]
    congr 1
    abel

#print axioms normalized
end
end KiwiLean.P5e.Pieces