import KiwiLean.P5d.FrameHolder
import KiwiLean.P5d.ScaleGrowth

/-! A single pathwise compact restriction, starting after any
finite number of failed stages. It works simultaneously for every
positive exponent below γ. -/
namespace KiwiLean.P5d.Tree
open Filter Real
open scoped ENNReal NNReal
noncomputable section

variable {d : ℕ} {f : WalkPath d} {K : ℕ → ℕ} {γ : ℝ}

theorem tower_of_splits (hK : ∀ i, 0 < K i)
    (h : ∀ᶠ i in atTop, Split f (mesh i) (stages i) (K i)) :
    ∃ L, Nonempty (Tower f (fun n ↦ mesh (L+n)) (capacity K L)) := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp h
  let A (n : ℕ) := Frame f (mesh (L+n)) (capacity K L n)
  have he (n : ℕ) (a : A n) : ∃ b : A (n+1), b.rect ⊆ a.rect := by
    unfold A
    rw [Nat.add_succ,mesh_step,capacity]
    exact a.refine (stages_pos _) (hK _) (hL _ (Nat.le_add_right _ _))
  choose step hs using he
  let z : A 0 := base f (mesh_pos (L+0))
  let level : ∀ n, A n := Nat.rec z step
  exact ⟨L,⟨level,fun n ↦ hs n (level n),fun _ ↦ mesh_pos _,capacity_pos hK L⟩⟩

theorem Tower.lower {L : ℕ} (A : Tower f (fun n ↦ mesh (L+n)) (capacity K L))
    (hK : ∀ i, 0 < K i) (hg : Growth K γ) : ENNReal.ofReal γ ≤ dimH A.times := by
  by_contra! hlt
  obtain ⟨r,hr,hr'⟩ := exists_between hlt
  have hn : r ≠ ⊤ := ne_of_lt (hr'.trans_le le_top)
  let b := r.toNNReal
  have he : (b:ℝ≥0∞) = r := ENNReal.coe_toNNReal hn
  rw [← he] at hr hr'
  have hb : 0 < b := ENNReal.coe_pos.mp (bot_le.trans_lt hr)
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hbg : (b:ℝ) < γ := by
    by_contra! hh
    exact hr'.not_ge (by simpa using ENNReal.ofReal_le_ofReal hh)
  have hγ := hb'.trans hbg
  exact hr.not_ge (A.dimension (mesh_top L) (hg.capacity_top hK hγ L) hb
    (hg.cost hK L hb' hbg))

theorem compact_of_splits (hK : ∀ i, 0 < K i) (hg : Growth K γ)
    (h : ∀ᶠ i in atTop, Split f (mesh i) (stages i) (K i)) :
    ∃ S : Set (↥unitInterval), IsCompact S ∧ S.Nonempty ∧
      (∀ x ∈ S, ∀ y ∈ S, x < y → StrictStep (f x) (f y)) ∧ ENNReal.ofReal γ ≤ dimH S := by
  obtain ⟨L,⟨A⟩⟩ := tower_of_splits hK h
  obtain ⟨x,hx⟩ := A.onto 0
  exact ⟨A.times,A.compact,⟨x,(x,0),hx,rfl⟩,A.ordered (mesh_top L),A.lower hK hg⟩

#print axioms tower_of_splits
#print axioms compact_of_splits
end
end KiwiLean.P5d.Tree
