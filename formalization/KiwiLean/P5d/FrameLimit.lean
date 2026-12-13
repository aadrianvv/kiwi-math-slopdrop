import KiwiLean.P5d.CellFrame

/-! Compactness of the rectangle limit and the first-split test.
The auxiliary coordinate records the equally spaced target cells. -/
namespace KiwiLean.P5d.Tree
open Filter
open scoped Topology
noncomputable section

variable {d Q P : ℕ} {f : WalkPath d} {x x' y y' : ↥unitInterval}

theorem cell_nonempty {i : ℕ} (hi : i < Q) : (cell Q i).Nonempty := by
  have hp := Nat.zero_le _ |>.trans_lt hi
  have hp' : (0:ℝ) < Q := by exact_mod_cast hp
  let t : ↥unitInterval := ⟨(i:ℝ)/Q,by positivity,
    (div_le_one hp').mpr (by exact_mod_cast hi.le)⟩
  refine ⟨t,?_⟩
  change (i:ℝ) ≤ Q*((i:ℝ)/Q) ∧ (Q:ℝ)*((i:ℝ)/Q) ≤ (i:ℝ)+1
  rw [mul_div_cancel₀ _ hp'.ne']
  exact ⟨le_rfl,by linarith⟩

theorem Frame.closed (A : Frame f Q P) : IsClosed A.rect :=
  isClosed_iUnion_of_finite (fun _ ↦ (cell_closed _ _).prod (cell_closed _ _))

theorem Frame.onto (A : Frame f Q P) (hP : 0 < P) (y : ↥unitInterval) :
    ∃ x, (x,y) ∈ A.rect := by
  obtain ⟨i,hi,hy⟩ := cell_subdivide (cell_one y) hP
  simp only [one_mul,mul_zero,zero_add] at hy
  obtain ⟨x,hx⟩ := cell_nonempty (A.bound i hi)
  exact ⟨x,A.mem_rect.mpr ⟨i,hi,hx,hy⟩⟩

theorem Frame.close (A : Frame f Q P) (hQ : 0 < Q) (hP : 0 < P)
    (hx : (x,y) ∈ A.rect) (hx' : (x',y') ∈ A.rect)
    (hd : dist x x' < 1/(Q:ℝ)) : dist y y' ≤ 1/(P:ℝ) := by
  obtain ⟨i,hi,hu,hv⟩ := A.mem_rect.mp hx
  obtain ⟨j,hj,hu',hv'⟩ := A.mem_rect.mp hx'
  rcases lt_trichotomy i j with hij|hij|hij
  · exact (hd.not_ge (cell_gap hQ (A.apart i j hij hj).1 hu hu')).elim
  · subst j
    exact cell_dist hP hv hv'
  · rw [dist_comm] at hd
    exact (hd.not_ge (cell_gap hQ (A.apart j i hij hi).1 hu' hu)).elim

theorem Frame.ordered (A : Frame f Q P) (hQ : 0 < Q) (hx : (x,y) ∈ A.rect)
    (hx' : (x',y') ∈ A.rect) (hlt : x < x') (hd : 1/(Q:ℝ) < dist x x') :
    StrictStep (f x) (f x') := by
  obtain ⟨i,hi,hu,_⟩ := A.mem_rect.mp hx
  obtain ⟨j,hj,hu',_⟩ := A.mem_rect.mp hx'
  rcases lt_trichotomy i j with hij|hij|hij
  · exact (A.apart i j hij hj).strict hu hu'
  · subst j
    exact (hd.not_ge (cell_dist hQ hu hu')).elim
  · have hs := (A.apart j i hij hi).1
    exact (hlt.not_ge (cell_order hQ hu' hu (by omega))).elim

variable {q p : ℕ → ℕ}

structure Tower (f : WalkPath d) (q p : ℕ → ℕ) where
  level : ∀ n, Frame f (q n) (p n)
  nested : ∀ n, (level (n+1)).rect ⊆ (level n).rect
  qpos : ∀ n, 0 < q n
  ppos : ∀ n, 0 < p n

def Tower.graph (A : Tower f q p) := ⋂ n, (A.level n).rect

def Tower.times (A : Tower f q p) := Prod.fst '' A.graph

theorem Tower.compact (A : Tower f q p) : IsCompact A.times := by
  have hc : IsClosed A.graph := isClosed_iInter (fun n ↦ (A.level n).closed)
  exact hc.isCompact.image continuous_fst

theorem Tower.onto (A : Tower f q p) (y : ↥unitInterval) :
    ∃ x, (x,y) ∈ A.graph := by
  let W := fun n ↦ {x | (x,y) ∈ (A.level n).rect}
  have hc (n : ℕ) : IsClosed (W n) :=
    (A.level n).closed.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed W
    (fun n _ h ↦ A.nested n h) (fun n ↦ (A.level n).onto (A.ppos n) y)
    (hc 0).isCompact hc
  exact ⟨x,Set.mem_iInter.mpr (fun n ↦ Set.mem_iInter.mp hx n)⟩

theorem Tower.mem_times (A : Tower f q p) (hx : x ∈ A.times) :
    ∃ y, (x,y) ∈ A.graph := by
  obtain ⟨⟨u,v⟩,h,rfl⟩ := hx
  exact ⟨v,h⟩

theorem Tower.ordered (A : Tower f q p)
    (hq : Tendsto (fun n ↦ 1/(q n:ℝ)) atTop (𝓝 0)) :
    ∀ x ∈ A.times, ∀ x' ∈ A.times, x < x' → StrictStep (f x) (f x') := by
  intro x hx x' hx' hlt
  obtain ⟨y,hy⟩ := A.mem_times hx
  obtain ⟨y',hy'⟩ := A.mem_times hx'
  obtain ⟨n,hn⟩ := (hq.eventually_lt_const (dist_pos.mpr hlt.ne)).exists
  exact (A.level n).ordered (A.qpos n) (Set.mem_iInter.mp hy n)
    (Set.mem_iInter.mp hy' n) hlt hn

#print axioms Tower.compact
#print axioms Tower.onto
#print axioms Tower.ordered
end
end KiwiLean.P5d.Tree
