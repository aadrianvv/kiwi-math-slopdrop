import KiwiLean.R404.RingRoughForkChain

/-! A long path using even one deleted site forces a genuine original arm
at a member of a fixed finite set. Arbitrary chains of artificial dark
sites interspersed with original dark pieces are allowed. -/

noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set MeasureTheory Real Cardy Boundary KiwiLean.R404.Triangular KiwiLean.R404.RingTransfer

def forkEscape {V : Set Site} (D : Pointed V) (h b L : ℝ) : Set Config :=
  {ω | ∃ x ∈ D.forkZone h b ω, ∃ y, Walk (D.forkShadow h b ω) x y ∧
    L ≤ dist (D.relative (center x)) (D.relative (center y))}

theorem fork_escape_at_grid {V : Set Site} (D : Pointed V) {L h b k d δ r : ℝ}
    (T : Finset ℝ) (U : Finset ℂ) (unit : ∀ u ∈ U, ‖u‖ = 1)
    (split : ∀ x y : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → L ≤ dist x y → ∃ i : Bool, ∃ t ∈ T,
      (axis i x ≤ t ∧ t ≤ axis i y) ∨ (axis i y ≤ t ∧ t ≤ axis i x))
    (near : ∀ i : Bool, ∀ t ∈ T, ∀ z : ℂ, ‖z‖ ≤ 1 → 1-δ ≤ ‖z‖ →
      |axis i z-t| ≤ δ → ∃ u ∈ U, dist z u < k/2)
    (dp : 0 < d) (hd : h ≤ d) (dδ : d ≤ δ) (dk : 2*d ≤ k) (kb : 2*k ≤ b)
    (hr : h ≤ r) (fine : h+2*(tileConstant*(radius V)^(-holder)) ≤ r)
    (mesh : 2*(tileConstant*(radius V)^(-holder)) ≤ δ) :
    D.forkEscape h b L ⊆ D.tripleRim r d ∪ ⋃ u : U, arm V (D.tipDist u.val.arg) (2*k) (b/2) := by
  rintro ω ⟨x,base,y,path,far⟩
  by_cases hit : ω ∈ D.tripleRim r d
  · exact Or.inl hit
  right
  let Z := fun z => D.relative (center z)
  have sub := D.forkShadow_sub h b ω
  have db : d ≤ b := by linarith only [dp,dk,kb]
  obtain ⟨i,t,ht,cross⟩ := split (Z x) (Z y) (D.chart_center_bound base.1)
    (D.chart_center_bound (sub path.target_mem)) far
  have step : MeshBound (D.forkShadow h b ω) (fun v => axis i (Z v)) δ := by
    intro a ha c hc ac
    exact (axis_lip i (Z c) (Z a)).trans
      (by rw [dist_comm]; exact (D.chart_center_step (sub ha) (sub hc) ac).trans mesh)
  have witness : ∃ z, Walk (D.forkShadow h b ω) x z ∧ |axis i (Z z)-t| ≤ δ := by
    rcases cross with ⟨l,u⟩ | ⟨l,u⟩
    · exact walk_crosses_level path _ (dp.le.trans dδ) step l u
    obtain ⟨z,p,hz⟩ := walk_crosses_level path.symm _ (dp.le.trans dδ) step l u
    exact ⟨z,path.trans p,hz⟩
  obtain ⟨z,p,hz⟩ := witness
  have collar := D.fork_shadow_collar fine hr hd db hit base p
  obtain ⟨u,um,close⟩ := near i t ht (Z z) (D.chart_center_bound (sub p.target_mem))
    ((sub_le_sub_left dδ 1).trans collar) hz
  obtain ⟨a,ma,fork⟩ := D.fork_mark_near fine hr hd db hit base p
  refine mem_iUnion.mpr ⟨⟨u,um⟩,D.fork_near_sentinel fork hd dk kb ?_⟩
  change dist (direction a) (direction u.arg) ≤ k
  rw [Boundary.argument (unit u um)]
  have first : dist (direction a) (Z z) ≤ d := by rw [dist_comm]; exact ma
  exact (dist_triangle _ (Z z) _).trans (by linarith only [first,close,dk])

#print axioms fork_escape_at_grid
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
