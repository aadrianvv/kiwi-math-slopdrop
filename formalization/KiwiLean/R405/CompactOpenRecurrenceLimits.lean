import KiwiLean.R405.CompactOpenRecurrence

/-! Interface preserving both holomorphic subsequential limit hypotheses in the
rigidity step and the actual predecessor-subsequence evidence for the inverse. -/
namespace KiwiLean.R405
open Filter Function Topology
variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]

theorem compactOpen_recurrence_two_limits (f : C(X,X))
    (normal : ∀ u : ℕ → ℕ, Tendsto u atTop atTop →
      ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ g : C(X,X),
        Tendsto (fun n => iterMap f (u (φ n))) atTop (𝓝 g))
    (rigidity : ∀ (u v : ℕ → ℕ) (g h : C(X,X)), Tendsto u atTop atTop → Tendsto v atTop atTop →
      Tendsto (fun n => iterMap f (u n)) atTop (𝓝 g) →
      Tendsto (fun n => iterMap f (v n)) atTop (𝓝 h) → h.comp g = g → h = ContinuousMap.id X) :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
      Tendsto (fun n => iterMap f (m n)) atTop (𝓝 (ContinuousMap.id X)) := by
  obtain ⟨φ,hφ,g,hg⟩ := normal id tendsto_id
  let a : ℕ → ℕ := fun n => φ (n*n)
  have hs : Tendsto (fun n : ℕ => n*n) atTop atTop :=
    tendsto_atTop_mono Nat.le_mul_self tendsto_id
  have ha : Tendsto a atTop atTop := hφ.tendsto_atTop.comp hs
  have ga : Tendsto (fun n => iterMap f (a n)) atTop (𝓝 g) := hg.comp hs
  let gap : ℕ → ℕ := fun n => a (n+1)-a n
  have hgap : ∀ n, n+1 ≤ gap n := by
    intro n
    have H := hφ.add_le_nat (n+1) (n*n)
    have I : n+1+n*n ≤ (n+1)*(n+1) := by nlinarith
    have J := hφ.monotone I
    dsimp [gap,a]
    omega
  have gat : Tendsto gap atTop atTop :=
    tendsto_atTop_mono (fun n => (Nat.le_succ n).trans (hgap n)) tendsto_id
  obtain ⟨ψ,hψ,h,gh⟩ := normal gap gat
  let m := fun n => gap (ψ n)
  have ma : Tendsto m atTop atTop := gat.comp hψ.tendsto_atTop
  have hleft : Tendsto (fun n => iterMap f (a (ψ n))) atTop (𝓝 g) := ga.comp hψ.tendsto_atTop
  have hright : Tendsto (fun n => iterMap f (a (ψ n+1))) atTop (𝓝 g) :=
    (ga.comp (tendsto_add_atTop_nat 1)).comp hψ.tendsto_atTop
  have hle : ∀ n, a (ψ n) ≤ a (ψ n+1) := by
    intro n
    exact hφ.monotone (by nlinarith : ψ n*ψ n ≤ (ψ n+1)*(ψ n+1))
  have eq := adjacent_gap_limit f (fun n => a (ψ n)) (fun n => a (ψ n+1)) g h hle hleft hright gh
  have hid := rigidity a m g h ha ma ga gh eq
  exact ⟨m,ma,hid ▸ gh⟩


theorem automorphism_from_predecessor_limit (f : C(X,X))
    (normal : ∀ u : ℕ → ℕ, Tendsto u atTop atTop →
      ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ g : C(X,X),
        Tendsto (fun n => iterMap f (u (φ n))) atTop (𝓝 g))
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (recurr : Tendsto (fun n => iterMap f (m n)) atTop (𝓝 (ContinuousMap.id X))) :
    ∃ (v : ℕ → ℕ) (g : C(X,X)), Tendsto v atTop atTop ∧
      Tendsto (fun n => iterMap f (v n)) atTop (𝓝 g) ∧
      g.comp f=ContinuousMap.id X ∧ f.comp g=ContinuousMap.id X := by
  let u := fun n => m n-1
  have hu : Tendsto u atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [tendsto_atTop.1 hm (b+1)] with n hn
    dsimp [u];omega
  obtain ⟨φ,hφ,g,hg⟩ := normal u hu
  have hr := recurr.comp hφ.tendsto_atTop
  have hgt : ∀ᶠ n in atTop, 1 ≤ m (φ n) := (tendsto_atTop.1 (hm.comp hφ.tendsto_atTop)) 1
  have h1 : Tendsto (fun n => (iterMap f (u (φ n))).comp f) atTop (𝓝 (g.comp f)) := hg.compCM tendsto_const_nhds
  have h2 : Tendsto (fun n => f.comp (iterMap f (u (φ n)))) atTop (𝓝 (f.comp g)) := tendsto_const_nhds.compCM hg
  refine ⟨fun n => u (φ n),g,hu.comp hφ.tendsto_atTop,hg,
    tendsto_nhds_unique_of_eventuallyEq h1 hr ?_,tendsto_nhds_unique_of_eventuallyEq h2 hr ?_⟩
  · filter_upwards [hgt] with n hn
    have E : u (φ n)+1=m (φ n) := by dsimp [u];omega
    change (iterMap f (u (φ n))).comp f = iterMap f (m (φ n))
    calc
      _ = (iterMap f (u (φ n))).comp (iterMap f 1) := congrArg _ (iterMap_one f).symm
      _ = iterMap f (u (φ n)+1) := (iterMap_add f (u (φ n)) 1).symm
      _ = _ := by rw [E]
  · filter_upwards [hgt] with n hn
    have E : 1+u (φ n)=m (φ n) := by dsimp [u];omega
    change f.comp (iterMap f (u (φ n))) = iterMap f (m (φ n))
    calc
      _ = (iterMap f 1).comp (iterMap f (u (φ n))) := congrArg (fun h => h.comp (iterMap f (u (φ n)))) (iterMap_one f).symm
      _ = iterMap f (1+u (φ n)) := (iterMap_add f 1 (u (φ n))).symm
      _ = _ := by rw [E]


#print axioms compactOpen_recurrence_two_limits
#print axioms automorphism_from_predecessor_limit
end KiwiLean.R405
