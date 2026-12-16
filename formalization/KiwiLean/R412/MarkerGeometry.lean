import KiwiLean.R412.MeshPassages

/-!
# R412 §2: actual ordered sample marks and positive-side probes

The mesh positions need only approximate their samples within one.
An inverse-distance bound therefore loses two units. All five selected
samples, and a positive-side probe for each one, still lie in the open
edge in the prescribed order.
-/

set_option autoImplicit false
noncomputable section

namespace KiwiLean.R412.Markers

variable {X : Type*}

structure Mesh (G : PseudoMetricSpace X) (D : ℝ) (N : ℕ) where
  z : ℕ → X
  right : X
  t : ℕ → ℝ
  length : ℝ
  pos : X → ℝ
  order : ∀ i j, i ≤ j → j ≤ N → t i ≤ t j
  step : ∀ i < N, t (i+1) ≤ t i + 1
  inverse : ∀ i j, i ≤ j → j ≤ N → pdist G (z i) (z j) ≤ D*(2+t j-t i)
  interior : ∀ i ≤ N, 2*D < pdist G (z 0) (z i) → 2*D < pdist G right (z i) →
    0 < pos (z i) ∧ pos (z i) < length ∧ |pos (z i) - t i| ≤ 1

namespace Mesh

variable {G : PseudoMetricSpace X} {D J : ℝ} {N : ℕ} (H : Mesh G D N)

theorem step_bound (hD : 0 < D) (x : X) (i : ℕ) (hi : i < N) :
    pdist G x (H.z (i+1)) ≤ pdist G x (H.z i) + 3*D := by
  have hh := H.inverse i (i+1) (by omega) hi
  linarith [pdist_tri G x (H.z i) (H.z (i+1)),
    mul_le_mul_of_nonneg_left (H.step i hi) hD.le]

theorem ordered (hD : 0 < D) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N)
    (hi' : |H.pos (H.z i) - H.t i| ≤ 1) (hj' : |H.pos (H.z j) - H.t j| ≤ 1)
    (hgap : 4*D < pdist G (H.z i) (H.z j)) :
    H.pos (H.z i) < H.pos (H.z j) := by
  have h : H.t i + 2 < H.t j := by
    by_contra! h
    linarith [H.inverse i j hij hj,mul_le_mul_of_nonneg_left h hD.le]
  linarith [(abs_le.mp hi').2,(abs_le.mp hj').1]

theorem probe (hD : 0 < D) {i : ℕ} (hi : i ≤ N)
    (h₀ : 2000*D < pdist G (H.z 0) (H.z i)) (h₁ : 2000*D < pdist G H.right (H.z i))
    (hN : 1000*D ≤ pdist G (H.z i) (H.z N)) :
    ∃ j, i < j ∧ j ≤ N ∧ H.pos (H.z i) < H.pos (H.z j) ∧ H.pos (H.z j) < H.length ∧
      1000*D ≤ pdist G (H.z i) (H.z j) ∧ pdist G (H.z i) (H.z j) < 1010*D := by
  let f (k : ℕ) := pdist G (H.z i) (H.z (i+k))
  have hs (k : ℕ) (hk : k < N-i) : f (k+1) ≤ f k + 3*D :=
    H.step_bound hD (H.z i) (i+k) (by omega)
  obtain ⟨k,hk,hkn,hlo,hhi,_⟩ := first_passage f (a := 1000*D)
    (by unfold f; rw [add_zero,pdist_zero]; positivity)
    (by unfold f; rwa [Nat.add_sub_of_le hi]) hs
  have hj : i+k ≤ N := by omega
  unfold f at hlo hhi
  have hhi' : pdist G (H.z i) (H.z (i+k)) < 1010*D := by linarith
  have hclose := (H.interior i hi (by linarith) (by linarith)).2.2
  have h' (x : X) (hx : 2000*D < pdist G x (H.z i)) : 2*D < pdist G x (H.z (i+k)) := by
    have hh := pdist_tri G x (H.z (i+k)) (H.z i)
    rw [pdist_sym G (H.z (i+k))] at hh
    linarith
  have hi' := H.interior _ hj (h' _ h₀) (h' _ h₁)
  exact ⟨i+k,by omega,hj,H.ordered hD (by omega) hj hclose hi'.2.2 (by linarith),
    hi'.2.1,hlo,hhi'⟩

/-- All five marks and their positive-side probes. -/
theorem five_marks (hD : 0 < D) (hJ : 10*D ≤ J)
    (hN : 1100000*J ≤ pdist G (H.z 0) (H.z N)) :
    ∃ k : Fin 5 → ℕ, StrictMono k ∧ StrictMono (fun i => H.pos (H.z (k i))) ∧
      (∀ i, k i ≤ N ∧ 0 < H.pos (H.z (k i)) ∧ H.pos (H.z (k i)) < H.length ∧
        1000*J < pdist G (H.z 0) (H.z (k i)) ∧ 1000*J < pdist G H.right (H.z (k i))) ∧
      (∀ i j, i < j → 1000*J < pdist G (H.z (k i)) (H.z (k j))) ∧
      ∀ i, ∃ j, k i < j ∧ j ≤ N ∧ H.pos (H.z (k i)) < H.pos (H.z j) ∧
        H.pos (H.z j) < H.length ∧ 1000*D ≤ pdist G (H.z (k i)) (H.z j) ∧
        pdist G (H.z (k i)) (H.z j) < 1010*D := by
  let f (i : ℕ) := pdist G (H.z 0) (H.z i)
  let T := pdist G (H.z 0) H.right
  have hj : 0 < J := by linarith
  have hr := target_range hj T
  have hs := H.step_bound hD (H.z 0)
  have he (i : Fin 5) : ∃ k, 0 < k ∧ k ≤ N ∧ target J T i ≤ f k ∧
      f k < target J T i + 3*D ∧ ∀ j < k, f j < target J T i :=
    first_passage f (by unfold f; rw [pdist_zero]; linarith [(hr i).1])
      (by unfold f; linarith [(hr i).2.1]) hs
  choose k hk using he
  have hleft (i : Fin 5) : 1000*J < pdist G (H.z 0) (H.z (k i)) := by
    exact lt_of_lt_of_le (by linarith [(hr i).1]) (hk i).2.2.1
  have hright (i : Fin 5) : 1000*J < pdist G H.right (H.z (k i)) := by
    have hlo := (hk i).2.2.1
    have hhi := (hk i).2.2.2.1
    have h₁ : f (k i) ≤ T + pdist G H.right (H.z (k i)) := pdist_tri _ _ _ _
    have h₂ : T ≤ f (k i) + pdist G H.right (H.z (k i)) := by
      unfold T f
      rw [pdist_sym G H.right]
      exact pdist_tri _ _ _ _
    rcases (hr i).2.2 with hh|hh <;> linarith
  have hi (i : Fin 5) := H.interior _ (hk i).2.1 (by linarith [hleft i]) (by linarith [hright i])
  have hg (i j : Fin 5) (h : i < j) : 1000*J < pdist G (H.z (k i)) (H.z (k j)) := by
    have ht : f (k j) ≤ f (k i) + pdist G (H.z (k i)) (H.z (k j)) := pdist_tri _ _ _ _
    linarith [(hk i).2.2.2.1,(hk j).2.2.1,target_gap hj T h]
  have hmono : StrictMono k := by
    intro i j h
    by_contra! hh
    rcases hh.eq_or_lt with he|hl
    · have ht := hg i j h
      rw [he,pdist_zero] at ht
      linarith
    · linarith [(hk i).2.2.2.2 _ hl,(hk j).2.2.1,target_gap hj T h]
  refine ⟨k,hmono,?_,fun i => ⟨(hk i).2.1,(hi i).1,(hi i).2.1,hleft i,hright i⟩,hg,?_⟩
  · intro i j h
    exact H.ordered hD (hmono h).le (hk j).2.1 (hi i).2.2 (hi j).2.2 (by linarith [hg i j h])
  · intro i
    apply H.probe hD (hk i).2.1 (by linarith [hleft i]) (by linarith [hright i])
    have hh := (hk i).2.2.2.1
    unfold f at hh
    linarith [pdist_tri G (H.z 0) (H.z (k i)) (H.z N),(hr i).2.1]

end Mesh
end KiwiLean.R412.Markers
