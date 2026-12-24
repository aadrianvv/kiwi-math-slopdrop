import KiwiLean.R412.CollapseDistance
import KiwiLean.R412.RealPathSearch

/-!
# R412: the first-failure inequality (L6)

Each step is labelled by the corresponding base or collapsed variable.
The argument works even for non-simple paths and non-minimizing choices.
The last entry of the list of centres is the right endpoint of the test.
-/

set_option autoImplicit false
noncomputable section

namespace KiwiLean.R412.Adaptive

variable {X : Type*} [PseudoMetricSpace X] {m : ℕ}

def Choice (s : ℕ → ℝ) (b : ℕ → X) (h : ℕ) (u v : X) (z : ℝ) :=
  z = scaled (s h) (dist u v) ∨
    ∃ k < h, z = scaled (s h) (collapse (b k) (2 * s k) u v)

inductive Leg (w : Fin m → ℝ) (s : ℕ → ℝ) (b : ℕ → X) (h : ℕ) :
    X → X → List (Fin m) → Prop
  | nil (u) : Leg w s b h u u []
  | cons {u v z i p} (step : Choice s b h u v (w i))
      (tail : Leg w s b h v z p) : Leg w s b h u z (i :: p)

variable {s : ℕ → ℝ} {w : Fin m → ℝ} {b : ℕ → X} {h j : ℕ}
  {x u v : X} {i : Fin m} {p : List (Fin m)}

theorem Choice.nonnegative {z : ℝ} (hc : Choice s b h u v z) (hs : 0 < s h) : 0 ≤ z := by
  rcases hc with rfl|⟨k,_,rfl⟩
  · exact scaled_nonneg hs dist_nonneg
  · exact scaled_nonneg hs collapse_nonneg

theorem Choice.controls {z : ℝ} (hc : Choice s b h u v z) (hs : 0 < s h)
    (ht : ∀ k < h, dist x (b k) + s h ≤ 2*s k) :
    |radial (s h) x u - radial (s h) x v| ≤ z := by
  rcases hc with rfl|⟨k,hk,rfl⟩
  · apply le_min _ (radial_lipschitz hs x u v)
    exact abs_sub_le_iff.mpr ⟨by linarith [(radial_bound hs x u).2,(radial_bound hs x v).1],
      by linarith [(radial_bound hs x v).2,(radial_bound hs x u).1]⟩
  · exact radial_collapse hs (ht k hk) u v

theorem Leg.nonnegative (hp : Leg w s b h u v p) (hs : 0 < s h) : 0 ≤ cost w p := by
  induction hp with
  | nil => simp [cost]
  | cons step _ ih => exact add_nonneg (step.nonnegative hs) ih

theorem Leg.controls (hp : Leg w s b h u v p) (hs : 0 < s h)
    (ht : ∀ k < h, dist x (b k) + s h ≤ 2*s k) :
    |radial (s h) x u - radial (s h) x v| ≤ cost w p := by
  induction hp with
  | nil => simp [cost]
  | @cons u v z i p step _ ih =>
    exact (abs_sub_le _ (radial (s h) x v) _).trans (add_le_add (step.controls hs ht) ih)

theorem cost_append (w : Fin m → ℝ) (p q : List (Fin m)) :
    cost w (p ++ q) = cost w p + cost w q := by simp [cost]

theorem cost_monotone (w : Fin m → ℝ) (q : List (List (Fin m)))
    (hn : ∀ l ∈ q, 0 ≤ cost w l) :
    0 ≤ cost w q.flatten ∧ ∀ l ∈ q, cost w l ≤ cost w q.flatten := by
  induction q with
  | nil => simp [cost]
  | cons l q ih =>
    have h := hn l (List.mem_cons_self ..)
    obtain ⟨ha,hb⟩ := ih (fun z hz => hn z (List.mem_cons_of_mem _ hz))
    rw [List.flatten_cons,cost_append]
    refine ⟨add_nonneg h ha,fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl|hz'
    · exact le_add_of_nonneg_right ha
    · exact (hb z hz').trans (le_add_of_nonneg_left h)

def bundle (p : ℕ → List (Fin m)) (j : ℕ) := (List.range (j+1)).map p

theorem first_failure (hs : ∀ h ≤ j, 0 < s h) (hd : Antitone s)
    (p : ℕ → List (Fin m)) (hp : ∀ h ≤ j, Leg w s b h x (b h) (p h)) :
    radial (s j) x (b j) ≤ cost w (bundle p j).flatten := by
  classical
  have he : ∃ h, h ≤ j ∧ (h = j ∨ s h ≤ dist (b h) x) := ⟨j,le_rfl,Or.inl rfl⟩
  let h := Nat.find he
  obtain ⟨hh,hend⟩ : h ≤ j ∧ (h = j ∨ s h ≤ dist (b h) x) := Nat.find_spec he
  have ht (k : ℕ) (hk : k < h) : dist x (b k) + s h ≤ 2*s k := by
    have hl : dist (b k) x < s k := lt_of_not_ge fun hf =>
      Nat.find_min he hk ⟨hk.le.trans hh,Or.inr hf⟩
    rw [dist_comm]
    linarith [hd hk.le]
  have hleg := (hp h hh).controls (hs h hh) ht
  have hx : radial (s h) x x = 0 := by simp [radial,scaled]
  rw [hx,zero_sub,abs_neg,abs_of_nonneg (radial_bound (hs h hh) x (b h)).1] at hleg
  have hm : ∀ l ∈ bundle p j, 0 ≤ cost w l := by
    intro l hl
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
    have hk' : k ≤ j := Nat.le_of_lt_succ (List.mem_range.mp hk)
    exact (hp k hk').nonnegative (hs k hk')
  have hf := hleg.trans ((cost_monotone w _ hm).2 (p h)
    (List.mem_map.mpr ⟨h,List.mem_range.mpr (Nat.lt_succ_of_le hh),rfl⟩))
  apply le_trans _ hf
  rcases hend with hd'|hd'
  · rw [hd']
  · have hh' : radial (s h) x (b h) = 1 := scaled_one (hs h hh) hd'
    rw [hh']
    exact (radial_bound (hs j le_rfl) _ _).2

end KiwiLean.R412.Adaptive
