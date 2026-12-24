import KiwiLean.R412.LPPerceptron
import KiwiLean.R412.LPPotential

/-!
# R412: the executable strict-feasibility routine

A positive output satisfies every strict inequality. A point of norm
at most one attaining the prescribed common margin guarantees a
positive output. Independently of feasibility the same two polynomial
loop bounds are used. The auxiliary transport of a hidden witness
plays no part in the executable procedure.
-/

set_option autoImplicit false
namespace KiwiLean.R412.Adaptive.Rescale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

def pivot (order l : List ι) (fallback : ι) :=
  (order.argmax (fun j => l.count j)).getD fallback

def scan (order : List ι) (L K : ℕ) : ℕ → (ι → Point m) → Option (Point m)
  | 0, _ => none
  | f+1, a =>
    let b := fun i => normalized L (a i)
    let p := run b order (passes (Fintype.card ι) K)
    match bad b order p.1 with
    | none => some p.1
    | some i =>
      let w := rounded K (b (pivot order p.2 i))
      (scan order L K f (fun j => shrink w (a j))).map (shrink w)

def strictLP (order : List ι) (L : ℕ) (a : ι → Point m) :=
  scan order L (rounds (Fintype.card ι) L) (rounds (Fintype.card ι) L) a

variable {order : List ι} {L K f : ℕ} {a : ι → Point m} {u : Point m}

omit [Fintype ι] in
lemma pivot_spec (ho : ∀ i, i ∈ order) (l : List ι) (i : ι) :
    order.argmax (fun j => l.count j) = some (pivot order l i) := by
  unfold pivot
  cases h : order.argmax (fun j => l.count j) with
  | none => exact (List.not_mem_nil (a := i) ((List.argmax_eq_none.mp h) ▸ ho i)).elim
  | some j => rfl

lemma scan_sound (ho : ∀ i, i ∈ order) (hs : scan order L K f a = some u) :
    strict a u := by
  induction f generalizing a u with
  | zero => simp [scan] at hs
  | succ f ih =>
    rw [scan] at hs
    split at hs
    · next he =>
      obtain rfl := Option.some.inj hs
      exact fun i => (normal_sign _ _ _).mp (bad_none ho he i)
    · obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hs
      intro i
      rw [← shrink_symmetric]
      exact ih hy i

lemma scan_complete (ho : ∀ i, i ∈ order) (hK : K = rounds (Fintype.card ι) L)
    (hj : ℕ) (hf : hj + f = K)
    (ha : ∀ i, size (a i) ≤ 1) (hm : ∀ i, margin L ≤ dot (a i) u)
    (hu : size u ≤ 1 + hj*(1/(K:ℚ))) (hp : potential a ≤ (255/256:ℚ)^hj) :
    ∃ x, scan order L K f a = some x := by
  have hk : 0 < K := hK.symm ▸ rounds_pos _ _
  have hb4 (j : ℕ) {y : Point m} (hle : j ≤ K) (hy : size y ≤ 1 + j*(1/(K:ℚ))) :
      size y ≤ 4 := by
    have hh : (j:ℚ) ≤ K := by exact_mod_cast hle
    have ht := mul_le_mul_of_nonneg_right hh (show (0:ℚ) ≤ 1/K by positivity)
    rw [mul_one_div (K:ℚ),div_self (by positivity)] at ht
    linarith
  induction f generalizing hj a u with
  | zero =>
    have hb := hb4 hj (by omega) hu
    have hj' : hj = rounds (Fintype.card ι) L := by omega
    exact ((potential_obstruction hm hb).not_ge (hj' ▸ hp)).elim
  | succ f ih =>
    have hb := hb4 hj (by omega) hu
    let b := fun i => normalized L (a i)
    let p := run b order (passes (Fintype.card ι) K)
    rw [scan]
    split
    · exact ⟨_,rfl⟩
    next i he =>
      let r := pivot order p.2 i
      let w := rounded K (b r)
      have hv : ∀ j, size (b j) ≤ 4 := fun j => normal_upper (ha j) _
      have hx : strict b u := fun j => (normal_sign _ _ _).mpr
        ((margin_pos L).trans_le (hm j))
      have ht : dot (b r) u ≤ 1/(8*K) :=
        thin hk hv ho hx hb (by rw [he]; simp) (pivot_spec ho p.2 i)
      have hw : size w ≤ 9 := round_small hk (hv r)
      have hm' (j : ι) : margin L ≤ dot (shrink w (a j)) (transport w u) := by
        rw [shrink_symmetric,transport_inverse hw]
        exact hm j
      have hu' : size (transport w u) ≤ 1 + ((hj+1:ℕ):ℚ)*(1/K) := by
        refine (round_gain hk (hv r) hb (hx r) ht).trans ?_
        rw [Nat.cast_succ]
        linarith
      have hp' : potential (fun j => shrink w (a j)) ≤ (255/256:ℚ)^(hj+1) := by
        rw [pow_succ']
        exact (potential_step hw r (normalized_drop hk (ha r) hb (hm r))).trans
          (mul_le_mul_of_nonneg_left hp (by norm_num))
      obtain ⟨v,hv'⟩ := ih (hj+1) (by omega) (fun j => (shrink_le hw _).trans (ha j)) hm' hu' hp'
      exact ⟨_,Option.map_eq_some_iff.mpr ⟨v,hv',rfl⟩⟩

theorem strictLP_sound (ho : ∀ i, i ∈ order) (hs : strictLP order L a = some u) :
    strict a u := scan_sound ho hs

theorem strictLP_complete (ho : ∀ i, i ∈ order)
    (ha : ∀ i, size (a i) ≤ 1) (hm : ∀ i, margin L ≤ dot (a i) u)
    (hu : size u ≤ 1) : ∃ x, strictLP order L a = some x :=
  scan_complete ho rfl 0 (Nat.zero_add _) ha hm (by simpa using hu) (by simpa using initial_potential ha)

#print axioms strictLP_sound
#print axioms strictLP_complete
end KiwiLean.R412.Adaptive.Rescale
