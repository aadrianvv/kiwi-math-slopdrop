import KiwiLean.R412.LPInputDen

/-!
# R412: actual rescaling states and common denominator growth

Record the parameters of the passes executed by the recursive scan.
The length is bounded unconditionally, even when no feasible point
exists. Every intermediate row has norm at most one on a grid with
a polynomial bit bound uniform over all these states.
-/

set_option autoImplicit false
namespace KiwiLean.R412.Adaptive.Rescale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

def trace (order : List ι) (L K : ℕ) : ℕ → (ι → Point m) → List (ι → Point m)
  | 0, _ => []
  | f+1, a =>
    let b := fun i => normalized L (a i)
    let p := run b order (passes (Fintype.card ι) K)
    a :: match bad b order p.1 with
    | none => []
    | some i =>
      let w := rounded K (b (pivot order p.2 i))
      trace order L K f (fun j => shrink w (a j))

variable {a b : ι → Point m} {order : List ι} {L K f B : ℕ} {u : Point m}

theorem trace_length (order : List ι) (L K f : ℕ) (a : ι → Point m) :
    (trace order L K f a).length ≤ f := by
  induction f generalizing a with
  | zero => simp [trace]
  | succ f ih =>
    rw [trace,List.length_cons]
    split
    · simp
    · exact Nat.succ_le_succ (ih _)

structure Ready (a : ι → Point m) (B : ℕ) : Prop where
  bound : ∀ i, size (a i) ≤ 1
  fixed : ∃ d : ℕ, 0 < d ∧ d ≤ 2^B ∧ ∀ i, Fixed d (a i)

omit [Fintype ι] [DecidableEq ι] in
lemma Ready.mono (H : Ready a B) {B' : ℕ} (h : B ≤ B') : Ready a B' := by
  obtain ⟨d,hd,ht,hg⟩ := H.fixed
  exact ⟨H.bound,d,hd,ht.trans (Nat.pow_le_pow_right (by decide) h),hg⟩

omit [Fintype ι] [DecidableEq ι] in
lemma Ready.step (H : Ready a B) (hK : 0 < K) (L : ℕ) (j : ι) :
    Ready (fun i => shrink (rounded K (normalized L (a j))) (a i)) (B + stepDen m K) := by
  obtain ⟨d,hd,ht,hg⟩ := H.fixed
  have hw := round_small hK (normal_upper (H.bound j) L)
  refine ⟨fun i => (shrink_le hw _).trans (H.bound i),d * stepDen m K,
    Nat.mul_pos hd (stepDen_pos m hK),?_,fun i => (hg i).shrink_grid (rounded_grid hK _)⟩
  rw [pow_add]
  exact Nat.mul_le_mul ht Nat.lt_two_pow_self.le

theorem trace_ready (hK : 0 < K) (H : Ready a B) (hb : b ∈ trace order L K f a) :
    Ready b (B+f*stepDen m K) := by
  induction f generalizing a B with
  | zero => simp [trace] at hb
  | succ f ih =>
    rw [trace,List.mem_cons] at hb
    rcases hb with rfl|hb
    · exact H.mono (Nat.le_add_right ..)
    split at hb
    · simp at hb
    rw [Nat.succ_mul,add_comm (f*_ : ℕ),← add_assoc]
    exact ih (H.step hK L _) hb

theorem scan_answer (hK : 0 < K) (H : Ready a B) (hs : scan order L K f a = some u) :
    size u ≤ 4*(passes (Fintype.card ι) K:ℚ) ∧
    ∃ d : ℕ, 0 < d ∧ d ≤ 2^(B+2*f*stepDen m K) ∧ Fixed d u := by
  induction f generalizing a B u with
  | zero => simp [scan] at hs
  | succ f ih =>
    rw [scan] at hs
    split at hs
    · obtain rfl := Option.some.inj hs
      obtain ⟨d,hd,ht,hg⟩ := H.fixed
      exact ⟨run_size (fun i => normal_upper (H.bound i) L) _ _,d,hd,
        ht.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)),
        Fixed.run_grid (fun i => (hg i).normal L) _ _⟩
    next i he =>
      obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hs
      obtain ⟨hh,d,hd,ht,hg⟩ := ih (H.step hK L _) hv
      refine ⟨(shrink_le (round_small hK (normal_upper (H.bound _) L)) _).trans hh,
        d * stepDen m K,Nat.mul_pos hd (stepDen_pos m hK),?_,hg.shrink_grid (rounded_grid hK _)⟩
      rw [show B + 2*(f+1)*stepDen m K =
        (B+stepDen m K + 2*f*stepDen m K)+stepDen m K by ring,pow_add]
      exact Nat.mul_le_mul ht Nat.lt_two_pow_self.le

#print axioms trace_ready
#print axioms scan_answer
end KiwiLean.R412.Adaptive.Rescale
