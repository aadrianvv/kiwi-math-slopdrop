import KiwiLean.P5a.RecordStops

/-! A union over subsets of the available levels, without enumerating
the multiplicity profiles. The two possible offsets after a completed
block cost a factor two. No conditioning on subsequent success. -/
namespace KiwiLean.P5a.Replay
open Finset
open scoped Classical
noncomputable section

def fork (F : ℤ → ℕ → Word → Prop) (h : ℤ) (r : ℕ) (w : Word) :=
  F (h-1) r w ∨ F (h+1) r w

def continueAt (b K : ℕ) (A : ℝ) (F : ℤ → ℕ → Word → Prop) (h : ℤ) (r : ℕ)
    (w : Word) : Prop :=
  thenTest (Done b) (fork F h r) w ∨
    thenTest (fun p ↦ Done b p ∧ LevelBad b K A p) (fork F h (r-1)) w

/-- Among m consecutive levels starting at h, is there a finite
greedy replay marking at least r completed bad blocks? x is the
current absolute position. -/
def Costly (b K : ℕ) (A : ℝ) : ℕ → ℤ → ℤ → ℕ → Word → Prop
  | 0, _, _, r, _ => r = 0
  | m+1, h, x, r, w =>
      Costly b K A m (h+1) x r w ∨
      thenTest (First (h-x)) (continueAt b K A (Costly b K A m (h+1)) h r) w

variable {b K n m r : ℕ} {A δ : ℝ} {w p t u : Word} {h x : ℤ}

private theorem first_prob {T : Word → Prop} {c : ℝ} (hc : 0 ≤ c)
    (ht : ∀ i ≤ n, prob i T ≤ c) (z : ℤ) :
    prob n (thenTest (First z) T) ≤ c := by
  refine (then_prob (first_free z) ht).trans ?_
  exact (mul_le_mul_of_nonneg_right (prob_le n _) hc).trans_eq (one_mul _)

private theorem loss_pow (hu : δ ≤ 1) (r : ℕ) :
    δ * δ^(r-1) ≤ δ^r := by
  cases r
  · simpa using hu
  · rw [Nat.succ_sub_one,pow_succ']

theorem costly_prob (hb : 0 < b) (hδ : 0 ≤ δ) (hu : δ ≤ 1) (hl : loss b K A ≤ δ)
    (m n r : ℕ) (h x : ℤ) :
    prob n (Costly b K A m h x r) ≤ 5^m * δ^r := by
  induction m generalizing n r h x with
  | zero =>
    by_cases hr : r = 0
    · simpa only [hr,pow_zero,one_mul] using prob_le n (Costly b K A 0 h x r)
    · simp [prob,Costly,hr,av_const]
      positivity
  | succ m ih =>
    let F := Costly b K A m (h+1)
    have hf (i j : ℕ) : prob i (fork F h j) ≤ 2*5^m * δ^j := by
      refine (prob_union i (F (h-1) j) (F (h+1) j)).trans ?_
      unfold F
      linarith only [ih i j (h+1) (h-1),ih i j (h+1) (h+1)]
    have hg (i : ℕ) : prob i (continueAt b K A F h r) ≤ 4*5^m * δ^r := by
      let S (v : Word) := Done b v ∧ LevelBad b K A v
      have hs : Free S := fun p t hp ht ↦ done_free b p t hp.1 ht.1
      have h₁ : prob i (thenTest (Done b) (fork F h r)) ≤ 2*5^m * δ^r := by
        refine (then_prob (done_free b) (fun j (_ : j ≤ i) ↦ hf j r)).trans ?_
        exact (mul_le_mul_of_nonneg_right (prob_le _ _) (by positivity)).trans_eq (one_mul _)
      have h₂ : prob i (thenTest S (fork F h (r-1))) ≤ 2*5^m * δ^r := by
        refine (then_prob hs (fun j (_ : j ≤ i) ↦ hf j (r-1))).trans ?_
        have hbad : prob i (hits S) ≤ δ := (hit_bad i hb K A).trans hl
        refine (mul_le_mul_of_nonneg_right hbad (by positivity)).trans ?_
        linarith only [mul_le_mul_of_nonneg_left (loss_pow hu r)
          (show (0:ℝ) ≤ 2*5^m by positivity)]
      exact (prob_union i _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
    have he : Costly b K A (m+1) h x r = fun v ↦ F x r v ∨
        thenTest (First (h-x)) (continueAt b K A F h r) v := by
      funext v
      rw [Costly]
    rw [he]
    refine (prob_union _ _ _).trans ?_
    have ht := first_prob (by positivity) (fun i (_ : i ≤ n) ↦ hg i) (h-x)
    exact (add_le_add (ih n r (h+1) x) ht).trans_eq (by rw [pow_succ]; ring)

theorem costly_zero (b K : ℕ) (A : ℝ) (m : ℕ) (h x : ℤ) (w : Word) :
    Costly b K A m h x 0 w := by
  induction m generalizing h with
  | zero => rfl
  | succ m ih => rw [Costly]; exact .inl (ih (h+1))

theorem skip (ht : ¬Costly b K A (m+1) h x r w) :
    ¬Costly b K A m (h+1) x r w := by
  rw [Costly] at ht
  exact fun h' ↦ ht (.inl h')

private theorem fork_of_done {F : ℤ → ℕ → Word → Prop} (ht : Done b t)
    (hf : F (h + height true t) r u) : fork F h r u := by
  obtain ⟨q,c,rfl,hq,_⟩ := ht
  rw [height_add,hq,zero_add,height,height,add_zero] at hf
  cases c
  · exact .inl (by simpa [inc,sub_eq_add_neg] using hf)
  · exact .inr (by simpa [inc] using hf)

theorem advance (hu : ¬Costly b K A (m+1) h x r (p ++ (t ++ u)))
    (hp : First (h-x) p) (ht : Done b t) :
    ¬Costly b K A m (h+1) (h + height true t) r u := by
  rw [Costly] at hu
  exact fun hh ↦ hu (.inr ⟨p,_,rfl,hp,.inl ⟨t,u,rfl,ht,fork_of_done ht hh⟩⟩)

theorem advance_bad (hu : ¬Costly b K A (m+1) h x r (p ++ (t ++ u)))
    (hp : First (h-x) p) (ht : Done b t) (hb : LevelBad b K A t) :
    ¬Costly b K A m (h+1) (h + height true t) (r-1) u := by
  rw [Costly] at hu
  exact fun hh ↦ hu (.inr ⟨p,_,rfl,hp,.inr ⟨t,u,rfl,⟨ht,hb⟩,fork_of_done ht hh⟩⟩)

#print axioms costly_prob
end
end KiwiLean.P5a.Replay
