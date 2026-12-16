import KiwiLean.R412.AverageGrowth

/-!
# R412: the incidence budget of each growing cone

Volume counts incidences in the original edge list, not just the
surviving internal edges. It therefore adds exactly when a subproblem
is split. A boundary edge supplies an incidence in the next layer.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Stretch.Cone

variable {X J : Type*} {G : SimpleGraph X} [Fintype J] (E : Edges G J)

def inc (A : Finset X) (x : X) : ℕ := if x ∈ A then 1 else 0
def volume (A : Finset X) := ∑ e, (inc A (E.src e) + inc A (E.dst e))

def cut (U A : Finset X) (x y : X) :=
  x ∈ U ∧ y ∈ U ∧ ((x ∈ A ∧ y ∉ A) ∨ (x ∉ A ∧ y ∈ A))

def boundary (U A : Finset X) : ℕ :=
  ∑ e, if cut U A (E.src e) (E.dst e) then 1 else 0

def stretch (Q : SimpleGraph X) (A : Finset X) : ℕ :=
  ∑ e, if E.src e ∈ A ∧ E.dst e ∈ A then Q.dist (E.src e) (E.dst e) else 0

variable {S U A B : Finset X}

lemma volume_le (A : Finset X) : volume E A ≤ 2 * Fintype.card J := by
  unfold volume
  refine (sum_le_sum (g := fun _ => 2) (fun i _ => ?_)).trans ?_
  · unfold inc
    split_ifs <;> omega
  · simp [mul_comm]

lemma volume_union (hh : Disjoint A B) : volume E (A ∪ B) = volume E A + volume E B := by
  have he (x : X) : inc (A ∪ B) x = inc A x + inc B x := by
    by_cases ha : x ∈ A
    · simp [inc,ha,disjoint_left.mp hh ha]
    simp [inc,ha]
  unfold volume
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by rw [he,he]; omega

lemma extend (h : A ⊆ B)
    (hx : ∀ x ∈ A, ∀ y ∈ U, G.Adj x y → y ∈ B) :
    volume E A + boundary E U A ≤ volume E B := by
  have hinc (x : X) : inc A x ≤ inc B x := by
    by_cases ha : x ∈ A
    · simp [inc,ha,h ha]
    simp [inc,ha]
  unfold volume boundary
  rw [← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  have h₁ := hinc (E.src e)
  have h₂ := hinc (E.dst e)
  split
  · next he =>
    rcases he with ⟨hu,hv,⟨hs,hd⟩|⟨hs,hd⟩⟩
    · simp [inc,hs,hd,h hs,hx _ hs _ hv (E.adj e)]
    · simp [inc,hs,hd,h hd,hx _ hd _ hu (E.adj e).symm]
  · omega

lemma sparse_cut {k d : ℕ} (hk : 2 * Fintype.card J + 1 < 2^k) (hd : 0 < d)
    (W : ℕ → Finset X) (hm : ∀ i, W i ⊆ W (i+1))
    (hb : ∀ i, ∀ x ∈ W i, ∀ y ∈ U, G.Adj x y → y ∈ W (i+1)) :
    ∃ i < k*d, d * boundary E U (W i) ≤ volume E (W i) :=
  sparse_layer (u := fun i => volume E (W i)) (b := fun i => boundary E U (W i))
    hd (fun i => extend E (hm i) (hb i)) ((Nat.add_le_add_right (volume_le E _) 1).trans_lt hk)

lemma stretch_mono {Q P : SimpleGraph X} (h : Q ≤ P)
    (hc : ∀ x ∈ A, ∀ y ∈ A, Q.Reachable x y) :
    stretch E P A ≤ stretch E Q A := by
  refine sum_le_sum fun e _ => ?_
  split
  · next he => exact (hc _ he.1 _ he.2).dist_anti h
  · exact le_rfl

lemma stretch_split {Q : SimpleGraph X} {r : ℕ}
    (hb : ∀ x ∈ U, ∀ y ∈ U, Q.dist x y ≤ r) :
    stretch E Q U ≤ stretch E Q A + stretch E Q (U \ A) + r * boundary E U A := by
  unfold stretch boundary
  rw [← sum_add_distrib,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  by_cases hu : E.src e ∈ U ∧ E.dst e ∈ U
  · have hh := hb _ hu.1 _ hu.2
    by_cases hs : E.src e ∈ A <;> by_cases hd : E.dst e ∈ A <;>
      simp [hu.1,hu.2,hs,hd,cut,hh]
  · rw [ite_eq_right hu]
    exact Nat.zero_le _

lemma stretch_le {Q : SimpleGraph X} {r : ℕ} (hb : ∀ x ∈ A, ∀ y ∈ A, Q.dist x y ≤ r) :
    stretch E Q A ≤ r * volume E A := by
  unfold stretch volume
  rw [mul_sum]
  refine sum_le_sum fun e _ => ?_
  split
  · next h => simpa [inc,h.1,h.2] using
      (hb _ h.1 _ h.2).trans (show r ≤ r * (1+1) by omega)
  · exact Nat.zero_le _

#print axioms sparse_cut
#print axioms stretch_split
end KiwiLean.R412.Stretch.Cone
