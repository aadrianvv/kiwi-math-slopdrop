import KiwiLean.S0047.FiniteFastCharacter

/-! A single character recurrence step with previously verified
children. The check enumerates every possible rim endpoint. -/
namespace KiwiLean.S0047
open Finset YoungDiagram OAI.Saxl OAI.Saxl.Columns

def ChildLookup (u : List ℕ) (k : ℕ) (L : List (List ℕ × ℤ)) (x : ℤ) :=
  (∀ a ∈ List.range u.length, ∀ b ∈ List.range u.length, rimEndpoint u k a b →
    (L.lookup (stripRowsAt u k a b)).isSome) ∧
  listRim (fun v => (L.lookup v).getD 0) u k = x

instance (u : List ℕ) (k : ℕ) (L : List (List ℕ × ℤ)) (x : ℤ) : Decidable (ChildLookup u k L x) := by
  unfold ChildLookup
  infer_instance

private theorem from_lookup {s v : List ℕ} {L : List (List ℕ × ℤ)}
    (known : ∀ t ∈ L, directEndpoint t.1 s = t.2)
    (hit : (L.lookup v).isSome) : directEndpoint v s = (L.lookup v).getD 0 := by
  induction L with
  | nil => simp at hit
  | cons t L ih =>
    obtain ⟨w,z⟩ := t
    by_cases h : v = w
    · subst v
      simpa using known (w,z) List.mem_cons_self
    have same : ((w,z)::L).lookup v = L.lookup v := by
      simp [List.lookup,show (v == w) = false from beq_eq_false_iff_ne.mpr h]
    rw [same] at hit ⊢
    exact ih (fun t ht => known t (List.mem_cons_of_mem _ ht)) hit

theorem certified_endpoint {u s : List ℕ} {k : ℕ} {x : ℤ}
    (L : List (List ℕ × ℤ)) (size : 10 < (k::s).sum ∧ k ≠ 1)
    (check : ChildLookup u k L x)
    (known : ∀ t ∈ L, directEndpoint t.1 s = t.2) : directEndpoint u (k::s) = x := by
  have ne : k::s ≠ List.replicate (k::s).sum 1 := by
    intro E
    have H : k ∈ List.replicate (k::s).sum 1 := E ▸ List.mem_cons_self
    exact size.2 (List.eq_of_mem_replicate H)
  rw [directEndpoint.eq_def,ite_eq_right (not_le.mpr size.1),ite_eq_right ne]
  obtain ⟨hits,eq⟩ := check
  apply Eq.trans _ eq
  unfold listRim
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  by_cases e : rimEndpoint u k a b
  · rw [ite_eq_left e,ite_eq_left e]
    exact congrArg ((-1:ℤ)^(b-a)*·) (from_lookup known (hits a ha b hb e))
  rw [ite_eq_right e,ite_eq_right e]

#print axioms certified_endpoint
end KiwiLean.S0047
