import KiwiLean.S0047.FiniteListCertificate

/-! Certify distinct classes by ordering on total source energy,
with a partition code as tie breaker. Only adjacent keys are compared. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section

def sortKey (n w : ℕ) (s t : ℤ) (v : List ℕ) : ℕ :=
  (w * (s^2+t^2)).toNat * 2^(n+1) + tenPartCode v

def Entry.key (n : ℕ) (e : Entry) := sortKey n e.weight e.sym e.alt e.rows

theorem checked_of_sort {n : ℕ} {X : Multiset ℕ → ℤ} {L : List Entry}
    (valid : L.all (fun e => decide (Entry.Valid n X e)) = true)
    (sorted : (L.map (Entry.key n)).IsChain (· > ·)) : Checked n X L := by
  have H (e : Entry) (he : e ∈ L) := of_decide_eq_true (List.all_eq_true.mp valid e he)
  refine ⟨H,?_⟩
  let k (c : Multiset ℕ) := sortKey n (classSize n c) (twiceSignedRow true X c)
    (twiceSignedRow false X c) (quickFullRows n c)
  have E : (L.map Entry.cls).map k = L.map (Entry.key n) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro e he
    obtain ⟨v,w,s,t⟩ := H e he
    have V : quickFullRows n e.cls = e.rows := quickFullRows_cut n e.rows v
    simp only [Function.comp_apply,k,Entry.key,w,s,t,V]
  rw [←E] at sorted
  exact List.Nodup.of_map _ (List.isChain_iff_pairwise.mp sorted).nodup

#print axioms checked_of_sort
end
end KiwiLean.S0047.FiniteCore
