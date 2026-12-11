import KiwiLean.ClumsyPacking.AuditA4TorusLower

namespace KiwiLean.AuditA4

def square (m : ℤ) (N : ℕ) : Finset Point := Finset.Ico m ((N:ℤ)-m) ×ˢ Finset.Ico m ((N:ℤ)-m)

theorem mem_square {m : ℤ} {N : ℕ} {p : Point} :
    p∈square m N ↔ (m≤p.1 ∧ p.1<(N:ℤ)-m) ∧ (m≤p.2 ∧ p.2<(N:ℤ)-m) := by
  simp [square]

theorem square_sub {m k : ℤ} {N : ℕ} {p q : Point} (hp : p∈square (m+k) N)
    (hq : InBox k q) : p-q∈square m N := by
  rw [mem_square] at hp ⊢
  have H := abs_le.mp hq.1
  have J := abs_le.mp hq.2
  simp only [Prod.fst_sub,Prod.snd_sub]
  exact ⟨⟨by linarith [hp.1.1,H.2],by linarith [hp.1.2,H.1]⟩,
    ⟨by linarith [hp.2.1,J.2],by linarith [hp.2.2,J.1]⟩⟩

theorem square_lower_margin {u v : ℤ} (h : u≤v) (N : ℕ) : square v N⊆square u N := by
  intro p hp
  rw [mem_square] at hp ⊢
  exact ⟨⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩,
    ⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩⟩

theorem square_add_to_full {k : ℤ} {N : ℕ} {p q : Point} (hp : p∈square k N)
    (hq : InBox k q) : p+q∈square 0 N := by
  have H := square_sub (m:=0) (k:=k) (by simpa using hp)
    (q:= -q) (by simpa [InBox] using hq)
  simpa only [sub_neg_eq_add] using H

theorem square_card (m : ℤ) (N : ℕ) : (square m N).card=(((N:ℤ)-2*m).toNat)^2 := by
  rw [square,Finset.card_product,Int.card_Ico,pow_two]
  rw [show (N:ℤ)-m-m=(N:ℤ)-2*m by ring]

def representatives {N : ℕ} (a : Torus N) : Point := (a.1.val,a.2.val)

theorem representatives_mem {N : ℕ} [NeZero N] (a : Torus N) :
    representatives a ∈ square 0 N := by
  rw [mem_square]
  exact ⟨⟨by exact Int.natCast_nonneg _,by simpa [representatives] using (show (a.1.val:ℤ)<N by exact_mod_cast a.1.val_lt)⟩,
    ⟨by exact Int.natCast_nonneg _,by simpa [representatives] using (show (a.2.val:ℤ)<N by exact_mod_cast a.2.val_lt)⟩⟩

theorem reduce_representatives {N : ℕ} [NeZero N] (a : Torus N) :
    reducePoint N (representatives a)=a := by
  apply Prod.ext <;> simp [representatives,reducePoint]

theorem reduce_square_injOn {N : ℕ} : Set.InjOn (reducePoint N) (square 0 N : Set Point) := by
  intro p hp q hq h
  have HP := mem_square.mp hp
  have HQ := mem_square.mp hq
  have hf := congrArg Prod.fst h
  have hs := congrArg Prod.snd h
  change (p.1:ZMod N)=(q.1:ZMod N) at hf
  change (p.2:ZMod N)=(q.2:ZMod N) at hs
  rw [ZMod.intCast_eq_intCast_iff',Int.emod_eq_of_lt HP.1.1 (by simpa using HP.1.2),
    Int.emod_eq_of_lt HQ.1.1 (by simpa using HQ.1.2)] at hf
  rw [ZMod.intCast_eq_intCast_iff',Int.emod_eq_of_lt HP.2.1 (by simpa using HP.2.2),
    Int.emod_eq_of_lt HQ.2.1 (by simpa using HQ.2.2)] at hs
  exact Prod.ext hf hs

#print axioms reduce_square_injOn
end KiwiLean.AuditA4
