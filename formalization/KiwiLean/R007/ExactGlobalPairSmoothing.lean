import KiwiLean.R007.ExactGlobalSmoothing
import KiwiLean.R007.ExactPairSeed

/-! Anti-concentration for *both* independent, genuine, fixed-area
partitions. A single size-t injection in the first partition improves
both the row and reversed-column families at every positive cut,
including when the two Durfee sides differ. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Seed

def bothCuts (b c : ℕ → ℕ) (u v : DurfeeCode) : Prop :=
  (∀ k ≤ min u.d v.d, k*v.d+cappedMass k v.counts.1+b k ≤ k*u.d+cappedMass k u.counts.1) ∧
  (∀ k ≤ min u.d v.d, k*u.d+cappedMass k u.counts.2+c k ≤ k*v.d+cappedMass k v.counts.2)

theorem ordered_iff_both {n : ℕ} (u v : atArea n) :
    Dominates u.val.shape v.val.shape ↔ bothCuts (fun _ => 0) (fun _ => 0) u.val v.val := by
  rcases u with ⟨⟨d,x⟩,hx⟩
  rcases v with ⟨⟨e,y⟩,hy⟩
  have E : sizeOfArrays d x = sizeOfArrays e y := hx.trans hy.symm
  simpa only [bothCuts,Nat.add_zero] using pair_common_capped x y E

theorem pair_shift {d : ℕ} (pd : 0 < d) (x : ArrayPair d) (v : DurfeeCode) (t : ℕ)
    (b c B C : ℕ → ℕ) (B0 : B 0 = 0) (C0 : C 0 = 0)
    (bB : ∀ k, B k ≤ b k+t) (cC : ∀ k, C k ≤ c k+t) :
    bothCuts b c ⟨d,place pd x t (Fin.last t)⟩ v →
      bothCuts B C ⟨d,place pd x t 0⟩ v := by
  rintro ⟨h1,h2⟩
  constructor
  · intro k hk
    cases k with
    | zero => simp [B0,cappedMass]
    | succ k =>
      have A := h1 (k+1) hk
      change (k+1)*v.d + cappedMass (k+1) v.counts.1 + b (k+1) ≤
        (k+1)*d+cappedMass (k+1) (place pd x t (Fin.last t)).1 at A
      change _ ≤ (k+1)*d+cappedMass (k+1) (place pd x t 0).1
      rw [(place_caps _ _ _ _ k).1] at A ⊢
      simp only [Fin.val_last,Fin.val_zero,Nat.sub_self,Nat.sub_zero,Nat.add_zero] at A ⊢
      have hh := bB (k+1)
      omega
  · intro k hk
    cases k with
    | zero => simp [C0,cappedMass]
    | succ k =>
      have A := h2 (k+1) hk
      change (k+1)*d+cappedMass (k+1) (place pd x t (Fin.last t)).2 + c (k+1) ≤ _ at A
      change (k+1)*d+cappedMass (k+1) (place pd x t 0).2 + C (k+1) ≤ _
      rw [(place_caps _ _ _ _ k).2] at A ⊢
      simp only [Fin.val_last,Fin.val_zero,Nat.add_zero] at A ⊢
      have hh := cC (k+1)
      omega

theorem global_pair_barrier_count {m : ℕ} (hm : 0 < m) (t : ℕ)
    (b c B C : ℕ → ℕ) (B0 : B 0 = 0) (C0 : C 0 = 0)
    (bB : ∀k, B k ≤ b k+t) (cC : ∀k, C k ≤ c k+t) :
    Nat.card {z : atArea (m+t) × atArea (m+t) // bothCuts b c z.1.val z.2.val}
      + Nat.card (Nat.Partition m) * Nat.card (Nat.Partition (m+t)) ≤
    Nat.card {z : atArea (m+t) × atArea (m+t) // bothCuts B C z.1.val z.2.val}
      + Nat.card (Nat.Partition (m+t)) * Nat.card (Nat.Partition (m+t)) := by
  classical
  let : Finite (atArea m) := finite_atArea m
  let : Finite (atArea (m+t)) := finite_atArea (m+t)
  let f := Prod.map (lift hm t (Fin.last t)) (id : atArea (m+t) → _)
  let g := Prod.map (lift hm t 0) (id : atArea (m+t) → _)
  have E := transfer_count f g ((lift_inj ..).prodMap Function.injective_id)
    ((lift_inj ..).prodMap Function.injective_id)
    (fun z => bothCuts b c z.1.val z.2.val) (fun z => bothCuts B C z.1.val z.2.val)
    (fun z => pair_shift (positive_side hm z.1) z.1.val.counts z.2.val t b c B C B0 C0 bB cC)
  simpa only [Nat.card_prod,←Nat.card_congr (codesAtSize m),←Nat.card_congr (codesAtSize (m+t))] using E

#print axioms ordered_iff_both
#print axioms global_pair_barrier_count
end KiwiLean.R007.Switch.Seed
