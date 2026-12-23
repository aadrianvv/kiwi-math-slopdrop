import KiwiLean.S0047.SparseMN

/-! Fixed points can be outsourced to the exact identity degree, so a character at a permutation
of support k never recurses on any of its n−k fixed points. -/
namespace KiwiLean.S0047
open Finset YoungDiagram

def padCycles (n : ℕ) (u : List ℕ) := u ++ List.replicate (n-u.sum) 1

@[simp] theorem sum_padCycles {n : ℕ} (u : List ℕ) (hu : u.sum ≤ n) : (padCycles n u).sum = n := by
  simp [padCycles,List.sum_replicate]; omega

def mnWithIdentity (D : List ℕ → ℤ) (u : List ℕ) : List ℕ → ℤ
  | [] => D u
  | k::c => ∑ v ∈ sparseLower u (u.sum-k), rowRimWeight u v * mnWithIdentity D v c

theorem mnWithIdentity_sound (D : List ℕ → ℤ)
    (hd : ∀ u, validRows u u.sum u.sum → D u = mnRows u (List.replicate u.sum 1))
    (u c : List ℕ) (hu : validRows u u.sum u.sum) (hc : c.sum ≤ u.sum) :
    mnWithIdentity D u c = mnRows u (padCycles u.sum c) := by
  induction c generalizing u with
  | nil => simpa [mnWithIdentity,padCycles] using hd u hu
  | cons k c ih =>
    have hk : k+c.sum≤u.sum := by simpa only [List.sum_cons] using hc
    have hc' : c.sum≤u.sum-k := by omega
    let tail := padCycles (u.sum-k) c
    have he : tail.sum = u.sum-k := sum_padCycles _ hc'
    have hz : padCycles u.sum (k::c) = k::tail := by
      simp only [padCycles,tail,List.sum_cons,List.cons_append]
      rw [show u.sum - (k+c.sum) = u.sum-k-c.sum by omega]
    rw [hz,mnWithIdentity,mnRows_eq_sparse _ _ _ (by simpa only [he, Nat.add_sub_of_le (by omega : k ≤ u.sum)] using hu),he]
    apply sum_congr rfl
    intro v hv
    have hh : validRows v (u.sum-k) (u.sum-k) := (mem_filter.mp hv).2.1
    have hvv : v.sum=u.sum-k := hh.1
    have h := ih v (by simpa only [hvv] using hh) (by omega)
    rw [h,hvv]

#print axioms mnWithIdentity_sound
end KiwiLean.S0047
