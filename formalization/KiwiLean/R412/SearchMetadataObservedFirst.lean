import KiwiLean.R412.SearchMetadataObservedPair
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open PrivateGrid
theorem offered_pair_eq (n:ℕ) {l:RunBill} {a:Guarded (DiskFrame×Fraction)} {k:ℕ} (e:l=(a,k)):
    offerView n l.1=offerView n a := by rw [e]
#print axioms offered_pair_eq
end KiwiLean.R412.BitWork
