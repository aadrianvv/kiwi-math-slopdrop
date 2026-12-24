import KiwiLean.R412.SearchTapeOutputViews
/-! Observe successful, unsuccessful and retrying values but never force a metered computation. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open PrivateGrid
abbrev RunBill := Guarded (DiskFrame×Fraction)×ℕ
def ObservedPair (n:ℕ) (l r:RunBill):Prop := offerView n l.1=offerView n r.1
theorem ObservedPair.from_fee (n:ℕ) (l r:RunBill) (fee:ℕ) (e:l=(r.1,fee)):
    ObservedPair n l r := by rw [ObservedPair,e]
theorem ObservedPair.through (n:ℕ) (l r s:RunBill) (a:ObservedPair n l r) (b:r=s):
    offerView n l.1=offerView n s.1 := b ▸ a
#print axioms ObservedPair.from_fee
#print axioms ObservedPair.through
end KiwiLean.R412.BitWork
