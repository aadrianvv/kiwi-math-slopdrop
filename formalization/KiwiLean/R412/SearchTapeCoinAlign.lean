import KiwiLean.R412.SearchRawFairWords
/-! Preserve every input bit under a proof-only change of the saved word count. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R412.BitWork
def alignCoins {a b:ℕ} (e:a=b):CoinField a≃CoinField b:=by subst b;exact Equiv.refl _
theorem alignBits {a b:ℕ} (e:a=b) (v:CoinField a):List.ofFn (alignCoins e v)=List.ofFn v:=by subst b;rfl
end KiwiLean.R412.BitWork
#print axioms KiwiLean.R412.BitWork.alignBits
