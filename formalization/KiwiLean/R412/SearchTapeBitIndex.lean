import KiwiLean.R412.SearchTapeCoinBank

/-! Ordinal view of a genuine Boolean word of the stated length. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
def indexBits (a:Word) {n:ℕ} (h:a.length=n) (i:Fin n):Bool:=a.get (i.cast h.symm)
theorem indexBits_full (a:Word) {n:ℕ} (h:a.length=n) : List.ofFn (indexBits a h)=a := by
  subst n;exact List.ofFn_get a

#print axioms indexBits_full
end KiwiLean.R412.BitWork
