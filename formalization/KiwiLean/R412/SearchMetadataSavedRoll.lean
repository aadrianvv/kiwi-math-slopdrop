import KiwiLean.R412.SearchMetadataLotteryCast
/-! Unfold a stored equivalence only at the type-independent map equality,
not at a particular, possibly enormous, finite sample space. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
theorem play_saved_roll {U A:Type*}{n m:ℕ}(e:n=m)(roll:CoinField m≃U)(paid:CoinField n≃U)
    (saved:paid=(alignCoins e).trans roll)(src:Word→A)(dst:U→A)
    (same:∀v,src (List.ofFn v)=dst (roll v))(v:CoinField n):src (List.ofFn v)=dst (paid v):=by
  rw [saved]
  exact play_align_roll e roll src dst same v
#print axioms play_saved_roll
end KiwiLean.R412.BitWork
