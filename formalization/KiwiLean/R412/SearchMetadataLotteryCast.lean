import KiwiLean.R412.SearchTapeCoinAlign
/-! Change a bit-field width by ordinary equality without changing the order of its bits. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
theorem play_align {A:Type*}{n m:ℕ}(e:n=m)(src:Word→A)(dst:CoinField m→A)(same:∀v,src (List.ofFn v)=dst v)(v:CoinField n):
    src (List.ofFn v)=dst (alignCoins e v):=by
  rw [← alignBits e v]
  exact same (alignCoins e v)
theorem play_align_roll {U A:Type*}{n m:ℕ}(e:n=m)(roll:CoinField m≃U)(src:Word→A)(dst:U→A)
    (same:∀v,src (List.ofFn v)=dst (roll v))(v:CoinField n):
    src (List.ofFn v)=dst (((alignCoins e).trans roll) v):=play_align e src (fun u=>dst (roll u)) same v
#print axioms play_align_roll
#print axioms play_align
end KiwiLean.R412.BitWork
