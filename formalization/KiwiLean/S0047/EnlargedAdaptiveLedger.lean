import KiwiLean.S0047.EnlargedAllDenseActual
/-! Unrestricted *physical* signed transfer for an integral allocation: the
short columns can occur anywhere except the two originally reserved columns.
In particular they may use the last two leading columns of a short prefix,
which the earlier eight-leading-column interface prohibited. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns ShortTail ShortTail.Greedy Shape Shape.ArmPacket Contraction Finset
open scoped BigOperators

theorem signed_of_adaptive_allocation {m k r z B:ℕ} (hm:10≤m) (kl:8≤k) (ku:k≤m-2)
    (L:List (ℕ×ℕ)) (two:2≤L.length)
    (first:∀i:Fin L.length,i.val<2→(L.get i).2=0)
    (allow:∀i:Fin L.length,(L.get i).2≤(L.get i).1)
    (budget:B+5+z=(staircase k).card+r%2) (pos:r%2≤z)
    (short:(L.map Prod.snd).sum=r) (cap:∀i∈L.map Prod.snd,i≤4)
    (par:r % 2 = 1 ∨ ∀ j : ℕ, 0 < j → (L.map Prod.snd).count j % 2 = 0)
    (F:Fin L.length→Finset (Fin (Demand.palette m k r).length))
    (demand:∀i:Fin (Demand.palette m k r).length,(univ.filter (fun j=>i∈F j)).card=(Demand.palette m k r).get i)
    (bounded:∀j,(F j).card≤residual L j) (sat:∀j∈occupied L,(F j).card=residual L j)
    (waste:(∑j,(residual L j-(F j).card))=B):
    Both (enlarged m (r/2) (1+r%2) (by omega) (by omega)) (layout (targetReal z L)):=by
  let ys:=L.map Prod.snd;let σ:=armShape (r/2) (1+r%2);let ds:=Demand.palette m k r
  let D:=2*m+2*r+10+(staircase k).colLen 0+σ.colLen 0+(hAdd (staircase k) σ).colLen 0
  obtain ⟨_,S⟩:=arm_of_load checkedShortArmSeeds ys short cap par
  have room:2*σ.colLen 0≤k+1:=by have J:σ.colLen 0≤2:=twoRow_height ..;omega
  have start:∀ p,Masked (bottomLetters k D) (hAdd (staircase k) σ) (layout (bottomReal z (r%2) L F)) p:=by
    rw [packed_initial_layout L F two sat first,pile_short (L.map Prod.snd) cap]
    exact signed_bottom_from_packing L F two sat waste budget pos (BaseCert.all_regular_staircases k kl) σ _ S room
      (by dsimp only [D];omega) (by dsimp only [D];omega) (by dsimp only [D];omega)
  have hits:Counts (bitsOf F) 0 ds:=by
    apply counts_of_each;intro i
    simpa only [Nat.zero_add,bits_mass] using demand i
  have P:=entire_signed_palette (m:=m) (k:=k) (r:=r) (by omega) (by omega) ku (by dsimp only [D];omega)
    (bottomReal z (r%2) L F) (bitsOf F) 0 (bits_bound F) (bits_zero F) hits start
  have arrays:(fun j=>bottomReal z (r%2) L F j+blockLoad (bitsOf F) 0 ds.length j+extra 0 r j)=targetReal z L:=
    loads_partition L F pos bounded allow
  exact congrArg layout arrays ▸ P
#print axioms signed_of_adaptive_allocation
end
end KiwiLean.S0047.ColumnLR
