import KiwiLean.R412.SearchTapeCoinBank
import KiwiLean.R412.SearchTapeBitIndex

/-! No product-coin oracle: finite candidate packets of *different*
widths are concatenated consecutively.  This exact physical encoding, not
an arbitrary enumeration of the Cartesian product, preserves uniformity. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
variable {I:Type} {s:ℕ}
def packRound {w:I→ℕ} (u:∀i,CoinField (w i)) (ids:List I):Word:=ids.flatMap (fun i=>List.ofFn (u i))
theorem packRound_length (w:I→ℕ) (u:∀i,CoinField (w i)) (ids:List I):
    (packRound u ids).length=(ids.map w).sum:=by
  induction ids with
  | nil=>rfl
  | cons i r h=>simp only [packRound,List.flatMap_cons,List.length_append,List.length_ofFn,List.map_cons,List.sum_cons] at h ⊢
                rw [h]
theorem packRound_member {w:I→ℕ} (u v:∀i,CoinField (w i)) (ids:List I) (h:packRound u ids=packRound v ids)
    {i:I} (hi:i∈ids):u i=v i:=by
  induction ids with
  | nil=>contradiction
  | cons a r ih=>
    change List.ofFn (u a)++packRound u r=List.ofFn (v a)++packRound v r at h
    have splitBits:=congrArg (fun t=>(popField (w a) t).1) h
    have U:=popField_prefix (List.ofFn (u a)) (packRound u r)
    have V:=popField_prefix (List.ofFn (v a)) (packRound v r)
    simp only [List.length_ofFn] at U V
    change (popField (w a) _).1=(popField (w a) _).1 at splitBits
    rw [U,V] at splitBits
    rcases List.mem_cons.mp hi with rfl|ir
    · simpa using congrArg Prod.fst splitBits
    exact ih (congrArg Prod.snd splitBits) ir

/-- Domain and codomain both have size two to the *sum* of actual
candidate widths; this is proof-only. The algorithm consumes the plain
list of Boolean bits and splits it by simple counters. -/
noncomputable def flatRound (w:Fin s→ℕ): (∀i,CoinField (w i)) ≃ CoinField ((List.ofFn w).sum):=by
  let n:=(List.ofFn w).sum;let f (u:∀i,CoinField (w i)):CoinField n:=indexBits (packRound u (List.finRange s)) (by
    rw [packRound_length,←List.ofFn_eq_map])
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩)
  · intro a b eq
    have same:packRound a (List.finRange s)=packRound b (List.finRange s):=
      (indexBits_full _ _).symm.trans ((congrArg List.ofFn eq).trans (indexBits_full _ _))
    exact funext fun i=>packRound_member a b _ same (List.mem_finRange i)
  rw [Fintype.card_pi]
  simp only [CoinField,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Finset.prod_pow_eq_pow_sum,List.sum_ofFn]
theorem flatRound_forward (w:Fin s→ℕ) (u:∀i,CoinField (w i)):
    List.ofFn (flatRound w u)=packRound u (List.finRange s):=by
  have h:(packRound u (List.finRange s)).length=(List.ofFn w).sum:=by rw [packRound_length,←List.ofFn_eq_map]
  exact indexBits_full _ h

#print axioms packRound_member
#print axioms flatRound_forward
end KiwiLean.R412.BitWork
