import KiwiLean.R418.ActualOrbitExtension

/-! R418 §4: count unordered marker sets on actual G-orbits, keeping the
permanent pads ordered. There is deliberately no factor (l!) for markers. -/
namespace KiwiLean.R418

open Finset
open scoped Pointwise

variable {α G W : Type*} [Group G] [MulAction G α] [DecidableEq α]

/-- If marked N-sets distinguish a family W modulo transport, then it has
at most f_N N^b (N choose l) elements, even though no set has a canonical
ordering. The choices in the proof are *one transport per set*, not a
numbering compatible with the group action. -/
theorem marked_set_count {N b l : ℕ} [Finite (SetOrbits G α N)]
    (under : W → Set.powersetCard α N) (pad : W → Fin b → α)
    (marks : W → Set.powersetCard α l)
    (pin : ∀ w i, pad w i ∈ (under w).val)
    (minside : ∀ w, (marks w).val ⊆ (under w).val)
    (distinguish : ∀ x y (g : G), g • under x = under y → (∀ i, g • pad x i = pad y i) →
      g • marks x = marks y → x = y) :
    Nat.card W ≤ Nat.card (SetOrbits G α N) * N^b * N.choose l := by
  classical
  let O := SetOrbits G α N
  let : Fintype O := Fintype.ofFinite _
  let Q (x : W) : O := Quotient.mk _ (under x)
  have pick (x : W) : ∃ g : G, g • under x = (Q x).out := by
    have H : Quotient.mk (MulAction.orbitRel G (Set.powersetCard α N)) (Q x).out =
        Quotient.mk _ (under x) := (Q x).out_eq
    exact Quotient.exact H
  choose tr htr using pick
  let P (q : O) := (Fin b → ↑q.out.val) × ↑(q.out.val.powersetCard l)
  have encPad (x : W) (i : Fin b) : tr x • pad x i ∈ (Q x).out.val := by
    rw [← htr, Set.powersetCard.coe_smul]
    exact Finset.smul_mem_smul_finset (pin x i)
  have encMark (x : W) : (tr x • marks x).val ∈ (Q x).out.val.powersetCard l := by
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_,(tr x • marks x).property⟩
    rw [← htr,Set.powersetCard.coe_smul,Set.powersetCard.coe_smul]
    exact Finset.smul_finset_subset_smul_finset (minside x)
  let code (x : W) : Σ q : O, P q := ⟨Q x,
    ⟨fun i => ⟨tr x • pad x i,encPad x i⟩,⟨(tr x • marks x).val,encMark x⟩⟩⟩
  have inj : Function.Injective code := by
    intro x y he
    have hs : tr x • under x = tr y • under y := (htr x).trans
      ((congrArg (fun z : Σ q : O, P q => z.1.out) he).trans (htr y).symm)
    have hp (i : Fin b) : tr x • pad x i = tr y • pad y i :=
      congrArg (fun z : Σ q : O, P q => (z.2.1 i).val) he
    have hm : tr x • marks x = tr y • marks y :=
      Subtype.ext (congrArg (fun z : Σ q : O, P q => z.2.2.val) he)
    apply distinguish x y ((tr y)⁻¹ * tr x)
    · rw [mul_smul,hs,inv_smul_smul]
    · intro i
      rw [mul_smul,hp,inv_smul_smul]
    · rw [mul_smul,hm,inv_smul_smul]
  have fibre (q : O) : Nat.card (P q) = N^b * N.choose l := by
    dsimp only [P]
    rw [Nat.card_prod,Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card,
      Fintype.card_coe,Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_powersetCard,q.out.property]
  calc Nat.card W ≤ Nat.card (Σ q : O, P q) := Nat.card_le_card_of_injective code inj
       _ = Nat.card O * (N^b * N.choose l) := by
         rw [Nat.card_sigma]
         simp only [fibre,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card,Nat.cast_id]
       _ = _ := (Nat.mul_assoc _ _ _).symm

end KiwiLean.R418
