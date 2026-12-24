import KiwiLean.S0047.CriticalHookPieriTransfer
import KiwiLean.S0047.SpechtRowCharacter
import KiwiLean.S0047.CriticalHookPieriFrobenius

/-! Fully normalized, literal Young subgroup and Specht representations in the
two-adjacent-hook restriction. The only external facts used by the integral
coefficient computation are the transported Frobenius and Schur Pieri theorems. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl TauCeti Equiv Equiv.Perm Finset
noncomputable section
open scoped Classical

lemma trivial_row_value {n : ℕ} {μ : YoungDiagram} (t : Tableau n μ) (hr : μ.colLen 0 = 1)
    (g : Equiv.Perm (Fin n)) : (spechtRep t).character g = 1 := by
  have hu : ∀ a b : Fin (μ.colLen 0), a = b := by
    intro a b; apply Fin.ext; have ha := a.isLt; have hb := b.isLt; omega
  let : Subsingleton (Fin n → Fin (μ.colLen 0)) := ⟨fun f h => funext (fun i => hu _ _)⟩
  let : Nonempty (Fin n → Fin (μ.colLen 0)) := ⟨rowWord t⟩
  let : Unique (Fin n → Fin (μ.colLen 0)) := uniqueOfSubsingleton (rowWord t)
  have hdim : Module.finrank ℂ (Specht t) = 1 := by
    have hb := Submodule.finrank_le (spechtSub t).toSubmodule
    have hw : Module.finrank ℂ (WordSpace n (μ.colLen 0)) = 1 := by simp [WordSpace]
    rw [hw] at hb
    have hb2 : Module.finrank ℂ (Specht t) ≤ 1 := hb
    have hp : 0 < Module.finrank ℂ (Specht t) := Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨polytabloid t, mem_cyclic _ _⟩, fun h => polytabloid_ne_zero t (congrArg Subtype.val h)⟩
    omega
  have hg : spechtRep t g = LinearMap.id := by
    apply LinearMap.ext; intro x; apply Subtype.ext; funext w
    change x.val (w ∘ g) = x.val w
    exact congrArg x.val (Subsingleton.elim _ _)
  simp [Representation.character, hg, LinearMap.trace_id, hdim]


lemma actual_column_value {k:ℕ} (h:0<k) (g:Perm (Fin k)) :
    (spechtChar (conjugateHook k 0 h) g:ℂ)=signC g := by
  let t:=partitionTableau (conjugateHook k 0 h)
  rw [spechtChar_eq_word_character _ t g,char_specht_transpose]
  have hw : (partitionDiagram (conjugateHook k 0 h)).rowLen 0=1 := by
    change (hookColumn k h).rowLen 0=1
    rw [hookColumn_row];simp [h]
  rw [trivial_row_value (transposeTableau t) (by rwa [YoungDiagram.colLen_transpose]) g,mul_one]

lemma cast_block_pieri {k r N : ℕ} (e:k+r=N) (ν:Nat.Partition k) (p:Nat.Partition N) :
    (∑a:Perm (Fin k),∑b:Perm (Fin r),spechtChar ν a*
        spechtChar p ((finCongr e).permCongr (finSumPerm a b)))=
    if (YoungDiagram.ofPartition p).InterlacedBy (YoungDiagram.ofPartition ν)
    then (k.factorial:ℤ)*r.factorial else 0 := by
  subst N
  simpa using finite_block_pieri ν p

lemma block_spec {N r:ℕ} (hr:r≤N) (a:PermN (N-r)) (b:PermN r) :
    block hr (a,b)=(finCongr (Nat.sub_add_cancel hr)).permCongr (finSumPerm a b) := rfl

lemma two_hook_delta {N r : ℕ} (h:r<N) (p:Nat.Partition N) :
    (if (YoungDiagram.ofPartition p).InterlacedBy (hookColumn (N-r) (by omega)) then (1:ℂ) else 0)=
    (if p=conjugateHook N r h then 1 else 0)+
      (if r=0 then 0 else if p=conjugateHook N (r-1) ((Nat.sub_le r 1).trans_lt h) then 1 else 0) := by
  have E: (YoungDiagram.ofPartition p).InterlacedBy (hookColumn (N-r) (by omega)) ↔
      p=conjugateHook N r h ∨ (0<r ∧ p=conjugateHook N (r-1) ((Nat.sub_le r 1).trans_lt h)) := by
    rw [YoungDiagram.interlacedBy_iff,←geometric_interlace,column_pieri_indices h _ (YoungDiagram.card_ofPartition p)]
    have inj (q:Nat.Partition N) : YoungDiagram.ofPartition p=YoungDiagram.ofPartition q ↔ p=q :=
      partitionDiagram_injective.eq_iff
    rw [inj,inj]
  have distinct (hr:0<r) : conjugateHook N r h≠conjugateHook N (r-1) ((Nat.sub_le r 1).trans_lt h) := by
    intro eq
    have d:=congrArg (fun q:Nat.Partition N=>(YoungDiagram.ofPartition q).rowLen 0) eq
    simp only [hook_row,ite_true] at d
    omega
  by_cases z:r=0
  · simp [E,z]
  · have rp:0<r:=Nat.pos_of_ne_zero z
    by_cases g:p=conjugateHook N r h
    · have other:p≠conjugateHook N (r-1) ((Nat.sub_le r 1).trans_lt h) := g ▸ distinct rp
      simp [E,g,z,other]
    · simp [E,g,z,rp]

theorem exact_hook_irrep {N r:ℕ} (h:r<N) : IrrepPieri h := by
  intro p
  let k:=N-r
  have hk:0<k := Nat.sub_pos_of_lt h
  let ν:=conjugateHook k 0 hk
  let v : ℂ := (Nat.card (PermN k × PermN r):ℂ)
  have size : v=(k.factorial:ℂ)*r.factorial := by
    simp [v,Nat.card_prod,Nat.card_perm,Nat.card_fin]
  have weight (a:PermN k) (b:PermN r) :
    (spechtCharacter p).val (block h.le (a,b))*lineWeight true a =
     ((spechtChar ν a*spechtChar p ((finCongr (Nat.sub_add_cancel h.le)).permCongr (finSumPerm a b)):ℤ):ℂ) := by
    change (spechtRep (partitionTableau p)).character _ * signC a = _
    rw [block_spec,Int.cast_mul,←spechtChar_eq_word_character p (partitionTableau p),actual_column_value hk a,mul_comm]
  change v⁻¹*(∑g:PermN k × PermN r, (spechtCharacter p).val (block h.le g)*lineWeight true g.1)=_
  rw [Fintype.sum_prod_type]
  simp_rw [weight]
  rw [←Int.cast_sum,←Int.cast_sum,cast_block_pieri]
  change v⁻¹*(((if (YoungDiagram.ofPartition p).InterlacedBy (hookColumn k hk) then (k.factorial:ℤ)*r.factorial else 0):ℤ):ℂ)=_
  rw [←two_hook_delta h p]
  by_cases d:(YoungDiagram.ofPartition p).InterlacedBy (hookColumn k hk)
  · simp only [ite_eq_left d,Int.cast_mul,Int.cast_natCast,←size]
    exact inv_mul_cancel₀ (by dsimp [v];positivity)
  · simp [d]

theorem actual_hook_pieri {m:ℕ} (hm:1≤m) : HookPieri m hm :=
  hook_pieri_from_irreps hm fun _ hr=>exact_hook_irrep (level_bound hm hr)

#print axioms exact_hook_irrep
#print axioms actual_hook_pieri
end
end KiwiLean.S0047.CriticalHook
