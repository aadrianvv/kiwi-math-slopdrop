import KiwiLean.S0047.CriticalHookTabCut
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Skew

/-! Weight tracking in the last-letter restriction of a skew tableau. It is
valid at an arbitrary inner shape, in particular on empty skew diagrams. -/
namespace KiwiLean.S0047.CriticalHook.SkewPieri
open TauCeti Finset
open scoped Classical
noncomputable section
variable {n:ℕ} {a z y:YoungDiagram}

lemma lower_weight (T:BoundedSkewSSYT (n+1) a z) (e:cut T=y) (j:Fin n) :
  (lower T e).weight j=T.weight j.castSucc := by
  simp only [BoundedSkewSSYT.weight_apply,Fin.val_castSucc,SkewSemistandardYoungTableau.content_apply]
  apply congrArg Finset.card;ext v;rcases v with ⟨i,k⟩
  simp only [mem_filter,mem_sdiff,YoungDiagram.mem_cells];constructor
  · rintro ⟨⟨vy,va⟩,eq⟩
    exact ⟨⟨cut_le T (e ▸ vy),va⟩,(lower_at T e (mem_sdiff.mpr ⟨vy,va⟩)).symm.trans eq⟩
  · rintro ⟨⟨vz,va⟩,eq⟩
    have vy:(i,k)∈y:=e ▸ (cut_mem T).mpr ⟨vz,Or.inr (eq ▸ j.isLt)⟩
    exact ⟨⟨vy,va⟩,(lower_at T e (mem_sdiff.mpr ⟨vy,va⟩)).trans eq⟩

lemma top_weight (T:BoundedSkewSSYT (n+1) a z) :
    T.weight (Fin.last n)=z.card-(cut T).card := by
  rw [BoundedSkewSSYT.weight_apply,SkewSemistandardYoungTableau.content_apply]
  have sub : ((z.cells\a.cells).filter (fun v=>T.1 v.1 v.2=(Fin.last n:ℕ)))=(z.cells\(cut T).cells) := by
    ext v;rcases v with ⟨i,j⟩;simp only [mem_filter,mem_sdiff,YoungDiagram.mem_cells,cut_mem,Fin.val_last]
    constructor
    · rintro ⟨⟨vz,va⟩,eq⟩;refine ⟨vz,?_⟩;rintro ⟨_,va'|lt⟩;exact va va';omega
    · rintro ⟨vz,vc⟩;have nv:¬((i,j)∈a ∨ T.1 i j<n):=fun w=>vc ⟨vz,w⟩
      have na:(i,j)∉a:=fun h=>nv (Or.inl h);have nl:¬T.1 i j<n:=fun h=>nv (Or.inr h)
      have bl:=T.entry_lt (mem_sdiff.mpr ⟨vz,na⟩);exact ⟨⟨vz,na⟩,by omega⟩
  rw [sub,Finset.card_sdiff_of_subset (cut_le T)]

abbrev WeightedTabs (a z:YoungDiagram) {k:ℕ} (d:Fin k→ℕ):={T:BoundedSkewSSYT k a z // ∀i,T.weight i=d i}

lemma cut_card (d:Fin (n+1)→ℕ) (T:WeightedTabs a z d) (k:ℕ)
    (sz:z.card=k+d (Fin.last n)) : (cut T.val).card=k := by
  have t:=top_weight T.val;rw [T.property,sz] at t
  have b:=card_le_card (cut_le T.val);change (cut T.val).card≤z.card at b;omega

/-- The bijection already respects exact content in every alphabet slot. -/
def weightedFiber (d:Fin (n+1)→ℕ) (hs:z.InterlacedBy y) (sz:z.card=y.card+d (Fin.last n)) :
    {T:WeightedTabs a z d // cut T.val=y} ≃ WeightedTabs a y (fun i=>d i.castSucc) where
  toFun T:=⟨lower T.val.val T.property,fun i=>(lower_weight T.val.val T.property i).trans (T.val.property i.castSucc)⟩
  invFun T:=by
    let H:=higher hs T.val
    have Hc:cut H=y:=cut_higher hs T.val
    refine ⟨⟨H,?_⟩,Hc⟩;intro i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · rw [top_weight,Hc,sz];omega
    · rw [←lower_weight H Hc]
      have e:lower H Hc=T.val:=(fiber hs).right_inv T.val
      rw [e];exact T.property j
  left_inv t:=by
    apply Subtype.ext;apply Subtype.ext
    change higher hs (lower t.val.val t.property)=t.val.val
    exact congrArg (fun v:{S:BoundedSkewSSYT (n+1) a z // cut S=y}=>v.val) ((fiber hs).left_inv ⟨t.val.val,t.property⟩)
  right_inv t:=by
    apply Subtype.ext;exact (fiber hs).right_inv t.val

#print axioms weightedFiber
end
end KiwiLean.S0047.CriticalHook.SkewPieri
