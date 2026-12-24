module

public import KiwiLean.SpeyerP2bcSupport.P2bComponentChart

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer KiwiLean.Speyer.Structure.Cells Matroid Set
open scoped Classical Topology BigOperators

variable {E : Type} [Fintype E]

theorem terminalBlock_at_iff (M : Matroid E) (x : M.E) (y : E) :
    y∈terminalBlock M (Quotient.mk _ x) ↔
      y=x.val ∨ ∃ C,M.IsCircuit C ∧ y∈C ∧ x.val∈C := by
  constructor
  · rintro ⟨hy,e⟩
    rcases Quotient.exact e with h|h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr h
  · rintro (rfl|⟨C,hC,hy,hx⟩)
    · exact ⟨x.property,rfl⟩
    · exact ⟨hC.subset_ground hy,Quotient.sound (Or.inr ⟨C,hC,hy,hx⟩)⟩

theorem terminalBlock_restrict_at (M : Matroid E) {W : Set E} (hW : alwaysSaturated M W)
    (x : W) :
    terminalBlock (M ↾ W) (Quotient.mk _ ⟨x.val,x.property⟩) =
      terminalBlock M (Quotient.mk _ ⟨x.val,hW.1 x.property⟩) := by
  let i : TerminalIdx M := Quotient.mk _ ⟨x.val,hW.1 x.property⟩
  have noCross (C : Set E) (hC : M.IsCircuit C) (hx : x.val∈C) : C⊆W := by
    by_cases hn : (M.E \ W).Nonempty
    · have H : RankSplit (zRank M) M.E W (M.E \ W) :=
        ⟨⟨x.val,x.property⟩,hn,disjoint_sdiff_right,
          (union_comm _ _).trans (sdiff_union_of_subset hW.1),saturated_rankSplit_compl M hW⟩
      exact (rankSplit_no_crossing_circuit H hC).resolve_right (fun hs=>(hs hx).2 x.property)
    · exact hC.subset_ground.trans (sdiff_eq_empty.mp (not_nonempty_iff_eq_empty.mp hn))
  ext y
  rw [terminalBlock_at_iff,terminalBlock_at_iff]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨C,hC,hy,hx⟩
    exact ⟨C,((restrict_isCircuit_iff hW.1).mp hC).1,hy,hx⟩
  · rintro ⟨C,hC,hy,hx⟩
    have hc : C⊆W := noCross C hC hx
    exact ⟨C,(restrict_isCircuit_iff hW.1).mpr ⟨hC,hc⟩,hy,hx⟩

theorem terminalBlock_restrict_exterior_iff (M : Matroid E) {W : Set E} (hw : alwaysSaturated M W) :
    AllPositiveComponents (M ↾ W) ↔
      ∀ p : TerminalIdx M,terminalBlock M p⊆W →
        0<zCard (terminalBlock M p)-2*zRank M (terminalBlock M p) := by
  constructor
  · intro h p hp
    obtain ⟨x,hx⟩ := terminalBlock_nonempty M p
    have he := terminalBlock_restrict_at M hw (⟨x,hp hx⟩ : W)
    have ep : Quotient.mk (circuitSetoid M) ⟨x,hw.1 (hp hx)⟩=p := hx.choose_spec
    rw [ep] at he
    have e : zRank (M ↾ W) (terminalBlock M p)=zRank M (terminalBlock M p) := by
      simp only [zRank,M.restrict_eRk_eq hp]
    simpa only [he,e] using h (Quotient.mk _ ⟨x,hp hx⟩)
  · intro h p
    induction p using Quotient.inductionOn with
    | _ x =>
      let y : W := ⟨x.val,x.property⟩
      let i : TerminalIdx M := Quotient.mk _ ⟨y.val,hw.1 y.property⟩
      have he := terminalBlock_restrict_at M hw y
      change terminalBlock (M ↾ W) (Quotient.mk _ x)=terminalBlock M i at he
      have hi : terminalBlock M i⊆W := by
        rw [←he]
        exact fun _ h=>h.choose
      have e : zRank (M ↾ W) (terminalBlock M i)=zRank M (terminalBlock M i) := by
        simp only [zRank,M.restrict_eRk_eq hi]
      rw [he,e]
      exact h i hi

#print axioms terminalBlock_restrict_exterior_iff
end KiwiLean.Speyer.Structure.Penultimate
