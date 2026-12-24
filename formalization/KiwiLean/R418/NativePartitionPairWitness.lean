import KiwiLean.R418.NativeHereditaryPartitions
import KiwiLean.R418.SupportedAlgebraicityTransfer
import KiwiLean.R418.OrdinaryRadiiLabelled
import KiwiLean.R418.PointPairWitness

/-! The local two-point principle genuinely follows from a native hereditary spatial
decomposition. Even when ambient block motions enlarge the local group, an actual
local transposition extends by identity and finite local algebraicity is preserved by
the true ambient point stabilizers. This proves it is a weaker remaining input, not a
disguised restatement of the classification. -/
namespace KiwiLean.R418
open Finset OccupiedSetPattern WeightedGraphInflation OmegaShell IntrinsicAlgebraicity
universe u
namespace CanonicalLayers
variable {α:Type u}

def HasPairWitness (G:Subgroup (Equiv.Perm α)) : Prop :=
  ∃x y:α,x≠y ∧ (SwapPair G x y ∨ (Algebraic G x y ∧ Algebraic G y x))

private theorem finite_pair [Nontrivial α] [Finite α] (G:Subgroup (Equiv.Perm α)):HasPairWitness G := by
  obtain ⟨x,y,ne⟩:=exists_pair_ne α
  exact ⟨x,y,ne,Or.inr ⟨(finite_stabilizer_orbit_iff G x y).mp (Set.toFinite _),
    (finite_stabilizer_orbit_iff G y x).mp (Set.toFinite _)⟩⟩

private theorem supported_swap_lifts (G:Subgroup (Equiv.Perm α)) (C:Set α) {x y:C} (sw:SwapPair (supportedGroup G C) x y):
    SwapPair G x.val y.val := by
  obtain ⟨f,xy,yx,fix⟩:=sw
  obtain ⟨g,inside,off⟩:=(supportedGroup_iff G C f.val).mp f.property
  refine ⟨g,(inside x).trans (congrArg Subtype.val xy),(inside y).trans (congrArg Subtype.val yx),?_⟩
  intro t tx ty
  by_cases hc:t∈C
  · let z:C:=⟨t,hc⟩
    exact (inside z).trans (congrArg Subtype.val (fix z (fun h=>tx (congrArg Subtype.val h)) (fun h=>ty (congrArg Subtype.val h))))
  · exact off t hc

private theorem singleton_partition_pair {κ:Type u} [Infinite α] [Finite κ] {G:Subgroup (Equiv.Perm α)}
    (D:InvariantBlockSystem G) (s:Quotient D.val→Option κ) [Finite (Exceptional s)] [∀i,Infinite (SortFibre s i)]
    (raw:OriginalShellMoves D s) (one:∀r,Subsingleton (cells (Quotient.mk D.val) r)) : HasPairWitness G := by
  classical
  let π:=Quotient.mk D.val
  have inj:Function.Injective π:=by
    intro x y he
    let a:cells π (π x):=⟨x,rfl⟩
    let b:cells π (π x):=⟨y,he.symm⟩
    exact congrArg Subtype.val (@Subsingleton.elim _ (one _) a b)
  rcases isEmpty_or_nonempty κ with empty|ne
  · let : IsEmpty κ:=empty
    have ex (b:Quotient D.val):s b=none:=by cases e:s b with
      | none => rfl
      | some x => exact isEmptyElim x
    let f (x:α):Exceptional s:=⟨π x,ex _⟩
    exact ((not_infinite_iff_finite.mpr (Finite.of_injective f (fun x y h=>inj (congrArg Subtype.val h)))) (inferInstance : Infinite α)).elim
  · let i:κ:=Classical.choice ne
    obtain ⟨a,b,ab⟩:=exists_pair_ne (SortFibre s i)
    let x:=a.val.out; let y:=b.val.out
    have xa:π x=a.val:=a.val.out_eq
    have yb:π y=b.val:=b.val.out_eq
    have xy:x≠y:=fun e=>ab (Subtype.ext (xa.symm.trans ((congrArg π e).trans yb)))
    obtain ⟨g,on,off⟩:=raw i (Equiv.swap a b)
    have move {t:α} (q:SortFibre s i) (eq:π t=q.val):π (g.val t)=(Equiv.swap a b q).val:=by
      have h:s (π t)=some i:=(congrArg s eq).trans q.property
      exact (on t h).trans (congrArg (fun z=>((Equiv.swap a b) z).val) (Subtype.ext eq))
    refine ⟨x,y,xy,Or.inl ⟨g,inj ((move a xa).trans ((congrArg Subtype.val (Equiv.swap_apply_left a b)).trans yb.symm)),
      inj ((move b yb).trans ((congrArg Subtype.val (Equiv.swap_apply_right a b)).trans xa.symm)),?_⟩⟩
    intro t tx ty
    by_cases inSort:s (π t)=some i
    · let q:SortFibre s i:=⟨π t,inSort⟩
      have qa:q≠a:=fun h=>tx (inj ((congrArg Subtype.val h).trans xa.symm))
      have qb:q≠b:=fun h=>ty (inj ((congrArg Subtype.val h).trans yb.symm))
      exact inj ((move q rfl).trans (congrArg Subtype.val (Equiv.swap_apply_of_ne_of_ne qa qb)))
    · exact inj (Quotient.sound (off t inSort))

/-- The nonrecursive pair alternative can be obtained from the full decomposition,
but not a single infinite subpartition or choice of coordinates appears in its output. -/
theorem native_partition_has_pair {G:Subgroup (Equiv.Perm α)} (H:HereditaryNativePartition G) :
    Nontrivial α→HasPairWitness G := by
  induction H with
  | finite G =>
    intro h; let : Nontrivial _:=h; exact finite_pair G
  | @step X κ _ G D s _ _ _ raw children ih =>
    intro nt
    let : Nontrivial X:=nt
    rcases finite_or_infinite X with f|inf
    · let : Finite X:=f; exact finite_pair G
    let : Infinite X:=inf
    by_cases available:∃r,Nontrivial (cells (Quotient.mk D.val) r)
    · obtain ⟨r,nontr⟩:=available
      obtain ⟨x,y,ne,alt⟩:=ih r nontr
      refine ⟨x.val,y.val,fun h=>ne (Subtype.ext h),?_⟩
      rcases alt with sw|⟨a,b⟩
      · exact Or.inl (supported_swap_lifts _ _ sw)
      · have fin:=(entire_tuple_of_ordinary_radii (children r).ordinary_radii).1
        exact Or.inr ⟨algebraic_ambient_of_supported D r fin x y a,algebraic_ambient_of_supported D r fin y x b⟩
    · apply singleton_partition_pair D s raw
      intro r
      rcases subsingleton_or_nontrivial (cells (Quotient.mk D.val) r) with h|h
      · exact h
      · exact (available ⟨r,h⟩).elim

#print axioms native_partition_has_pair
end CanonicalLayers
end KiwiLean.R418
