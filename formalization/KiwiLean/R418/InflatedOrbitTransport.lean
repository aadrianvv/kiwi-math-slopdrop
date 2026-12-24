import KiwiLean.R418.WeightedGraphInflation
import KiwiLean.R418.AdmissibleSetEmbedding

/-! Weighted original decoration orbits inject into literal allowed finite-set orbits.
The induced index action has exactly its old image; the dummy tag makes the lifted
group faithful even when the real colour alphabet is empty. -/
namespace KiwiLean.R418.WeightedGraphInflation
open Finset MulAction
open scoped Pointwise
variable {α β T : Type*}

noncomputable def indexAction (G : Subgroup (Equiv.Perm α)) (w : T→ℕ) (ρ : G→*Equiv.Perm β) :=
  ρ.comp (liftEquiv G w).symm.toMonoidHom

theorem index_range (G : Subgroup (Equiv.Perm α)) (w : T→ℕ) (ρ : G→*Equiv.Perm β) :
    (indexAction G w ρ).range=ρ.range := by
  ext f; exact ⟨fun ⟨u,e⟩=>⟨(liftEquiv G w).symm u,e⟩,fun ⟨g,e⟩=>⟨liftEquiv G w g,by simpa [indexAction] using e⟩⟩

theorem index_commutes (G : Subgroup (Equiv.Perm α)) (w : T→ℕ) (π : α→β) (ρ : G→*Equiv.Perm β)
    (commute : ∀(g:G) x,π (g.val x)=ρ g (π x)) (h : Group G w) (p : Space α w) :
    π (h.val p).1=indexAction G w ρ h (π p.1) := by
  obtain ⟨g,rfl⟩ := (liftEquiv G w).surjective h
  change π (g.val p.1)=ρ ((liftEquiv G w).symm (liftEquiv G w g)) (π p.1)
  rw [MulEquiv.symm_apply_apply]; exact commute g p.1

private def mkOrbit {δ : Type*} [DecidableEq δ] (H : Subgroup (Equiv.Perm δ)) (s : Finset δ) : SetOrbits H δ s.card :=
  Quotient.mk _ ⟨s,rfl⟩

private theorem smulSet_map {δ : Type*} [DecidableEq δ] (H : Subgroup (Equiv.Perm δ)) {n : ℕ}
    (g : H) (s : Set.powersetCard δ n) : (g •s).val=s.val.map g.val.toEmbedding := by
  calc (g •s).val=(g • s.val : Finset δ) := Set.powersetCard.coe_smul (G:=H) (α:=δ) (g:=g) (s:=s)
       _ = _ := by ext x; rw [Finset.mem_smul_finset,Finset.mem_map]; rfl

private def forget {δ : Type*} [DecidableEq δ] (H : Subgroup (Equiv.Perm δ))
    (o : (n : ℕ)×SetOrbits H δ n) : orbitRel.Quotient H (Finset δ) :=
  Quotient.map Subtype.val (by intro a b e; obtain ⟨g,move⟩ := e; exact ⟨g,congrArg Subtype.val move⟩) o.2

/-- The selected allowed n-set orbit is independent of the labelling trick for
injectivity; every equality of coded orbits unpacks to a genuine original group move. -/
theorem inflate_orbits (G : Subgroup (Equiv.Perm α)) (π : α→β) (w : T→ℕ) (pos : ∀t,0<w t) [DecidableEq (Space α w)] :
    ∃E : DecorationGraph.Orbits G T ↪ AdmissibleSets.X (family G w π),
      ∀x,(E x).val.1=DecorationGraph.orbitWt G w x := by
  classical
  let H := Group G w
  let P := family G w π
  let s (q : DecorationGraph.Orbits G T) := inflate w q.out
  let z (q : DecorationGraph.Orbits G T) := mkOrbit H (s q)
  have ok (q : DecorationGraph.Orbits G T) : P.ok (z q).out.val := by
    obtain ⟨h,move⟩ := Quotient.exact (z q).out_eq
    have e : (s q).map h.val.toEmbedding=(z q).out.val := by
      let t : Set.powersetCard (Space α w) (s q).card := ⟨s q,rfl⟩
      have mv : h • t=(z q).out := move
      exact (smulSet_map H h t).symm.trans (congrArg Subtype.val mv)
    exact e ▸ P.translate h _ ⟨q.out,rfl⟩
  let code (q : DecorationGraph.Orbits G T) : AdmissibleSets.X P := ⟨⟨(s q).card,z q⟩,ok q⟩
  refine ⟨⟨code,?_⟩,fun q=>(card_inflate w q.out).trans (DecorationGraph.wt_out G w q)⟩
  intro x y he
  have sets := congrArg (fun z : AdmissibleSets.X P=>forget H z.val) he
  obtain ⟨g,hg⟩ := Quotient.exact sets
  obtain ⟨h,rfl⟩ := (liftEquiv G w).surjective g
  have e : (s y).map ((lifted w h.val).toEmbedding)=s x := by
    ext p
    have m : (liftEquiv G w h) • (s y)=s x := hg
    rw [←m,Finset.mem_map,Finset.mem_smul_finset]; rfl
  exact DecorationGraph.eq_of_out_smul h ((injective w pos) ((equivariant w h.val y.out).symm.trans e))

#print axioms index_range
#print axioms inflate_orbits
end KiwiLean.R418.WeightedGraphInflation
