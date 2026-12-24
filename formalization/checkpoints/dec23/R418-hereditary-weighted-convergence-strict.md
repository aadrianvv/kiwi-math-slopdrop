# R418: actual weighted orbit transfer across arbitrary hereditary rank

Given a genuine equivariant partition with finitely many block orbits, the actual weighted decoration series at any positive radius is summable from the independent supported-action radii and the index-action ordinary disk. No coordinated lifts or global cardinal estimates are assumed. Finite-height hereditary application is proved by induction over actual groups. Literal ordinary sharp set growth and the unlabelled original-quotient reduction are checked separately; no unrestricted Cameron badge or HereditaryNativePartition existence is claimed.

UTF-8 restore paths under `formalization/`, with one trailing newline per source. Witnessed strict Lean 4.35.0 replay; sources, emitted objects, receipts are paired by digest.

```json
{
  "flags": [
    "-j1",
    "-DwarningAsError=true",
    "--error=hasSorry"
  ],
  "results": [
    {
      "module": "OrdinaryRadii",
      "source_sha256": "b24a4e4191a658f7363aa7a29496b4169f3c62e557bfce4247f8b16f23fae485",
      "object_sha256": "5bd163e868334720bff40a6ef351abc551bd07e2847083d1c6d6cbe0b6213706",
      "strict_log": "START=2026-12-23T02:52:25Z\nb24a4e4191a658f7363aa7a29496b4169f3c62e557bfce4247f8b16f23fae485  KiwiLean/R418/OrdinaryRadii.lean\nEXIT=0\nEND=2026-12-23T02:52:31Z\nb24a4e4191a658f7363aa7a29496b4169f3c62e557bfce4247f8b16f23fae485  KiwiLean/R418/OrdinaryRadii.lean\n5bd163e868334720bff40a6ef351abc551bd07e2847083d1c6d6cbe0b6213706  .lake/build/lib/lean/KiwiLean/R418/OrdinaryRadii.olean\n"
    },
    {
      "module": "FiniteSpectralBudget",
      "source_sha256": "198cdcdc0701cd4f644dea6f3ea990b05992ac600e2d71594292db9b3eb2ff2a",
      "object_sha256": "43baab0a16e4f14bfab7bac9b7c7e465aa92ea531fea5f14dfdd49d84fd5aad8",
      "strict_log": "START=2026-12-23T02:54:14Z\n198cdcdc0701cd4f644dea6f3ea990b05992ac600e2d71594292db9b3eb2ff2a  KiwiLean/R418/FiniteSpectralBudget.lean\n'KiwiLean.R418.admissible_block_embedding' depends on axioms: [propext, Classical.choice, Quot.sound]\n'KiwiLean.R418.finite_spectral_budget' depends on axioms: [propext, Classical.choice, Quot.sound]\nEXIT=0\nEND=2026-12-23T02:54:17Z\n198cdcdc0701cd4f644dea6f3ea990b05992ac600e2d71594292db9b3eb2ff2a  KiwiLean/R418/FiniteSpectralBudget.lean\n43baab0a16e4f14bfab7bac9b7c7e465aa92ea531fea5f14dfdd49d84fd5aad8  .lake/build/lib/lean/KiwiLean/R418/FiniteSpectralBudget.olean\n"
    },
    {
      "module": "SupportedBlockActions",
      "source_sha256": "7d9c6bec88f0ec32c2bc27c0363ea0a62a1c3ef88863aec99a79bd4e05c35543",
      "object_sha256": "bcdf527351932fa9692033a2c54ded70bdcd2150e827fbbe18d38e1fa553ab82",
      "strict_log": "START=2026-12-23T02:57:41Z\n7d9c6bec88f0ec32c2bc27c0363ea0a62a1c3ef88863aec99a79bd4e05c35543  KiwiLean/R418/SupportedBlockActions.lean\n'KiwiLean.R418.WeightedGraphInflation.supportedGroup_iff' depends on axioms: [propext, Classical.choice, Quot.sound]\n'KiwiLean.R418.WeightedGraphInflation.supportedGroup_closed' depends on axioms: [propext, Classical.choice, Quot.sound]\nEXIT=0\nEND=2026-12-23T02:57:45Z\n7d9c6bec88f0ec32c2bc27c0363ea0a62a1c3ef88863aec99a79bd4e05c35543  KiwiLean/R418/SupportedBlockActions.lean\nbcdf527351932fa9692033a2c54ded70bdcd2150e827fbbe18d38e1fa553ab82  .lake/build/lib/lean/KiwiLean/R418/SupportedBlockActions.olean\n"
    },
    {
      "module": "SupportedDecorationPalette",
      "source_sha256": "52a9d153ee0fe7f9639920113d7eeb04324b2da686b27db4e7c18ef188e27067",
      "object_sha256": "6d46d72420f22d3e1121bd833ef52261e52034dd7ea8739c44361ac0a1bdcc8e",
      "strict_log": "START=2026-12-23T02:59:59Z\n52a9d153ee0fe7f9639920113d7eeb04324b2da686b27db4e7c18ef188e27067  KiwiLean/R418/SupportedDecorationPalette.lean\n'KiwiLean.R418.WeightedGraphInflation.local_palette_embedding' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\nEXIT=0\nEND=2026-12-23T03:00:21Z\n52a9d153ee0fe7f9639920113d7eeb04324b2da686b27db4e7c18ef188e27067  KiwiLean/R418/SupportedDecorationPalette.lean\n6d46d72420f22d3e1121bd833ef52261e52034dd7ea8739c44361ac0a1bdcc8e  .lake/build/lib/lean/KiwiLean/R418/SupportedDecorationPalette.olean\n"
    },
    {
      "module": "InflatedOrbitTransport",
      "source_sha256": "3166e922730f3454def68f6353befa969c771aeba2ae8f60692eab57c39ab04c",
      "object_sha256": "7b586665aaacbad059597d5bd0f788e917c2f07801da2e836eed51164eef3958",
      "strict_log": "START=2026-12-23T03:02:43Z\n3166e922730f3454def68f6353befa969c771aeba2ae8f60692eab57c39ab04c  KiwiLean/R418/InflatedOrbitTransport.lean\n'KiwiLean.R418.WeightedGraphInflation.index_range' depends on axioms: [propext, Classical.choice, Quot.sound]\n'KiwiLean.R418.WeightedGraphInflation.inflate_orbits' depends on axioms: [propext, Classical.choice, Quot.sound]\nEXIT=0\nEND=2026-12-23T03:02:48Z\n3166e922730f3454def68f6353befa969c771aeba2ae8f60692eab57c39ab04c  KiwiLean/R418/InflatedOrbitTransport.lean\n7b586665aaacbad059597d5bd0f788e917c2f07801da2e836eed51164eef3958  .lake/build/lib/lean/KiwiLean/R418/InflatedOrbitTransport.olean\n"
    },
    {
      "module": "RelativeDecorationSeries",
      "source_sha256": "b0ab8fd6012986736d0412d4206b099e61ea26c8e92e1cf9251399d6a02653b1",
      "object_sha256": "01fc0335265e7b929c4b5143f665609e3159a5db5b580a7819906dc63b484897",
      "strict_log": "START=2026-12-23T03:03:20Z\nb0ab8fd6012986736d0412d4206b099e61ea26c8e92e1cf9251399d6a02653b1  KiwiLean/R418/RelativeDecorationSeries.lean\n'KiwiLean.R418.relative_decoration_series' depends on axioms: [propext, Classical.choice, Quot.sound]\n'KiwiLean.R418.OmegaPartitionedAction.hasOrdinaryRadii' depends on axioms: [propext, Classical.choice, Quot.sound]\nEXIT=0\nEND=2026-12-23T03:03:23Z\nb0ab8fd6012986736d0412d4206b099e61ea26c8e92e1cf9251399d6a02653b1  KiwiLean/R418/RelativeDecorationSeries.lean\n01fc0335265e7b929c4b5143f665609e3159a5db5b580a7819906dc63b484897  .lake/build/lib/lean/KiwiLean/R418/RelativeDecorationSeries.olean\n"
    },
    {
      "module": "OrdinaryRadiiSetRate",
      "source_sha256": "2ce238747ae74718234899a30f52778cdba22562d26132f52989977b2d27c74e",
      "object_sha256": "e02e30ce9e1429b64e98f2659abc345a033a01c9a84a4f9164905cdacde27c18",
      "strict_log": "START=2026-12-23T02:58:44Z\n2ce238747ae74718234899a30f52778cdba22562d26132f52989977b2d27c74e  KiwiLean/R418/OrdinaryRadiiSetRate.lean\n'KiwiLean.R418.set_levels_finite_of_ordinary_radii' depends on axioms: [propext, Classical.choice, Quot.sound]\n'KiwiLean.R418.set_root_limit_of_ordinary_radii' depends on axioms: [propext, Classical.choice, Quot.sound]\nEXIT=0\nEND=2026-12-23T02:58:54Z\n2ce238747ae74718234899a30f52778cdba22562d26132f52989977b2d27c74e  KiwiLean/R418/OrdinaryRadiiSetRate.lean\ne02e30ce9e1429b64e98f2659abc345a033a01c9a84a4f9164905cdacde27c18  .lake/build/lib/lean/KiwiLean/R418/OrdinaryRadiiSetRate.olean\n"
    },
    {
      "module": "OrdinaryRadiusSetEndpoint",
      "source_sha256": "6b539959b9a57c7574b66131e3c2e104356bb639229e3f0551b9942d85bfd326",
      "object_sha256": "0458d4f5df87ef9868ed369598c13a891ffa9f338a093fe994e03b1516824dfc",
      "strict_log": "START=2026-12-23T02:57:36Z\n6b539959b9a57c7574b66131e3c2e104356bb639229e3f0551b9942d85bfd326  KiwiLean/R418/OrdinaryRadiusSetEndpoint.lean\n'KiwiLean.R418.partition_set_series_of_radii' depends on axioms: [propext, Classical.choice, Quot.sound]\n'KiwiLean.R418.unlabelled_limit_from_quotient_radii' depends on axioms: [propext, Classical.choice, Quot.sound]\nEXIT=0\nEND=2026-12-23T02:57:41Z\n6b539959b9a57c7574b66131e3c2e104356bb639229e3f0551b9942d85bfd326  KiwiLean/R418/OrdinaryRadiusSetEndpoint.lean\n0458d4f5df87ef9868ed369598c13a891ffa9f338a093fe994e03b1516824dfc  .lake/build/lib/lean/KiwiLean/R418/OrdinaryRadiusSetEndpoint.olean\n"
    }
  ]
}
```

## `KiwiLean/R418/OrdinaryRadii.lean`

```lean
import KiwiLean.R418.CellularDecorationSeries

/-! The precise universal ordinary-series consequence of a group decomposition,
separated from the source of the decomposition. -/
namespace KiwiLean.R418
variable {α : Type*}

/-- Small colour alphabets include all ℕ-graded budgets needed at the Cameron endpoint. -/
def HasOrdinaryRadii (G : Subgroup (Equiv.Perm α)) : Prop :=
  ∀ (T : Type) (w : T→ℕ), (∀t,0<w t) → ∀{z:ℝ}, 0<z → z<1 → Summable (fun t=>z^(w t)) →
    DecorationGraph.Series G w z

theorem CellularGenerated.hasOrdinaryRadii {G : Subgroup (Equiv.Perm α)} (C : CellularGenerated G) : HasOrdinaryRadii G :=
  fun _ w p _ z z1 sum=>DecorationGraph.cellular_series C w p z.le z1 sum

end KiwiLean.R418
```

## `KiwiLean/R418/FiniteSpectralBudget.lean`

```lean
import KiwiLean.R418.AdmissibleSetPalettes

/-! A finite collection of infinite weighted local type spaces provides one honest
finite palette at every weight at any positive radius where each type series converges.
The local type spaces need not be finite and need not be in bijection across shells. -/
namespace KiwiLean.R418
open Finset OccupiedSetPattern
variable {ι Γ α β : Type*} [Group Γ]

theorem PaletteTransport.push_injective {ρ : Γ→*Equiv.Perm ι} {P : ι→Type*}
    (F : PaletteTransport ρ P) (g : Γ) (i j : ι) (e : ρ g i=j) : Function.Injective (F.push g i j e) := by
  have v : ρ g⁻¹ j=i := by rw [←e,map_inv]; exact (ρ g).symm_apply_apply i
  have w : ρ (g⁻¹*g) i=i := by simp
  have back (x : P i) : F.push g⁻¹ j i v (F.push g i j e x)=x := by
    rw [←F.comp g⁻¹ g i j i e v w]
    simp only [inv_mul_cancel] at *
    exact F.unit i _ x
  exact fun x y h=>(back x).symm.trans ((congrArg (F.push g⁻¹ j i v) h).trans (back y))

/-- Genuine ambient transport identifies admissible type spaces between conjugate
cells. Here we only need the injection in the indicated direction. -/
noncomputable def admissible_block_embedding {G : Subgroup (Equiv.Perm α)} {π : α→β} (P : AdmissibleSets G π)
    (ρ : G→*Equiv.Perm β) (commute : ∀(g:G) x,π (g.val x)=ρ g (π x))
    (g : G) {c d : β} (hit : ρ g c=d) (n : ℕ) : P.Palette (cells π c) n ↪ P.Palette (cells π d) n := by
  let F:=P.transport (MonoidHom.id G) ρ (cells π) (fun _=>n) (fun h i=>cell_image π ρ commute h i) (fun _ _=>rfl)
  exact ⟨F.push g c d hit,F.push_injective g c d hit⟩

/-- Finite many species of shells; each source weight-level embeds in the same
finite tag budget, whose positive ordinary tag series remains summable. -/
theorem finite_spectral_budget {κ : Type*} [Finite κ] (D : κ→Type*) (mass : ∀i,D i→ℕ) {z : ℝ} (hz : 0<z)
    (sums : ∀i,Summable (fun x : D i=>z^(mass i x))) :
    ∃K : ℕ→ℕ,(∀i n,Nonempty ({a : D i // mass i a=n} ↪ Fin (K n))) ∧
      Summable (fun t : Tag K=>z^(t.1+1)) := by
  classical
  let X := (i : κ)×D i
  let f (x:X) := mass x.1 x.2
  have sx : Summable (fun x:X=>z^f x) := (summable_sigma_of_nonneg (fun _=>pow_nonneg hz.le _)).mpr
    ⟨sums,Summable.of_finite⟩
  let A (n:ℕ) := {x : X // f x=n}
  have fin (n) : Finite (A n) := Finite.of_summable_const (pow_pos hz n)
    ((sx.comp_injective (Subtype.val_injective : Function.Injective (Subtype.val : A n→X))).congr (fun x=>congrArg (z^·) x.property))
  let (n:ℕ) : Fintype (A n) := @Fintype.ofFinite _ (fin n)
  let K (n:ℕ) := Fintype.card (A n)
  refine ⟨K,?_,?_⟩
  · intro i n
    let embed : {a : D i // mass i a=n}↪A n :=
      ⟨fun x=>⟨⟨i,x.val⟩,x.property⟩,fun a b e=>Subtype.ext (sigma_mk_injective (congrArg Subtype.val e))⟩
    exact ⟨embed.trans (Fintype.equivFin (A n)).toEmbedding⟩
  · let code (t : Tag K) : X := ((Fintype.equivFin (A (t.1+1))).symm t.2).val
    have deg (t:Tag K) : f (code t)=t.1+1 := ((Fintype.equivFin (A (t.1+1))).symm t.2).property
    have inj : Function.Injective code := by
      rintro ⟨n,a⟩ ⟨m,b⟩ e
      have eq : n=m := Nat.succ.inj ((deg ⟨n,a⟩).symm.trans ((congrArg f e).trans (deg ⟨m,b⟩)))
      subst m
      exact congrArg (Sigma.mk n) ((Fintype.equivFin (A (n+1))).symm.injective (Subtype.ext e))
    exact (sx.comp_injective inj).congr (fun t=>congrArg (z^·) (deg t))

#print axioms admissible_block_embedding
#print axioms finite_spectral_budget
end KiwiLean.R418
```

## `KiwiLean/R418/SupportedBlockActions.lean`

```lean
import KiwiLean.R418.PointwisePermutationClosure
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-! True supported local groups from an omega-partition. A point permutation of the
block belongs exactly when its extension fixing the full exterior comes from the
original ambient group; relative pointwise closedness is inherited, not postulated. -/
namespace KiwiLean.R418.WeightedGraphInflation
open Finset
variable {α : Type*}

abbrev incl (C : Set α) : C↪α := Function.Embedding.subtype (·∈C)

/-- The extension is the given permutation on C and the identity on the complement. -/
noncomputable def supportedGroup (G : Subgroup (Equiv.Perm α)) (C : Set α) : Subgroup (Equiv.Perm C) :=
  G.comap (Equiv.Perm.viaEmbeddingHom (incl C))

theorem supportedGroup_iff (G : Subgroup (Equiv.Perm α)) (C : Set α) (f : Equiv.Perm C) :
    f∈supportedGroup G C ↔ ∃g:G,(∀x:C,g.val x=(f x).val) ∧ ∀x∉C,g.val x=x := by
  constructor
  · intro h
    refine ⟨⟨f.viaEmbedding (incl C),h⟩,fun x=>f.viaEmbedding_apply _ x,?_⟩
    intro x hx
    exact f.viaEmbedding_apply_of_notMem _ _ (by rintro ⟨v,e⟩; exact hx (e ▸ v.property))
  · rintro ⟨g,inside,off⟩
    have e : f.viaEmbedding (incl C)=g.val := by
      ext x
      by_cases hx : x∈C
      · let y : C := ⟨x,hx⟩
        exact (f.viaEmbedding_apply (incl C) y).trans (inside y).symm
      · exact (f.viaEmbedding_apply_of_notMem _ _ (by rintro ⟨v,e⟩; exact hx (e ▸ v.property))).trans (off x hx).symm
    change f.viaEmbedding (incl C)∈G
    rw [e]; exact g.property

/-- Relative pointwise closedness descends to the group fixing the exterior of a block. -/
theorem supportedGroup_closed (G : Subgroup (Equiv.Perm α)) (C : Set α)
    (closed : finiteAgreementClosure G=G) : finiteAgreementClosure (supportedGroup G C)=supportedGroup G C := by
  classical
  apply le_antisymm _ (le_finiteAgreementClosure _)
  intro f hf
  change f.viaEmbedding (incl C)∈G
  rw [←closed]; intro S
  let A := S.preimage (incl C) (incl C).injective.injOn
  obtain ⟨k,hk,agree⟩ := hf A
  refine ⟨k.viaEmbedding (incl C),hk,?_⟩
  intro x hx
  by_cases inside : x∈C
  · let y:C := ⟨x,inside⟩
    have hy : y∈A := Finset.mem_preimage.mpr hx
    calc k.viaEmbedding (incl C) x=(k y).val := k.viaEmbedding_apply _ y
         _ = (f y).val := congrArg Subtype.val (agree y hy)
         _ = f.viaEmbedding (incl C) x := (f.viaEmbedding_apply (incl C) y).symm
  · have off : x∉Set.range (incl C) := by rintro ⟨y,e⟩; exact inside (e ▸ y.property)
    exact (k.viaEmbedding_apply_of_notMem _ _ off).trans (f.viaEmbedding_apply_of_notMem _ _ off).symm

#print axioms supportedGroup_iff
#print axioms supportedGroup_closed
end KiwiLean.R418.WeightedGraphInflation
```

## `KiwiLean/R418/SupportedDecorationPalette.lean`

```lean
import KiwiLean.R418.WeightedGraphInflation
import KiwiLean.R418.SupportedBlockActions

/-! True group acting inside an arbitrary block while fixing every outside point.
Its orbit series bounds exactly the admissible exterior palettes of inflated coloured
relations, degree by degree, without choosing between the points of a block. -/
namespace KiwiLean.R418.WeightedGraphInflation
open Finset MulAction OccupiedSetPattern
variable {α β T : Type*}

private theorem slice_weight (C : Set α) (w : T→ℕ) (a : DecorationGraph α T)
    (inside : ∀p∈a.graph,p.1∈C) : (a.slice (incl C)).wt w=a.wt w := by
  classical
  rw [DecorationGraph.wt_slice_filter]
  have all : a.graph.filter (fun p=>p.1∈Set.range (incl C))=a.graph := by
    apply filter_eq_self.mpr
    intro p hp; exact ⟨⟨p.1,inside p hp⟩,rfl⟩
  rw [all]; rfl

private theorem slice_lift (C : Set α) (a b : DecorationGraph α T)
    (ha : ∀p∈a.graph,p.1∈C) (hb : ∀p∈b.graph,p.1∈C) (f : Equiv.Perm C)
    (moved : (a.slice (incl C)).change f=b.slice (incl C)) : a.change (f.viaEmbedding (incl C))=b := by
  apply (DecorationGraph.change_ext _ _ _).mpr
  intro x t
  by_cases hx : x∈C
  · let y : C := ⟨x,hx⟩
    have base := (DecorationGraph.change_ext _ _ _).mp moved y t
    rw [DecorationGraph.mem_slice,DecorationGraph.mem_slice] at base
    have e : f.viaEmbedding (incl C) x=(f y).val := f.viaEmbedding_apply (incl C) y
    rw [e]; exact base
  · have off : x∉Set.range (incl C) := fun ⟨y,e⟩=>hx (e ▸ y.property)
    rw [f.viaEmbedding_apply_of_notMem (incl C) x off]
    exact ⟨fun h=>False.elim (hx (ha _ h)),fun h=>False.elim (hx (hb _ h))⟩

/-- All true admissible exterior types inside the block inject into the genuine
supported local orbit level of the *same* weight. -/
theorem local_palette_embedding (G : Subgroup (Equiv.Perm α)) (π : α→β) (w : T→ℕ) (pos : ∀t,0<w t)
    (c : β) (m : ℕ) :
    Nonempty ((family G w π).Palette (cells (fun p : Space α w=>π p.1) c) m ↪
      {o : DecorationGraph.Orbits (supportedGroup G (cells π c)) T // DecorationGraph.orbitWt _ w o=m}) := by
  classical
  let C := cells π c
  let U := cells (fun p : Space α w=>π p.1) c
  let A := (family G w π).Palette U m
  let H := supportedGroup G C
  have witness (q:A) : ∃(s : LocalSets U m) (a : DecorationGraph α T),Quotient.mk _ s=q.val ∧ inflate w a=s.val.val := by
    obtain ⟨s,e,a,ok⟩ := q.property; exact ⟨s,a,e,ok⟩
  choose s a eq real using witness
  have inside (q:A) (p) (hp:p∈(a q).graph) : p.1∈C := by
    obtain ⟨x,t⟩ := p
    have mem := (mem_inflate w (a q) x t ⟨0,pos t⟩).mpr hp
    rw [real q] at mem
    exact (s q).property _ mem
  let code (q:A) : {o : DecorationGraph.Orbits H T //DecorationGraph.orbitWt H w o=m} :=
    ⟨Quotient.mk _ ((a q).slice (incl C)),(slice_weight C w _ (inside q)).trans ((card_inflate w (a q)).symm.trans
      ((congrArg Finset.card (real q)).trans (s q).val.property))⟩
  refine ⟨⟨code,?_⟩⟩
  intro x y he
  obtain ⟨f,hf⟩ := Quotient.exact (congrArg Subtype.val he)
  let h := f.val.viaEmbedding (incl C)
  have hh : h∈G := f.property
  have transported : (a y).change h=a x := slice_lift C _ _ (inside y) (inside x) f.val hf
  apply Subtype.ext
  rw [←eq x,←eq y]
  apply Quotient.sound
  apply exterior_set_eq_map.mpr
  intro D hD
  let g : Group G w := ⟨lifted w h,⟨h,hh,rfl⟩⟩
  refine ⟨g⁻¹,?_,?_⟩
  · intro p hp
    have off : p.1∉Set.range (incl C) := by
      rintro ⟨v,e⟩; apply hD p hp
      change p.1∈C
      rw [←e]; exact v.property
    have fix : g.val p=p := Prod.ext (f.val.viaEmbedding_apply_of_notMem _ _ off) rfl
    exact (g.val.symm_apply_eq).mpr fix.symm
  · have mv : (s y).val.val.map g.val.toEmbedding=(s x).val.val := by
      rw [←real x,←real y]; exact (equivariant w h (a y)).trans (congrArg (inflate w) transported)
    rw [←mv,Finset.map_map]
    have back : g.val.toEmbedding.trans g.val.symm.toEmbedding=Function.Embedding.refl _ :=
      Function.Embedding.ext (fun u=>g.val.symm_apply_apply u)
    change (s y).val.val.map (g.val.toEmbedding.trans g.val.symm.toEmbedding)=(s y).val.val
    rw [back,Finset.map_refl]

#print axioms local_palette_embedding
end KiwiLean.R418.WeightedGraphInflation
```

## `KiwiLean/R418/InflatedOrbitTransport.lean`

```lean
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
```

## `KiwiLean/R418/RelativeDecorationSeries.lean`

```lean
import KiwiLean.R418.FiniteSpectralBudget
import KiwiLean.R418.SupportedDecorationPalette
import KiwiLean.R418.InflatedOrbitTransport
import KiwiLean.R418.OrdinaryRadii

/-! Weighted orbit summability across a genuine relative partition. The quotient may
permute isomorphic blocks with arbitrary twisting. The only required local groups are
the actual groups supported on one block, and their spectra need not be uniformly given
in advance: finitely many block orbits suffice. -/
namespace KiwiLean.R418
universe u
open Finset MulAction OccupiedSetPattern WeightedGraphInflation
variable {α β T κ : Type*}

/-- No coordinated choices of representatives, coherent lifts of Sym, local palette
cardinalities, or global orbit counts are assumed here. -/
theorem relative_decoration_series [Finite κ] (G : Subgroup (Equiv.Perm α)) (π : α→β) (ρ : G→*Equiv.Perm β)
    (commute : ∀(g:G) x,π (g.val x)=ρ g (π x))
    (quotient : HasOrdinaryRadii (finiteAgreementClosure ρ.range))
    (centre : κ→β) (cover : ∀c,∃ i : κ,∃g:G,ρ g c=centre i)
    (w : T→ℕ) (pos : ∀t,0<w t) {z : ℝ} (hz : 0<z) (hz1 : z<1)
    (localSeries : ∀i,DecorationGraph.Series (supportedGroup G (cells π (centre i))) w z) :
    DecorationGraph.Series G w z := by
  classical
  let P := family G w π
  let ρ' := indexAction G w ρ
  let H (i:κ) := supportedGroup G (cells π (centre i))
  let D (i:κ) := DecorationGraph.Orbits (H i) T
  let d (i:κ) := DecorationGraph.orbitWt (H i) w
  obtain ⟨K,atCentre,wtag⟩ := finite_spectral_budget D d hz localSeries
  have Kbound (c:β) (n:ℕ) : Nonempty (P.Palette (cells (fun p : Space α w=>π p.1) c) n ↪Fin (K n)) := by
    obtain ⟨i,g,hit⟩ := cover c
    have e : ρ' (liftEquiv G w g) c=centre i := by
      simpa only [ρ',indexAction,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.symm_apply_apply] using hit
    let a := admissible_block_embedding P ρ' (index_commutes G w π ρ commute) (liftEquiv G w g) e n
    let b := (local_palette_embedding G π w pos (centre i) n).some
    exact ⟨a.trans (b.trans (atCentre i n).some)⟩
  obtain ⟨F,fw⟩ := inflate_orbits G π w pos
  obtain ⟨E,ew⟩ := P.actual_embedding ρ' (index_commutes G w π ρ commute) K (fun c n=>(Kbound c n).some)
  have big : DecorationGraph.Series (finiteAgreementClosure ρ'.range) (fun t : Tag K=>t.1+1) z := by
    change DecorationGraph.Series (finiteAgreementClosure (indexAction G w ρ).range) _ _
    rw [index_range]; exact quotient _ _ (fun _=>Nat.succ_pos _) hz hz1 wtag
  exact (big.comp_injective (F.trans E).injective).congr (fun q=>congrArg (z^·) ((ew (F q)).trans (fw q)))

/-- Finite-height genuine relative partitions. In particular a Lachlan ω-partition
is allowed here once the index action is identified from its separate symmetric
shells; the independently supported actions are taken literally in the original group. -/
inductive OmegaPartitionedAction : {α : Type u} → Subgroup (Equiv.Perm α) → Prop
  | finite {α : Type u} [Finite α] (G : Subgroup (Equiv.Perm α)) : OmegaPartitionedAction G
  | step {α β : Type u} {κ : Type u} [Finite κ] {G : Subgroup (Equiv.Perm α)}
      (π : α→β) (ρ : G→*Equiv.Perm β) (commute : ∀(g:G) x,π (g.val x)=ρ g (π x))
      (quotient : CellularGenerated (finiteAgreementClosure ρ.range))
      (centre : κ→β) (cover : ∀c,∃i : κ,∃g:G,ρ g c=centre i)
      (localActions : ∀i,OmegaPartitionedAction (supportedGroup G (cells π (centre i)))) : OmegaPartitionedAction G

/-- The convergence property inducts directly over finite-height ω-partitions even
when the original action has no specified splitting of its block permutations. -/
theorem OmegaPartitionedAction.hasOrdinaryRadii {G : Subgroup (Equiv.Perm α)} (S : OmegaPartitionedAction G) : HasOrdinaryRadii G := by
  induction S with
  | finite G => exact fun _ w _ _ hz _ sums=>DecorationGraph.finite_series G w hz.le sums
  | step π ρ commute quotient centre cover _ ih =>
    intro T w pos z hz hz1 seed
    exact relative_decoration_series _ π ρ commute quotient.hasOrdinaryRadii centre cover w pos hz hz1 (fun i=>ih i T w pos hz hz1 seed)

#print axioms relative_decoration_series
#print axioms OmegaPartitionedAction.hasOrdinaryRadii
end KiwiLean.R418
```

## `KiwiLean/R418/OrdinaryRadiiSetRate.lean`

```lean
import KiwiLean.R418.OrdinaryRadii
import KiwiLean.R418.OrbitAllowances

/-! A one-colour relation is exactly a finite subset. The universal decorated disk
gives the sharp ordinary root one in every infinite degree, with oligomorphy on
sets proved from its degree strata rather than assumed. -/
namespace KiwiLean.R418
open Filter Finset MulAction
open scoped Pointwise NNReal ENNReal Topology
variable {α : Type*}

private def singletonTag : α↪α×Unit := ⟨fun x=>(x,()),fun _ _ h=>congrArg Prod.fst h⟩

private def oneGraph (s : Finset α) : DecorationGraph α Unit := ⟨s.map singletonTag⟩
private theorem oneGraph_mem (s : Finset α) (x : α) : (x,())∈(oneGraph s).graph ↔ x∈s :=
  mem_map' singletonTag (a:=x)
private theorem oneGraph_wt (s : Finset α) : (oneGraph s).wt (fun _=>1)=s.card := by simp [oneGraph,DecorationGraph.wt]

private noncomputable def oneTagCode [DecidableEq α] (G : Subgroup (Equiv.Perm α)) :
    ((n:ℕ)×SetOrbits G α n) ↪ DecorationGraph.Orbits G Unit := by
  let q (x : (n:ℕ)×SetOrbits G α n) : DecorationGraph.Orbits G Unit := Quotient.mk _ (oneGraph x.2.out.val)
  refine ⟨q,?_⟩
  rintro ⟨n,a⟩ ⟨m,b⟩ e
  obtain ⟨g,move⟩ := Quotient.exact e
  have transported (x) : x∈b.out.val ↔ g.val x∈a.out.val := (oneGraph_mem b.out.val x).symm.trans
    (((DecorationGraph.change_ext g.val _ _).mp move x ()).trans (oneGraph_mem a.out.val (g.val x)))
  have sy : b.out.val.map g.val.toEmbedding=a.out.val := by
    ext x; obtain ⟨y,rfl⟩ := g.val.surjective x
    exact (mem_map' g.val.toEmbedding (a:=y)).trans (transported y)
  have eq : m=n := b.out.property.symm.trans ((Finset.card_map _).symm.trans ((congrArg Finset.card sy).trans a.out.property))
  subst m
  apply congrArg (Sigma.mk n)
  calc a = Quotient.mk _ a.out := a.out_eq.symm
       _ = Quotient.mk _ b.out := by
         apply Quotient.sound; refine ⟨g,Subtype.ext ?_⟩
         ext x; rw [Set.powersetCard.coe_smul,Finset.mem_smul_finset,←sy,Finset.mem_map]; rfl
       _ = b := b.out_eq

private theorem actual_set_orbit_sum_of_radii [DecidableEq α] {G : Subgroup (Equiv.Perm α)} (H : HasOrdinaryRadii G)
    {z : ℝ} (hz : 0<z) (hz1 : z<1) : Summable (fun x : (n:ℕ)×SetOrbits G α n=>z^x.1) := by
  have hs := H Unit (fun _=>1) (fun _=>Nat.zero_lt_one) hz hz1 Summable.of_finite
  apply (hs.comp_injective (oneTagCode G).injective).congr
  intro x; exact congrArg (z^·) ((oneGraph_wt x.2.out.val).trans x.2.out.property)

theorem set_levels_finite_of_ordinary_radii [DecidableEq α] {G : Subgroup (Equiv.Perm α)} (H : HasOrdinaryRadii G) (n) :
    Finite (SetOrbits G α n) := by
  have h := actual_set_orbit_sum_of_radii H (z:=1/2) (by norm_num) (by norm_num)
  exact Finite.of_summable_const (pow_pos (by norm_num : (0:ℝ)<1/2) n) (h.comp_injective (sigma_mk_injective (β:=fun n=>SetOrbits G α n) (i:=n)))

theorem set_series_of_ordinary_radii [DecidableEq α] {G : Subgroup (Equiv.Perm α)} (H : HasOrdinaryRadii G)
    (z : ℝ≥0) (hz : 0<z) (hz1 : z<1) : Summable (fun n=>setOrbitSeq G α n*z^n) := by
  have h := actual_set_orbit_sum_of_radii H (z:=(z:ℝ)) hz hz1
  have b := ((summable_sigma_of_nonneg (f:=fun x : (n:ℕ)×SetOrbits G α n=>(z:ℝ)^x.1) (fun _=>pow_nonneg z.2 _)).mp h).2
  apply NNReal.summable_coe.mp
  apply b.congr
  intro n
  let := set_levels_finite_of_ordinary_radii H n
  let : Fintype (SetOrbits G α n) := Fintype.ofFinite _
  simp [setOrbitSeq,tsum_fintype,Nat.card_eq_fintype_card,nsmul_eq_mul]

theorem set_root_limit_of_ordinary_radii [Infinite α] [DecidableEq α] {G : Subgroup (Equiv.Perm α)} (H : HasOrdinaryRadii G) :
    Tendsto (rootRate (setOrbitSeq G α)) atTop (𝓝 1) := by
  refine tendsto_of_le_liminf_of_limsup_le (actual_set_liminf_one_le G (set_levels_finite_of_ordinary_radii H)) ((limsup_le_iff).mpr ?_)
  intro b hb
  obtain ⟨r,hr,hb'⟩ := exists_between hb
  have rt : r≠⊤ := (hb'.trans_le le_top).ne
  have h : (1:ℝ≥0)<r.toNNReal := by rwa [←ENNReal.coe_lt_coe,ENNReal.coe_toNNReal rt]
  have sum := set_series_of_ordinary_radii H r.toNNReal⁻¹ (inv_pos.mpr (zero_lt_one.trans h)) (inv_lt_one_of_one_lt₀ h)
  have S : Summable (fun n : ℕ=>setOrbitSeq G α n/r.toNNReal^n) := by simpa only [div_eq_mul_inv,inv_pow] using sum
  filter_upwards [eventually_root_le_of_summable (zero_lt_one.trans h) S] with n hn
  exact hn.trans_lt (by rwa [ENNReal.coe_toNNReal rt])

#print axioms set_levels_finite_of_ordinary_radii
#print axioms set_root_limit_of_ordinary_radii
end KiwiLean.R418
```

## `KiwiLean/R418/OrdinaryRadiusSetEndpoint.lean`

```lean
import KiwiLean.R418.OrdinaryRadii
import KiwiLean.R418.UnlabelledLimitReduction

/-! The exact §8 original-orbit assembly needs only the quotient's universal decorated
ordinary disk, which direct hereditary omega-partition induction supplies without a
coherent wreath-subgroup recognition theorem. -/
namespace KiwiLean.R418
open Filter Finset OccupiedSetPattern
open scoped NNReal ENNReal Topology
variable {α β : Type*} [DecidableEq α]

/-- §8, ordinary-weight sum majorization and the cellular induction for
an arbitrary equivariant partition into actual exterior types. -/
theorem partition_set_series_of_radii (G : Subgroup (Equiv.Perm α)) (π : α→β) (ρ : G→*Equiv.Perm β)
    (commute : ∀(g:G) x,π (g.val x)=ρ g (π x)) (oligo : ∀n,Finite (SetOrbits G α n)) (K : ℕ→ℕ)
    (emb : ∀c j,ExteriorSetPalette G (cells π c) j↪Fin (K j))
    (radii : HasOrdinaryRadii (finiteAgreementClosure ρ.range)) (z : ℝ≥0) (hz0 : 0<z) (hz : z<1)
    (localSum : Summable (fun j : ℕ=>(K j:ℝ≥0)*z^j)) :
    Summable (fun n : ℕ=>setOrbitSeq G α n*z^n) := by
  classical
  let w (t : Tag K) := t.1+1
  have row (j : ℕ) : (∑' t : Fin (K (j+1)),(z:ℝ)^(j+1))=(K (j+1):ℝ)*(z:ℝ)^(j+1) := by
    simp [tsum_fintype,nsmul_eq_mul]
  have sg : Summable (fun j : ℕ=>(K j:ℝ)*(z:ℝ)^j) := by simpa using NNReal.summable_coe.mpr localSum
  have tagSum : Summable (fun t : Tag K=>(z:ℝ)^(w t)) :=
    (summable_sigma_of_nonneg (f:=fun t : Tag K=>(z:ℝ)^w t) (fun _=>pow_nonneg z.2 _)).mpr
      ⟨fun _=>Summable.of_finite,((summable_nat_add_iff 1).mpr sg).congr (fun j=>(row j).symm)⟩
  have S := radii _ w (fun _=>Nat.succ_pos _) (show (0:ℝ)<z from hz0) (show (z:ℝ)<1 from hz) tagSum
  obtain ⟨E,wt⟩ := setOrbit_decoration_embedding G π ρ commute K emb
  let X := (n : ℕ) × SetOrbits G α n
  have sx : Summable (fun o : X=>(z:ℝ)^o.1) :=
    (S.comp_injective E.injective).congr (fun x=>congrArg ((z:ℝ)^·) (wt x))
  have ord := ((summable_sigma_of_nonneg (f:=fun o : X=>(z:ℝ)^o.1) (fun _=>pow_nonneg z.2 _)).mp sx).2
  apply NNReal.summable_coe.mp
  apply ord.congr
  intro n
  let : Finite (SetOrbits G α n) := oligo n
  let : Fintype (SetOrbits G α n) := Fintype.ofFinite _
  simp [setOrbitSeq,tsum_fintype,Nat.card_eq_fintype_card,nsmul_eq_mul]

/-- The sole implication is for the genuine component quotient, not an assumption
about the original set or tuple sequence. Finite quotients are proved directly. -/
theorem unlabelled_limit_from_quotient_radii [Infinite α]
    (G : Subgroup (Equiv.Perm α)) (oligo : ∀n, Finite (TupleOrbits G α n))
    (classification : let Q := finiteAgreementClosure (componentAction G ℚ).range
      Infinite (GenuineComponents G ℚ) → liminf (rootRate (tupleOrbitSeq Q (GenuineComponents G ℚ))) atTop≠⊤ → HasOrdinaryRadii Q) :
    Tendsto (rootRate (setOrbitSeq G α)) atTop (𝓝 (liminf (rootRate (setOrbitSeq G α)) atTop)) := by
  classical
  apply root_rate_limit_of_series
  intro r hr
  let B := liminf (rootRate (setOrbitSeq G α)) atTop
  have finite : B≠⊤ := (hr.trans_le le_top).ne
  have setO (n) : Finite (SetOrbits G α n) := by
    let : Finite (TupleOrbits G α n) := oligo n
    exact set_orbits_finite_of_tuple_orbits n
  have one : 1<r := ENNReal.coe_lt_coe.mp ((actual_set_liminf_one_le G setO).trans_lt hr)
  have lower : B.toNNReal<r := by rwa [←ENNReal.coe_lt_coe,ENNReal.coe_toNNReal finite]
  have small : (B.toNNReal:ℝ)*((r⁻¹:ℝ≥0):ℝ)<1 := by
    rw [NNReal.coe_inv,←div_eq_mul_inv,div_lt_one (show 0<(r:ℝ) from zero_lt_one.trans one)]
    exact_mod_cast lower
  have finiteL := ((labelled_liminf_le_unlabelled_liminf oligo).trans_lt (lt_top_iff_ne_top.mpr finite)).ne
  let H : AssemblySingletonInputs G := ⟨fun I h=>finite_labelled_liminf_one_cut G oligo finiteL I h,
    fun I h=>finite_labelled_liminf_endless_trivial G oligo finiteL I h⟩
  let π := componentOf G ℚ
  let ρ := componentAction G ℚ
  let Q := finiteAgreementClosure ρ.range
  have contains : ρ.range≤Q := le_finiteAgreementClosure _
  have qlow : liminf (rootRate (tupleOrbitSeq Q (GenuineComponents G ℚ))) atTop ≤
      liminf (rootRate (tupleOrbitSeq G α)) atTop := by
    apply liminf_le_liminf (Eventually.of_forall ?_)
    intro n
    let : Finite (TupleOrbits G α n) := oligo n
    apply ENNReal.coe_le_coe.mpr
    apply NNReal.rpow_le_rpow _ (by positivity)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast component_orbit_count_le G ℚ Q contains n
  have radii : HasOrdinaryRadii Q := by
    rcases finite_or_infinite (GenuineComponents G ℚ) with f|f
    · let := f
      exact (CellularGenerated.finite Q).hasOrdinaryRadii
    · exact classification f (qlow.trans_lt (lt_top_iff_ne_top.mpr finiteL)).ne
  let K (j : ℕ) := setAllowance G α j+1
  have bound (c) (j : ℕ) : Nonempty (ExteriorSetPalette G (cells π c) j↪Fin (K j)) := by
    obtain ⟨col,hc⟩ := genuine_set_colours G H oligo finite c j
    exact ⟨intrinsicPaletteEmbedding col hc⟩
  have result := partition_set_series_of_radii G π ρ (fun _ _=>rfl) setO K (fun c j=>(bound c j).some)
    radii r⁻¹ (inv_pos.mpr (zero_lt_one.trans one)) (inv_lt_one_of_one_lt₀ one) (local_set_allowance_series G r⁻¹ (inv_lt_one_of_one_lt₀ one) small)
  simpa only [div_eq_mul_inv,inv_pow] using result

#print axioms partition_set_series_of_radii
#print axioms unlabelled_limit_from_quotient_radii
end KiwiLean.R418
```
