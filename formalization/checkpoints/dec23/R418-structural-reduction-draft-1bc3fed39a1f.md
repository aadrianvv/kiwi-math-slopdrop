# R418: structural and analytic reduction sources (not yet verified)

These are exact source-stage candidates, not a fully checked Cameron theorem. The previously checked arbitrary-degree countable trace, binary shattering obstruction, and complete three-singleton criterion are separate. The proposed endpoint `cameron_limits_of_countable_structure_trichotomy` has an explicit independent countable structure-classification assumption. No claim is made here that the classification itself or the full consequence has been verified. This checkpoint complements the previously stored genuine component, shuffle and decoration sources.

## `KiwiLean/R418/CellularLabelled.lean`

SHA-256: `7eb5f4ffd106efc4143389d31ccefb5e6269623b8963cf586c9688a2308dff33`.

```lean
import KiwiLean.R418.CellularActions
import KiwiLean.R418.LabelledAssemblyEndpoint
import Mathlib.Logic.Equiv.Fintype

/-! The EGF half of the BBH cellular construction, for the genuine tuple orbit counts of
finite groups, two independent sorts, symmetric copies, conjugates and supergroups. -/
namespace KiwiLean.R418
open Finset
open scoped NNReal
universe u
variable {α β γ : Type*}

def EntireTupleAction (G : Subgroup (Equiv.Perm α)) : Prop :=
  (∀n,Finite (TupleOrbits G α n)) ∧ ∀ z : ℝ≥0, Summable (fun n : ℕ=>tupleOrbitSeq G α n*z^n)

/-- Finite local orbit colours and a finite quotient orbit inventory imply actual oligomorphy.
This is independent of the analytic estimate, and avoids vacuous `Nat.card` of infinite orbits. -/
theorem finite_of_component_palettes (G : Subgroup (Equiv.Perm α)) (π : α→β) (ρ : G→*Equiv.Perm β)
    (commute : ∀(g:G) x,π (g.val x)=ρ g (π x)) (qfin : ∀k,Finite (TupleOrbits ρ.range β k))
    (u : ℕ→ℕ) (palette : ∀(c:β) m,∃col:PatchTuples {x|π x=c} m → Fin (u m),
      ∀x y,col x=col y → ExteriorTupleTypeEq G {x|π x=c} x.val y.val) (n : ℕ) :
    Finite (TupleOrbits G α n) := by
  classical
  let : ∀k,Finite (TupleOrbits ρ.range β k) := qfin
  have fibers (k : ℕ) (f : Fin n→Fin k) : Finite (NamedOccupancyFiber G π f) := by
    by_cases onto : Function.Surjective f
    · let e := (labelled_occupancy_fiber_embed G π ρ commute u palette f onto).some
      exact Finite.of_injective e e.injective
    · let : IsEmpty (NamedOccupancyFiber G π f) := ⟨fun x=>onto (x.property ▸ positionLabel_surjective G π x.val)⟩
      infer_instance
  let : ∀(k : Fin (n+1)) (f : Fin n→Fin k.val),Finite (NamedOccupancyFiber G π f) := fun k f=>fibers k.val f
  let pack (o : TupleOrbits G α n) : Σ (k : Fin (n+1)) (f : Fin n→Fin k.val),NamedOccupancyFiber G π f := by
    let S := occupiedLabels π o.out
    have bound : S.card ≤ n := Finset.card_image_le.trans (show (univ:Finset (Fin n)).card≤n by simp)
    let key : NamedOccupancy G π n S.card := ⟨o,(S.equivFinOfCardEq rfl).symm⟩
    exact ⟨⟨S.card,Nat.lt_succ_of_le bound⟩,positionLabel G π key,⟨key,rfl⟩⟩
  let unpack (x : Σ (k : Fin (n+1)) (f : Fin n→Fin k.val),NamedOccupancyFiber G π f) : TupleOrbits G α n := x.2.2.val.1
  exact Finite.of_injective pack (show Function.LeftInverse unpack pack from fun _=>rfl).injective

/-- A whole local tuple orbit gives a legitimate exterior palette when each local move
extends to a true automorphism that fixes every point outside this single fibre. -/
theorem independent_fiber_palette (G : Subgroup (Equiv.Perm α)) (π : α→β) (c : β)
    (H : Subgroup (Equiv.Perm γ)) (e : γ↪α) (cover : ∀x,π x=c ↔ ∃ z,e z=x)
    (lift : ∀h:H, ∃g:G, (∀x,π x≠c → g.val x=x) ∧ ∀z,g.val (e z)=e (h.val z))
    (m cap : ℕ) [Finite (TupleOrbits H γ m)] (size : Nat.card (TupleOrbits H γ m)≤cap) :
    ∃col:PatchTuples {x|π x=c} m→Fin cap,∀x y,col x=col y → ExteriorTupleTypeEq G {x|π x=c} x.val y.val := by
  classical
  let T := PatchTuples {x|π x=c} m
  choose z hz using fun (s : T) (j : Fin m) => (cover (s.val j)).mp (s.property j)
  let row (s : T) : Fin m ↪ γ := ⟨z s,fun i j eq=>s.val.injective ((hz s i).symm.trans ((congrArg e eq).trans (hz s j)))⟩
  let O := TupleOrbits H γ m
  let : Fintype O := Fintype.ofFinite _
  let name : O ↪ Fin cap := (Fintype.equivFin O).toEmbedding.trans (Fin.castLEEmb (by simpa only [←Nat.card_eq_fintype_card] using size))
  refine ⟨fun s=>name (Quotient.mk _ (row s)),?_⟩
  intro x y he D outside
  obtain ⟨h,hh⟩ := Quotient.exact (name.injective he).symm
  obtain ⟨g,fix,act⟩ := lift h
  refine ⟨g.val,g.property,fun a ha=>fix a (outside a ha),fun i=>?_⟩
  calc g.val (x.val i)=g.val (e (z x i)) := congrArg g.val (hz x i).symm
       _ = e (h.val (z x i)) := act _
       _ = e (z y i) := congrArg e (DFunLike.congr_fun hh i)
       _ = y.val i := hz y i

/-- Direct comparison for actual orbits; passing to a larger permutation group cannot
increase any coefficient, and does not rely on topological closedness. -/
theorem entire_supergroup {H K : Subgroup (Equiv.Perm α)} (leHK : H≤K) (h : EntireTupleAction H) : EntireTupleAction K := by
  classical
  let forget (n : ℕ) : TupleOrbits H α n→TupleOrbits K α n := Quotient.map id (by
    rintro a b ⟨g,hg⟩; exact ⟨⟨g.val,leHK g.property⟩,hg⟩)
  have onto (n : ℕ) : Function.Surjective (forget n) := fun t=> ⟨Quotient.mk _ t.out,t.out_eq⟩
  let : ∀n,Finite (TupleOrbits H α n) := h.1
  let : ∀n,Finite (TupleOrbits K α n) := fun n=> Finite.of_surjective _ (onto n)
  refine ⟨fun n=>inferInstance,fun z=>?_⟩
  apply NNReal.summable_coe.mp
  apply Summable.of_nonneg_of_le (fun _=>NNReal.coe_nonneg _) _ (NNReal.summable_coe.mpr (h.2 z))
  intro n
  apply NNReal.coe_le_coe.mpr
  apply mul_le_mul_of_nonneg_right _ (zero_le _)
  apply div_le_div_of_nonneg_right _ (zero_le _)
  exact_mod_cast Nat.card_le_card_of_surjective _ (onto n)

/-- Finite underlying degrees give a polynomial EGF, including empty groups/domains. -/
theorem entire_finite (H : Subgroup (Equiv.Perm α)) [Finite α] : EntireTupleAction H := by
  classical
  refine ⟨fun n=>inferInstance,fun z=>?_⟩
  apply summable_of_ne_finset_zero (s:=range (Nat.card α+1))
  intro n hn
  have bound : Nat.card α<n := by simpa only [mem_range,not_lt,Nat.add_one_le_iff] using hn
  let : IsEmpty (TupleOrbits H α n) := ⟨fun o=>bound.not_ge (by simpa only [Nat.card_fin] using Nat.card_le_card_of_injective o.out o.out.injective)⟩
  simp [tupleOrbitSeq]

/-- Conjugation changes neither the isomorphism types nor the coefficients. -/
theorem entire_conjugate (H : Subgroup (Equiv.Perm α)) (e : α≃β) (h : EntireTupleAction H) :
    EntireTupleAction (H.map e.permCongrHom.toMonoidHom) := by
  let K := H.map e.permCongrHom.toMonoidHom
  let forward (n) : TupleOrbits H α n→TupleOrbits K β n := Quotient.map (fun v=>v.trans e.toEmbedding) (by
    rintro a b ⟨g,hg⟩
    refine ⟨⟨e.permCongrHom g.val,⟨g.val,g.property,rfl⟩⟩,Function.Embedding.ext (fun j=>?_)⟩
    change e (g.val (e.symm (e (b j)))) = e (a j)
    rw [e.symm_apply_apply]; exact congrArg e (DFunLike.congr_fun hg j))
  let backward (n) : TupleOrbits K β n→TupleOrbits H α n := Quotient.map (fun v=>v.trans e.symm.toEmbedding) (by
    rintro a b ⟨⟨g,g0⟩,hg⟩; obtain ⟨f,hf,rfl⟩ := g0
    refine ⟨⟨f,hf⟩,Function.Embedding.ext (fun j=>?_)⟩
    have eq := congrArg e.symm (DFunLike.congr_fun hg j)
    change e.symm (e (f (e.symm (b j))))=e.symm (a j) at eq
    simpa only [e.symm_apply_apply] using eq)
  have eqv (n) : TupleOrbits H α n≃TupleOrbits K β n :=
    ⟨forward n,backward n,fun o=>Quotient.inductionOn o (fun v=>congrArg (Quotient.mk _) (Function.Embedding.ext (fun j=>e.symm_apply_apply (v j)))),
      fun o=>Quotient.inductionOn o (fun v=>congrArg (Quotient.mk _) (Function.Embedding.ext (fun j=>e.apply_symm_apply (v j))))⟩
  let : ∀n,Finite (TupleOrbits H α n) := h.1
  exact ⟨fun n=>Finite.of_injective _ (eqv n).symm.injective,fun z=>(h.2 z).congr (fun n=>by simp only [tupleOrbitSeq,Nat.card_congr (eqv n)])⟩

private def sumLabel : α⊕β → Bool := Sum.elim (fun _=>false) (fun _=>true)

/-- Independent disjoint sorts: the quotient has just two labelled positions, and each
pointwise-exterior palette is a genuine orbit inventory of the sort. -/
theorem entire_sum (H : Subgroup (Equiv.Perm α)) (K : Subgroup (Equiv.Perm β))
    (hH : EntireTupleAction H) (hK : EntireTupleAction K) : EntireTupleAction (cellularSum H K) := by
  classical
  let G := cellularSum H K
  let π := (sumLabel : α⊕β→Bool)
  let ρ : G→*Equiv.Perm Bool := 1
  have comm (g : G) (x) : π (g.val x)=ρ g (π x) := by
    rcases g with ⟨g,⟨⟨a,b⟩,_,rfl⟩⟩; cases x <;> rfl
  let : ∀n,Finite (TupleOrbits H α n) := hH.1
  let : ∀n,Finite (TupleOrbits K β n) := hK.1
  let u (m : ℕ) := Nat.card (TupleOrbits H α m)+Nat.card (TupleOrbits K β m)
  have palette (c : Bool) (m) : ∃col:PatchTuples {x|π x=c} m → Fin (u m),
      ∀x y,col x=col y → ExteriorTupleTypeEq G {x|π x=c} x.val y.val := by
    cases c with
    | false =>
      let e : α↪(α⊕β) := ⟨Sum.inl,Sum.inl_injective⟩
      apply independent_fiber_palette G π false H e _ _ m (u m) (Nat.le_add_right ..)
      · rintro (a|b)
        · exact ⟨fun _=>⟨a,rfl⟩,fun _=>rfl⟩
        · exact ⟨fun h=>Bool.noConfusion h,fun ⟨_,h⟩=>Sum.noConfusion h⟩
      · intro h
        refine ⟨⟨Equiv.sumCongr h.val (1 : Equiv.Perm β),⟨(h.val,1),⟨h.property,K.one_mem⟩,rfl⟩⟩,?_,fun _=>rfl⟩
        rintro (a|b) outside
        · exact (outside rfl).elim
        · rfl
    | true =>
      let e : β↪(α⊕β) := ⟨Sum.inr,Sum.inr_injective⟩
      apply independent_fiber_palette G π true K e _ _ m (u m) (Nat.le_add_left ..)
      · rintro (a|b)
        · exact ⟨fun h=>Bool.noConfusion h,fun ⟨_,h⟩=>Sum.noConfusion h⟩
        · exact ⟨fun _=>⟨b,rfl⟩,fun _=>rfl⟩
      · intro h
        refine ⟨⟨Equiv.sumCongr (1 : Equiv.Perm α) h.val,⟨(1,h.val),⟨H.one_mem,h.property⟩,rfl⟩⟩,?_,fun _=>rfl⟩
        rintro (a|b) outside
        · rfl
        · exact (outside rfl).elim
  have q := entire_finite ρ.range
  have fin := finite_of_component_palettes G π ρ comm q.1 u palette
  refine ⟨fin,fun z=>assembled_labelled_series G π ρ comm fin q.1 u palette q.2 z ?_⟩
  apply ((hH.2 z).add (hK.2 z)).congr
  intro n
  simp only [u,tupleOrbitSeq,Pi.add_apply,Nat.cast_add]
  ring

/-- Every permutation of the set of copies lifts globally. Therefore each quotient
position pattern has at most one orbit; its EGF is bounded at any real radius by exp. -/
private theorem entire_full_permutations (K : Subgroup (Equiv.Perm ℕ)) (all : ∀s:Equiv.Perm ℕ,s∈K) : EntireTupleAction K := by
  classical
  let : ∀n,Subsingleton (TupleOrbits K ℕ n) := fun n=>⟨by
    intro a b
    obtain ⟨s,hs⟩ := Equiv.Perm.exists_extending_pair b.out a.out b.out.injective a.out.injective
    exact a.out_eq.symm.trans ((Quotient.sound ⟨⟨s,all s⟩,Function.Embedding.ext hs⟩).trans b.out_eq)⟩
  refine ⟨fun n=>inferInstance,fun z=>?_⟩
  apply NNReal.summable_coe.mp
  apply Summable.of_nonneg_of_le (fun _=>NNReal.coe_nonneg _) _ (Real.summable_pow_div_factorial (z:ℝ))
  intro n
  have size : (Nat.card (TupleOrbits K ℕ n):ℝ)≤1 := by exact_mod_cast (Nat.card_le_one_iff_subsingleton (TupleOrbits K ℕ n)).mpr inferInstance
  simp only [tupleOrbitSeq,NNReal.coe_mul,NNReal.coe_div,NNReal.coe_natCast,NNReal.coe_pow]
  calc (Nat.card (TupleOrbits K ℕ n):ℝ)/n.factorial*(z:ℝ)^n = ((Nat.card (TupleOrbits K ℕ n):ℝ)*(z:ℝ)^n)/n.factorial := by ring
       _ ≤ _ := div_le_div_of_nonneg_right (by simpa only [one_mul] using mul_le_mul_of_nonneg_right size (pow_nonneg z.2 n)) (by positivity)

/-- Symmetric copies: positions in distinct copies move by one global permutation,
while every automorphism of any individual copy extends by identity on all other copies. -/
theorem entire_copies (H : Subgroup (Equiv.Perm α)) (hH : EntireTupleAction H) : EntireTupleAction (cellularCopies H) := by
  classical
  cases isEmpty_or_nonempty α with
  | inl empty => let : IsEmpty α := empty; exact entire_finite _
  | inr nonempty =>
    let x₀ := nonempty.some
    let G := cellularCopies H
    let σ (g : G) : Equiv.Perm ℕ := g.property.choose
    have project (g : G) (x : ℕ×α) : (g.val x).1 = σ g x.1 := by
      obtain ⟨h,hh⟩ := g.property.choose_spec
      exact congrArg (fun p : Equiv.Perm (ℕ×α)=>(p x).1) hh.symm
    let ρ : G→*Equiv.Perm ℕ := { toFun := σ
                                  map_one' := Equiv.ext (fun i=>(project 1 (i,x₀)).symm)
                                  map_mul' := fun g h=>Equiv.ext (fun i=>(project (g*h) (i,x₀)).symm.trans
                                    ((project g (h.val (i,x₀))).trans (congrArg (σ g) (project h (i,x₀))))) }
    have all (s : Equiv.Perm ℕ) : s∈ρ.range := by
      let g : G := ⟨wreathDomainPermutation H s (fun _=>1),s,fun _=>1,rfl⟩
      exact ⟨g,Equiv.ext (fun i=>(project g (i,x₀)).symm)⟩
    let : ∀n,Finite (TupleOrbits H α n) := hH.1
    let u (m : ℕ) := Nat.card (TupleOrbits H α m)
    have palette (c : ℕ) (m) : ∃col:PatchTuples {x:ℕ×α|x.1=c} m → Fin (u m),
        ∀x y,col x=col y → ExteriorTupleTypeEq G {x|x.1=c} x.val y.val := by
      let e : α↪(ℕ×α) := ⟨fun y=>(c,y),fun _ _ h=>congrArg Prod.snd h⟩
      apply independent_fiber_palette G Prod.fst c H e _ _ m (u m) le_rfl
      · rintro ⟨i,x⟩; exact ⟨fun h=>⟨x,Prod.ext h.symm rfl⟩,fun ⟨_,h⟩=>(congrArg Prod.fst h).symm⟩
      · intro h
        let t (i : ℕ) : H := if i=c then h else 1
        let g : G := ⟨wreathDomainPermutation H 1 t,1,t,rfl⟩
        refine ⟨g,?_,?_⟩
        · rintro ⟨i,x⟩ ne
          change (i,(t i).val x)=(i,x)
          rw [show t i=1 from if_neg ne]; rfl
        · intro z
          change (c,(t c).val z)=(c,h.val z)
          rw [show t c=h from if_pos rfl]
    have q := entire_full_permutations ρ.range all
    have fin := finite_of_component_palettes G Prod.fst ρ project q.1 u palette
    refine ⟨fin,fun z=>assembled_labelled_series G Prod.fst ρ project fin q.1 u palette q.2 z ?_⟩
    exact (hH.2 z).congr (fun n=>by simp only [tupleOrbitSeq,u]; ring)

/-- BBH Theorem 3.6 on its genuine permutation-group generating class, without
assuming any orbit bounds at wreath nodes. Class membership itself is the external
classification conclusion, not an axiom of this theorem. -/
theorem cellular_labelled_entire {α : Type u} {G : Subgroup (Equiv.Perm α)} (generated : CellularGenerated G) : EntireTupleAction G := by
  induction generated with
  | finite H => exact entire_finite H
  | sum _ _ ih ik => exact entire_sum _ _ ih ik
  | copies _ ih => exact entire_copies _ ih
  | conjugate e _ ih => exact entire_conjugate _ e ih
  | supergroup leHK _ ih => exact entire_supergroup leHK ih

#print axioms cellular_labelled_entire
end KiwiLean.R418
```

## `KiwiLean/R418/ComponentHalfGraphs.lean`

SHA-256: `8ceff1125353a86989231ee9ee414e3e65f920c314fcb647938c026673068a66`.

```lean
import KiwiLean.R418.BinaryShattering
import KiwiLean.R418.ComponentAction
import KiwiLean.R418.NamedTupleDenseStretch
import Mathlib.Data.Rat.Denumerable

/-! A stronger quotient exclusion that does not need Simon's theorem about a
parameter-defined binary *self-order*. A half-graph with a singleton on just one side
already shatters finite sets in the quotient. Use only a free finite permutation of each
lifted transversal and the one middle cut in a double-length list. -/
namespace KiwiLean.R418
open Filter
open scoped ENNReal
variable {α β : Type*}

private def cuts {k n : ℕ} (R : (Fin k→β)→β→Prop) (s : Fin n→β) :=
  ∀ c : Fin n,∃ x : Fin k→β,∀j,R x (s j) ↔ j<c

private theorem cuts_transport {H : Subgroup (Equiv.Perm β)} {k n : ℕ} (R : (Fin k→β)→β→Prop)
    (inv : ∀(g:H) (b : Fin k→β) y,R (g.val ∘ b) (g.val y) ↔ R b y)
    {s t : Fin n→β} (h : H) (align : ∀j,h.val (s j)=t j) (ok : cuts R s) : cuts R t := by
  intro c; obtain ⟨x,yes⟩ := ok c
  exact ⟨h.val ∘ x,fun j=> (align j) ▸ ((inv h x (s j)).trans (yes j))⟩

private theorem cuts_distinct {k n : ℕ} {R : (Fin k→β)→β→Prop} {s : Fin n→β} (ok : cuts R s) : Function.Injective s := by
  intro i j eq
  have no (u v : Fin n) (lt : u<v) (e : s u=s v) : False := by
    obtain ⟨x,yes⟩ := ok v; exact ((yes v).not.mpr (lt_irrefl _)) (e ▸ (yes u).mpr lt)
  exact le_antisymm (le_of_not_gt (fun h=>no j i h eq.symm)) (le_of_not_gt (fun h=>no i j h eq))

/-- The order-property test here is weaker than a definable self-order:
the cut markers have arbitrary fixed tuple width, may repeat, and are not required to
belong to the sequence of singleton object variables. Parameters can be folded into them. -/
def SingletonHalfGraphs (Q : Subgroup (Equiv.Perm β)) {k : ℕ}
    (ψ : (actionLanguage Q).Formula (Fin 0 ⊕ Fin k ⊕ Fin 1)) : Prop :=
  ∀n,∃s : Fin n→β,cuts (fun x y=>ψ.Realize (Sum.elim Fin.elim0 (Sum.elim x (fun _=>y)))) s

theorem component_halfgraphs_shatter [Infinite α] (G : Subgroup (Equiv.Perm α))
    (oligo : ∀n,Finite (TupleOrbits G α n))
    (Q : Subgroup (Equiv.Perm (GenuineComponents G ℚ))) (contains : (componentAction G ℚ).range ≤ Q)
    {k : ℕ} (ψ : (actionLanguage Q).Formula (Fin 0 ⊕ Fin k ⊕ Fin 1)) (half : SingletonHalfGraphs Q ψ) :
    ShatteredInAction Q ψ := by
  classical
  let β := GenuineComponents G ℚ
  let π := componentOf G ℚ
  let lift (g : G) : Q := ⟨componentPermutation G ℚ g,contains ⟨g,rfl⟩⟩
  let R (x : Fin k→β) (y : β) := ψ.Realize (Sum.elim Fin.elim0 (Sum.elim x (fun _=>y)))
  have inv (g : Q) (x) (y) : R (g.val ∘ x) (g.val y) ↔ R x y := by
    let v := Sum.elim (Fin.elim0 : Fin 0→β) (Sum.elim x (fun _:Fin 1=>y))
    have e : (actionLanguageEquiv Q g) ∘ v=Sum.elim Fin.elim0 (Sum.elim (g.val∘x) (fun _=>g.val y)) := by
      funext a; rcases a with t|t|t; exact Fin.elim0 t; rfl; rfl
    have H := FirstOrder.Language.StrongHomClass.realize_formula (actionLanguageEquiv Q g) ψ (v:=v)
    rw [e] at H; exact H
  let P (n : ℕ) (s : Fin n→Fin 1→α) := cuts R (fun j=>π (s j 0))
  obtain ⟨v,ind,all⟩ := hereditary_tuple_row_em G oligo ∅ 1 P (by
    intro n a b g _ mv
    have move (i : Fin n) : (lift g).val (π (a i 0))=π (b i 0) := congrArg π (mv i 0)
    exact ⟨cuts_transport R inv (lift g) move,cuts_transport R inv (lift g)⁻¹ (fun i=>((lift g).val.symm_apply_eq).mpr (move i).symm)⟩) (by
    intro n m a e ok c; obtain ⟨x,hx⟩ := ok (e c); exact ⟨x,fun j=>(hx (e j)).trans e.lt_iff_lt⟩) (by
    intro n; obtain ⟨s,hs⟩ := half n; refine ⟨fun i _ => (s i).out,?_⟩
    change cuts R (fun j=>π (s j).out); simpa only [π,Quotient.out_eq] using hs)
  let I (i : ℤ) := v i 0
  have iind : OrbitIndiscernibleOn G I Set.univ ∅ := by
    intro n p q _ _; obtain ⟨g,hg,hm⟩ := ind n p q
    exact ⟨g.val,g.property,hg,fun i=>hm i 0⟩
  obtain ⟨J,ji,copy⟩ := dense_copy_of_orbit_indiscernible G ∅ oligo I iind
  have jc (n) (f : Fin n ↪o ℚ) : cuts R (π∘J∘f) := by
    let e := (nonempty_orderEmbedding_of_finite_infinite (Fin n) ℤ).some
    obtain ⟨g,hg,_,hm⟩ := (copy n f e).symm
    exact cuts_transport R inv (lift ⟨g,hg⟩) (fun j=>congrArg π (hm j)) (all n e)
  have distinct : Function.Injective (π∘J) := by
    intro a b eq
    have no (a b : ℚ) (lt : a<b) (e : π (J a)=π (J b)) : False := by
      let row : Fin 2 → ℚ := Fin.cases a (fun _=>b)
      let emb : Fin 2↪oℚ := .ofStrictMono row (Fin.strictMono_iff_lt_succ.mpr (fun j=>by fin_cases j; exact lt))
      exact (by decide : (0:Fin 2)≠1) (cuts_distinct (jc 2 emb) e)
    exact le_antisymm (le_of_not_gt (fun h=>no b a h eq.symm)) (le_of_not_gt (fun h=>no a b h eq))
  let jj : ℚ↪α := ⟨J,fun _ _ h=>distinct (congrArg π h)⟩
  have free := freely_reorders_component_transversal jj ji (fun i j ne conn=>ne (distinct (Quotient.sound conn)))
  intro m
  let N := m+m+1
  let f := (nonempty_orderEmbedding_of_finite_infinite (Fin N) ℚ).some
  let base (i : Fin m) : Fin N := ⟨i.val,by dsimp [N]; omega⟩
  let mid : Fin N := ⟨m,by dsimp [N]; omega⟩
  refine ⟨Fin.elim0,fun j _=>π (J (f (base j))),?_⟩
  intro bits
  let sel (i : Fin m) : Fin N := ⟨if bits i=true then i.val else m+i.val,by split <;> dsimp [N] <;> omega⟩
  have inj : Function.Injective sel := by
    intro i j h; apply Fin.ext; have H := congrArg Fin.val h
    change (if bits i=true then i.val else m+i.val)=(if bits j=true then j.val else m+j.val) at H
    split at H <;> split at H <;> omega
  obtain ⟨σ,hs⟩ := Equiv.Perm.exists_extending_pair base sel (fun _ _ h=>Fin.ext (congrArg Fin.val h)) inj
  obtain ⟨g,hg,_,gm⟩ := free N f σ
  let h := lift ⟨g,hg⟩
  obtain ⟨x,hx⟩ := jc N f mid
  let answer := h.val.symm ∘ x
  have e : h.val ∘ answer=x := funext (fun i=> h.val.apply_symm_apply _)
  refine ⟨answer,?_⟩
  intro j
  have moved : h.val (π (J (f (base j))))=π (J (f (sel j))) := (congrArg π (gm (base j))).trans (congrArg (π∘J∘f) (hs j))
  have ev := inv h answer (π (J (f (base j)))); rw [e,moved] at ev
  change R answer (π (J (f (base j)))) ↔ bits j=true
  apply ev.symm.trans ((hx (sel j)).trans ?_)
  change (if bits j=true then j.val else m+j.val)<m ↔ bits j=true
  split <;> rename_i eq
  · exact iff_of_true j.isLt eq
  · exact iff_of_false (by omega) eq

#print axioms component_halfgraphs_shatter
end KiwiLean.R418
```

## `KiwiLean/R418/ClassificationReduction.lean`

SHA-256: `627e4ce61bde3b90f4dc66583d8baabe580f96cb01470b09accd69c9d9d417a3`.

```lean
import KiwiLean.R418.CellularLabelled
import KiwiLean.R418.UnlabelledLimitReduction
import KiwiLean.R418.ComponentHalfGraphs
import KiwiLean.R418.CountableTrace

/-! Simultaneous end-to-end *conditional* Cameron reduction in arbitrary degree. The
single remaining model-theoretic trichotomy is on arbitrary closed, countable, oligomorphic
actions and contains no growth assumption and no growth conclusion. It is not assumed as
a Lean axiom. Countable reduction, excluded alternatives, both genuine generating series,
and the growth-limit transfer are performed on the actual orbit coefficients. -/
namespace KiwiLean.R418
open Filter
open scoped NNReal ENNReal Topology
universe u
variable {α β : Type*}

theorem finiteAgreementClosure_idempotent (H : Subgroup (Equiv.Perm β)) :
    finiteAgreementClosure (finiteAgreementClosure H) = finiteAgreementClosure H := by
  apply le_antisymm _ (le_finiteAgreementClosure _)
  intro g hg S
  obtain ⟨f,hf,move⟩ := hg S
  obtain ⟨t,ht,atS⟩ := hf S
  exact ⟨t,ht,fun x hx=>(atS x hx).trans (move x hx)⟩

/-- The outstanding model-theoretic classification, quantified independently of a
Cameron target. Either a true hereditary cellular construction, a finite-tuple cut sequence
on singleton objects (including ordinary instability), or a recognised tuple coding grid.
No bound on any orbit coefficient is included. This formulates a consequence of the standard
structural classification (Bodor; Baldwin–Shelah/Laskowski on coding; unary stability).
It must itself be proved to remove the final classification condition. -/
def CountableStructureTrichotomy : Prop :=
  ∀ (β : Type u) [Countable β] [Infinite β] (Q : Subgroup (Equiv.Perm β)),
    finiteAgreementClosure Q=Q → (∀n,Finite (TupleOrbits Q β n)) →
    CellularGenerated Q ∨ (∃(k:ℕ)(ψ:(actionLanguage Q).Formula (Fin 0 ⊕ Fin k ⊕ Fin 1)),SingletonHalfGraphs Q ψ) ∨
      ∃ (p a b : ℕ) (φ : (actionLanguage Q).Formula (GridVariables p a b)),∀m,Nonempty (FormulaGrid Q φ m)

/-- The two noncellular alternatives of the countable classification are actually
impossible on this particular quotient. The first is not simply assumed to give a
self-order: lift the singleton row, cut it at its midpoint, and permute the transversal. -/
theorem quotient_cellular_of_trichotomy {α : Type u} [Countable α] [Infinite α]
    (classification : CountableStructureTrichotomy.{u}) (G : Subgroup (Equiv.Perm α))
    (oligo : ∀n,Finite (TupleOrbits G α n)) : QuotientCellularClassificationInput G := by
  classical
  intro hinf _ finite
  let β := GenuineComponents G ℚ
  let : Infinite β := hinf
  let : Countable β := Quotient.countable
  let K := (componentAction G ℚ).range
  let Q := finiteAgreementClosure K
  have cont : K≤Q := le_finiteAgreementClosure _
  have qfin (n) : Finite (TupleOrbits Q β n) := by
    let : Finite (TupleOrbits G α n) := oligo n
    let e := (component_tuple_orbits_embed G ℚ Q cont n).some
    exact Finite.of_injective e e.injective
  rcases classification β Q (finiteAgreementClosure_idempotent K) qfin with yes|⟨k,ψ,h⟩|⟨p,a,b,φ,h⟩
  · exact yes
  · exact (finite (shattering_liminf_top Q qfin ψ (component_halfgraphs_shatter G oligo Q cont ψ h))).elim
  · exact (finite (formula_grids_liminf_top Q qfin φ h)).elim

/-- At the labelled companion, the hereditary generators themselves entail the entire
quotient EGF; this analytic fact is not assumed as another outside theorem. -/
theorem labelled_limit_from_cellular_quotient [Infinite α] (G : Subgroup (Equiv.Perm α))
    (oligo : ∀n,Finite (TupleOrbits G α n)) (c : QuotientCellularClassificationInput G) :
    Tendsto (rootRate (tupleOrbitSeq G α)) atTop (𝓝 (liminf (rootRate (tupleOrbitSeq G α)) atTop)) := by
  apply labelled_limit_from_quotient_classification G oligo
  intro inf no finite
  exact (cellular_labelled_entire (c inf no finite)).2

/-- Simultaneous limits in arbitrary infinite degree. This reduces both global results to
the *same*, honest countable classification assertion, not an assumed quantitative palette
or an assumed convergence statement. -/
theorem cameron_limits_of_countable_structure_trichotomy {α : Type u} [Infinite α] [DecidableEq α]
    (classification : CountableStructureTrichotomy.{u}) (G : Subgroup (Equiv.Perm α))
    (oligo : ∀n,Finite (TupleOrbits G α n)) :
    Tendsto (rootRate (tupleOrbitSeq G α)) atTop (𝓝 (liminf (rootRate (tupleOrbitSeq G α)) atTop)) ∧
    Tendsto (rootRate (setOrbitSeq G α)) atTop (𝓝 (liminf (rootRate (setOrbitSeq G α)) atTop)) := by
  classical
  obtain ⟨D,count,inf,K,fin,counts⟩ := countable_model_orbit_counts G oligo
  let : Countable D := count.to_subtype; let : Infinite D := inf.to_subtype
  have classK := quotient_cellular_of_trichotomy classification K fin
  have L : tupleOrbitSeq K D=tupleOrbitSeq G α := funext (fun n=>by simp only [tupleOrbitSeq,(counts n).1])
  have U : setOrbitSeq K D=setOrbitSeq G α := funext (fun n=>by simp only [setOrbitSeq,(counts n).2])
  rw [←L,←U]
  exact ⟨labelled_limit_from_cellular_quotient K fin classK,unlabelled_limit_from_quotient_classification K fin classK⟩

#print axioms cameron_limits_of_countable_structure_trichotomy
end KiwiLean.R418
```

