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
    change cuts R (fun j=>π (s j).out)
    have eq : (fun j=>π (s j).out)=s := funext (fun j=>(s j).out_eq)
    rw [eq]; exact hs)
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
  have baseInj : Function.Injective base := by
    intro i j h; exact Fin.ext (congrArg (fun x : Fin N => x.val) h)
  obtain ⟨σ,hs⟩ := Equiv.Perm.exists_extending_pair base sel baseInj inj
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
