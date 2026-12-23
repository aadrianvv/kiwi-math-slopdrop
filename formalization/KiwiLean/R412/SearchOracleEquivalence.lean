import KiwiLean.R412.LPOracle

/-! The exact oracle returns the same *point* after replacing every printed
row occurrence by its finite ordinal, even in the presence of duplicates,
different cardinal parameters and different valid bit allowances. This is
a lexicographic uniqueness argument, not an equality assumption on
histories or on unsuccessful intermediate decision paths. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.Adaptive.ExactLP
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {m s t : ℕ} {P : System ι m} {Q : System κ m}
  {op : List ι} {oq : List κ}
structure SameRegion (P : System ι m) (Q : System κ m) : Prop where
  point : ∀x,P.feasible x ↔ Q.feasible x

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem SameRegion.lock {P : System ι m} {Q : System κ m} (H : SameRegion P Q) (r : Locks m) :
    ∀x,(locked P r).feasible x ↔ (locked Q r).feasible x := by
  intro x; simp only [locked_iff,H.point]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem SameRegion.least_eq (H : SameRegion P Q) {r : Locks m} {c : Point m} {v u : ℚ}
    (a : Least P r c v) (b : Least Q r c u) : v=u := by
  obtain ⟨x,hx,ex⟩:=a.1; obtain ⟨y,hy,ey⟩:=b.1
  apply le_antisymm
  · rw [←ey]; exact a.2 y ((H.lock r y).mpr hy)
  rw [←ex]; exact b.2 x ((H.lock r x).mp hx)

variable (H : SameRegion P Q) (allP : ∀i,i∈op) (allQ : ∀i,i∈oq)
  (pbox : P.box) (qbox : Q.box) (pb : P.bits s) (qb : Q.bits t)

include H allP allQ pbox qbox pb qb in
theorem same_sweep (r : Locks m) (fp : Face P r) (fq : Face Q r)
    (bp : FitBits r (queryBits m (Fintype.card ι) s)) (bq : FitBits r (queryBits m (Fintype.card κ) t))
    (l : List (Fin m)) : sweep P op s l r=sweep Q oq t l r := by
  induction l generalizing r with
  | nil=>rfl
  | cons i l ih =>
    obtain ⟨lp,lp'⟩:=minimize_spec allP pbox pb fp bp (unit_short i)
    obtain ⟨lq,lq'⟩:=minimize_spec allQ qbox qb fq bq (unit_short i)
    have E:=H.least_eq lp lq
    have fq':=fq.cons qbox lq
    rw [←E] at fq' lq'
    rw [sweep,sweep,←E,ih _ (fp.cons pbox lp) fq' lp' lq']

include H allP allQ pbox qbox pb qb in
theorem same_select (c : Point m) (fc : ∀j,Short s (c j)) (gc : ∀j,Short t (c j))
    {x : Point m} (px : P.feasible x) : select P op s c=select Q oq t c := by
  have P₀:=start_face px; have Q₀:=start_face ((H.point x).mp px)
  obtain ⟨lp,lp'⟩:=minimize_spec allP pbox pb P₀ (by simp [FitBits]) fc
  obtain ⟨lq,lq'⟩:=minimize_spec allQ qbox qb Q₀ (by simp [FitBits]) gc
  have E:=H.least_eq lp lq; have fq':=Q₀.cons qbox lq
  rw [←E] at fq' lq'
  rw [select,select,←E]
  exact same_sweep H allP allQ pbox qbox pb qb _ (P₀.cons pbox lp) fq' lp' lq' _

include H allP allQ pbox qbox pb qb in
theorem same_oracle (c : Point m) {x : Point m} (px : P.feasible x) :
    oracle P op s c=oracle Q oq t c := by
  unfold oracle
  apply same_select H allP allQ pbox qbox _ _ c (input_short s c) (input_short t c) px
  · exact fun i=>⟨(pb i).1.mono (Nat.le_add_right ..),fun j=>((pb i).2 j).mono (Nat.le_add_right ..)⟩
  exact fun i=>⟨(qb i).1.mono (Nat.le_add_right ..),fun j=>((qb i).2 j).mono (Nat.le_add_right ..)⟩

def ordinalRows (P : System ι m) (o : List ι) : System (Fin o.length) m :=
  ⟨fun i=>P.row (o.get i),fun i=>P.rhs (o.get i)⟩

omit [Fintype ι] [DecidableEq ι] in
theorem ordinal_region (P : System ι m) (o : List ι) (cover : ∀i,i∈o) : SameRegion P (ordinalRows P o) := by
  refine ⟨fun x=>⟨fun h j=>h (o.get j),?_⟩⟩
  intro h i; obtain ⟨j,hj⟩:=List.mem_iff_get.mp (cover i)
  rw [←hj]; exact h j

theorem ordinal_oracle (P : System ι m) (o : List ι) (cover : ∀i,i∈o) (s : ℕ)
    (hbox : P.box) (hb : P.bits s) {x : Point m} (hx : P.feasible x) (c : Point m) :
    oracle (ordinalRows P o) (List.finRange o.length) s c=oracle P o s c := by
  let R:=ordinal_region P o cover
  exact (same_oracle R cover List.mem_finRange hbox (fun x h=>hbox x ((R.point x).mpr h))
    hb (fun j=>hb (o.get j)) c hx).symm

#print axioms same_oracle
#print axioms ordinal_oracle
end KiwiLean.R412.Adaptive.ExactLP
