module

public import KiwiLean.R052.Blocks
public import KiwiLean.R052.Spacing

@[expose] public section

/-! R052. Stabilize the part of a hull on the far side of a cut. -/
open Finset
namespace KiwiLean.R052
variable {α : Type*} [DecidableEq α] {P : Finset α} {q m : ℕ} (H : Hull P q) (f : α → ℕ)

private def agree (A B : Finset α) (z : α) (F : Finset α) :=
  ∀ y, f z ≤ f y → (y ∈ H.cl (A ∪ F) ↔ y ∈ H.cl (B ∪ F))

/-- If there are no across-cut witnesses, all the right-hand traces for
a fixed set of anchors live in a common set of at most m points. -/
private theorem trace_bound (ord : OrderedHull H f) {X L F : Finset α} {z : α}
    (xp : X ⊆ P) (poor : ¬ Across H X m) (lx : L ⊆ X) (fx : F ⊆ X)
    (fq : F.card ≤ q) (lz : Before f L {z}) :
    ∃ S : Finset α, S.card ≤ m ∧ ∀ T ⊆ L, T.card ≤ q →
      (H.cl (T ∪ F)).filter (fun y => f z ≤ f y) ⊆ S := by
  classical
  let S := P.filter fun y => f z ≤ f y ∧ ∃ T ⊆ L, T.card ≤ q ∧ y ∈ H.cl (T ∪ F)
  refine ⟨S, ?_, ?_⟩
  · by_contra! h
    obtain ⟨Y,ys,yc⟩ := exists_subset_card_eq h.le
    have yp : Y ⊆ P := ys.trans (filter_subset _ _)
    refine poor ⟨F,L,fq,union_subset fx lx,Y,yp,yc,disjoint_left.mpr ?_,
      fun y hy => (mem_filter.mp (ys hy)).2.2⟩
    intro x hy hl
    obtain ⟨a,ha,_,_,ax,_⟩ := ord.between Y yp x hy
    obtain ⟨_,_,b,hb,_,xb⟩ := ord.between L (lx.trans xp) x hl
    exact (lz b hb z (mem_singleton_self _)).not_ge
      (((mem_filter.mp (ys ha)).2.1.trans ax).trans xb)
  · intro T ht tq y hy
    obtain ⟨h,le⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨H.inside _ h,le,T,ht,tq,h⟩

/-- Among enough consecutive blocks there is a pair with identical traces.
This constructs one positive instance of each admissible pair of lengths. -/
private theorem agreeing_pair (ord : OrderedHull H f) {X U : Finset α}
    (xp : X ⊆ P) (poor : ¬ Across H X m) (ux : U ⊆ X)
    (size : q*(2^m+1)+(1+q) ≤ U.card) (a b : ℕ) (aq : a ≤ q) (bq : b ≤ q) :
    ∃ (A B : Finset α) (z : α) (F : Finset α), A ∪ B ∪ {z} ∪ F ⊆ U ∧
      Before f A B ∧ Before f (A ∪ B) {z} ∧ Before f {z} F ∧
      A.card = a ∧ B.card = a ∧ F.card = b ∧ agree H f A B z F := by
  classical
  have inj := ord.inj.mono (coe_subset.mpr (ux.trans xp))
  obtain ⟨L,R,lr,lc,rc,before⟩ := split_before f inj (q*(2^m+1)) (1+b) (by omega)
  obtain ⟨lu,ru⟩ := union_subset_iff.mp lr
  obtain ⟨Z,F,zf,zc,fc,zf'⟩ := split_before f (inj.mono (coe_subset.mpr ru)) 1 b rc.ge
  obtain ⟨z,rfl⟩ := card_eq_one.mp zc
  obtain ⟨zr,fr⟩ := union_subset_iff.mp zf
  have lz : Before f L {z} := fun x hx y hy => before x hx y (zr hy)
  obtain ⟨S,sc,hs⟩ := trace_bound H f ord xp poor (lu.trans ux) ((fr.trans ru).trans ux)
    (fc.le.trans bq) lz
  obtain ⟨W,hw,wb⟩ := many_blocks f (inj.mono (coe_subset.mpr lu)) a (2^m+1)
    ((Nat.mul_le_mul_right _ aq).trans lc.ge)
  let tag (i : Fin (2^m+1)) := (H.cl (W i ∪ F)).filter fun y => f z ≤ f y
  have cap : S.powerset.card < (univ : Finset (Fin (2^m+1))).card := by
    rw [card_powerset,card_univ,Fintype.card_fin]
    exact Nat.lt_succ_of_le (Nat.pow_le_pow_right (by decide) sc)
  obtain ⟨i,_,j,_,ne,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to cap (f := tag)
    (fun i _ => mem_powerset.mpr (hs _ (hw i).1 ((hw i).2.le.trans aq)))
  obtain ⟨i,j,lt,e⟩ : ∃ i j, i < j ∧ tag i = tag j := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact ⟨i,j,lt,e⟩
    · exact ⟨j,i,gt,e.symm⟩
  have wl := union_subset (hw i).1 (hw j).1
  refine ⟨W i,W j,z,F,union_subset (union_subset (wl.trans lu) (zr.trans ru)) (fr.trans ru),
    wb i j lt,fun x hx => lz x (wl hx),zf',(hw i).2,(hw j).2,fc,?_⟩
  intro y hy
  simpa only [tag,mem_filter,hy,and_true] using (show y ∈ tag i ↔ y ∈ tag j by rw [e])

private theorem left_ramsey (α : Type*) [DecidableEq α] (q m t : ℕ) :
    ∃ N : ℕ, ∀ {P : Finset α} (H : Hull P q) (f : α → ℕ), OrderedHull H f →
      ∀ X ⊆ P, N ≤ X.card → ¬ Across H X m →
      ∃ U ⊆ X, t ≤ U.card ∧
        ∀ A B z F, A ∪ B ∪ {z} ∪ F ⊆ U → Before f A B → Before f (A ∪ B) {z} →
          Before f {z} F → A.card = B.card → A.card ≤ q → F.card ≤ q → agree H f A B z F := by
  obtain ⟨N,hN⟩ := block_ramsey α q (max t (q*(2^m+1)+(1+q)))
  refine ⟨N,?_⟩
  intro P H f ord X xp size poor
  obtain ⟨U,ux,uc,mono⟩ := hN X size f (ord.inj.mono (coe_subset.mpr xp)) (agree H f)
  obtain ⟨ut,large⟩ := max_le_iff.mp uc
  refine ⟨U,ux,ut,?_⟩
  intro A B z F sub ab bz zf eq aq fq
  obtain ⟨A',B',z',F',sub',ab',bz',zf',ac',bc',fc',h⟩ :=
    agreeing_pair H f ord xp poor ux large _ _ aq fq
  exact (mono A B z F A' B' z' F' sub sub' ab bz zf ab' bz' zf'
    eq ac'.symm bc'.symm fc'.symm aq fq).mpr h

private theorem reverse_order (ord : OrderedHull H f) :
    OrderedHull H (fun x => P.sup f - f x) := by
  refine ⟨?_,?_,ord.extreme⟩
  · intro x hx y hy eq
    have ax : f x ≤ P.sup f := le_sup hx
    have ay : f y ≤ P.sup f := le_sup hy
    apply ord.inj hx hy
    dsimp only at eq
    omega
  · intro S sp y hy
    obtain ⟨a,ha,b,hb,ay,yb⟩ := ord.between S sp y hy
    exact ⟨b,hb,a,ha,Nat.sub_le_sub_left yb _,Nat.sub_le_sub_left ay _⟩

omit [DecidableEq α] in
private theorem reverse_before {A B : Finset α} (bp : B ⊆ P) (h : Before f A B) :
    Before (fun x => P.sup f - f x) B A := by
  intro b hb a ha
  have bound : f b ≤ P.sup f := le_sup (bp hb)
  have := h a ha b hb
  dsimp only
  omega

/-- Stabilize first for the original order, then for its reversal. -/
theorem stable_ramsey (α : Type*) [DecidableEq α] (q m t : ℕ) :
    ∃ N : ℕ, ∀ {P : Finset α} (H : Hull P q) (f : α → ℕ), OrderedHull H f →
      ∀ X ⊆ P, N ≤ X.card → ¬ Across H X m →
      ∃ U ⊆ X, t ≤ U.card ∧ Stable H f U := by
  obtain ⟨n,hn⟩ := left_ramsey α q m t
  obtain ⟨N,hN⟩ := left_ramsey α q m n
  refine ⟨N,?_⟩
  intro P H f ord X xp size poor
  obtain ⟨V,vx,vc,left⟩ := hN H f ord X xp size poor
  have poorV : ¬ Across H V m := by
    rintro ⟨F,A,fq,sub,h⟩
    exact poor ⟨F,A,fq,sub.trans vx,h⟩
  obtain ⟨U,uv,uc,right⟩ := hn H _ (reverse_order H f ord) V (vx.trans xp) vc poorV
  refine ⟨U,uv.trans vx,uc,fun A B z F sub => left A B z F (sub.trans uv),?_⟩
  intro A B z F sub ba zab fz eq aq fq y hy
  have up := (uv.trans vx).trans xp
  obtain ⟨abzp,_⟩ := union_subset_iff.mp (sub.trans up)
  obtain ⟨abp,zp⟩ := union_subset_iff.mp abzp
  exact right A B z F sub (reverse_before f (subset_union_left.trans abp) ba)
    (reverse_before f abp zab) (reverse_before f zp fz) eq aq fq y (Nat.sub_le_sub_left hy _)

end KiwiLean.R052
