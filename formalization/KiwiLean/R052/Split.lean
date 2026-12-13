module

public import KiwiLean.R052.Growth
public import Mathlib.Data.Finset.Sigma

@[expose] public section

open Finset
namespace KiwiLean.R052
variable {α : Type*} [DecidableEq α] {P : Finset α} {q : ℕ} (H : Hull P q)

/-- Color by the two sides of the hyperplane spanned by F and y. -/
def Pencil :=
  ∀ F ⊆ P, F.card + 2 = q → ∀ y ∈ P, y ∉ F →
    ∃ c : α → Bool, ∀ a ∈ P, a ∉ F → ∀ b ∈ P, b ∉ F → a ≠ b →
      y ∉ ({a,b} : Finset α) → c a = c b → y ∉ H.cl (F ∪ {a,b})

def CanSplit :=
  ∀ X ⊆ P, ∀ a b : ℕ, a+b ≤ X.card →
    ∃ L R : Finset α, L ∪ R = P ∧ Disjoint L R ∧ H.cl L ⊆ L ∧ H.cl R ⊆ R ∧
      ∃ A ⊆ X, A ⊆ L ∧ A.card = a ∧ ∃ B ⊆ X, B ⊆ R ∧ B.card = b

def Occupied (X : Finset α) :=
  ∀ S ⊆ X, S.card = q → ∃ y ∈ H.cl S, y ∉ S

/-- The witnesses needed by the exponent reduction in growth_drop. -/
def Rich (X : Finset α) (m : ℕ) :=
  ∃ F A : Finset α, F.card ≤ q ∧ F ∪ A ⊆ X ∧
    ∃ Y ⊆ escaped H F A, Y.card = m ∧ Disjoint (H.cl Y) (H.cl A)

/-- If no fixed anchor set produces many points on the other side,
two points have identical signs in all the relevant pencils. -/
theorem avoiding_pair (pen : Pencil H) {X A L R : Finset α} (xp : X ⊆ P)
    (ax : A ⊆ X) (al : A ⊆ L) (lc : H.cl L ⊆ L) (rc : H.cl R ⊆ R)
    (dis : Disjoint L R) {m : ℕ} (poor : ¬ Rich H X m) (W : Finset (Finset α))
    (hw : ∀ F ∈ W, F ⊆ X ∧ F.card + 2 = q ∧ Disjoint F A)
    (big : 2^(W.card*m) < A.card) :
    ∃ U ⊆ A, U.card = 2 ∧ ∀ F ∈ W, ∀ y ∈ H.cl (F ∪ U), y ∉ F ∪ U → y ∉ R := by
  classical
  let Y (F : Finset α) := (escaped H F A ∩ R) \ F
  have sm (F) (hF : F ∈ W) : (Y F).card ≤ m := by
    by_contra! h
    obtain ⟨Z,hz,he⟩ := exists_subset_card_eq h.le
    have zr : Z ⊆ R := (hz.trans sdiff_subset).trans inter_subset_right
    exact poor ⟨F,A,by have := (hw F hF).2.1; omega,union_subset (hw F hF).1 ax,
      Z,(hz.trans sdiff_subset).trans inter_subset_left,he,Disjoint.mono ((H.mono zr).trans rc)
        ((H.mono al).trans lc) dis.symm⟩
  let I := W.sigma (fun F => Y F)
  have size : I.card ≤ W.card*m := by
    unfold I
    rw [card_sigma]
    simpa using sum_le_sum sm
  have pick (i : I) : ∃ c : α → Bool,
      ∀ a ∈ P, a ∉ i.val.1 → ∀ b ∈ P, b ∉ i.val.1 → a ≠ b →
      i.val.2 ∉ ({a,b} : Finset α) → c a = c b →
      i.val.2 ∉ H.cl (i.val.1 ∪ {a,b}) := by
    obtain ⟨hf,hy⟩ := mem_sigma.mp i.property
    obtain ⟨hy',h⟩ := mem_sdiff.mp hy
    exact pen _ ((hw _ hf).1.trans xp) (hw _ hf).2.1 _
      ((mem_escaped H).mp (mem_inter.mp hy').1).1 h
  choose c hc using pick
  let tag (a : α) : I → Bool := fun i => c i a
  have cap : (univ : Finset (I → Bool)).card < A.card := by
    simpa using lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) size) big
  obtain ⟨a,ha,b,hb,ab,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to cap
    (f := tag) (fun _ _ => mem_univ _)
  have ua : ({a,b} : Finset α) ⊆ A := insert_subset ha (singleton_subset_iff.mpr hb)
  refine ⟨_,ua,card_pair ab,?_⟩
  intro F hf y hy hnot yr
  have ye : y ∈ escaped H F A := (mem_escaped H).mpr
    ⟨H.inside _ hy, fun h => disjoint_left.mp dis (lc (H.mono al h)) yr,
      _,ua,(card_pair ab).le,hy⟩
  let i : I := ⟨⟨F,y⟩, mem_sigma.mpr ⟨hf,
    mem_sdiff.mpr ⟨mem_inter.mpr ⟨ye,yr⟩,fun h => hnot (mem_union_left _ h)⟩⟩⟩
  have da := disjoint_left.mp (hw F hf).2.2.symm
  exact hc i a (xp (ax ha)) (da ha) b (xp (ax hb)) (da hb) ab
    (fun h => hnot (mem_union_right _ h)) (congrFun eq i) hy

def blockSize (q m : ℕ) :=
  let b := 2^m+1
  q + 2^(2^b*m) + 1 + b

/-- Two points in each half allow us to exclude both sides in turn.
This is the only use of q ≥ 4. -/
theorem rich_of_occupied (pen : Pencil H) (sp : CanSplit H) (hq : 4 ≤ q)
    {X : Finset α} (xp : X ⊆ P) (occ : Occupied H X)
    {m : ℕ} (size : blockSize q m ≤ X.card) : Rich H X m := by
  classical
  by_contra poor
  let b := 2^m+1
  let a := 2^(2^b*m)+1
  have large : q+a+b ≤ X.card := by unfold blockSize at size; dsimp [a,b]; omega
  have qx : q ≤ X.card := (Nat.le_add_right q a).trans ((Nat.le_add_right _ b).trans large)
  obtain ⟨E,ex,ec⟩ := exists_subset_card_eq ((Nat.sub_le q 4).trans qx)
  obtain ⟨L,R,cover,dis,lc,rc,A,ax,al,ac,B,bx,br,bc⟩ :=
    sp (X \ E) (sdiff_subset.trans xp) a b (by rw [card_sdiff_of_subset ex]; omega)
  have ea : Disjoint E A := disjoint_left.mpr fun _ he ha => (mem_sdiff.mp (ax ha)).2 he
  have eb : Disjoint E B := disjoint_left.mpr fun _ he hb => (mem_sdiff.mp (bx hb)).2 he
  have ab := Disjoint.mono al br dis
  have ax' := ax.trans sdiff_subset
  have bx' := bx.trans sdiff_subset
  let W := (B.powersetCard 2).image (fun V => E ∪ V)
  have hw (F) (hf : F ∈ W) : F ⊆ X ∧ F.card + 2 = q ∧ Disjoint F A := by
    obtain ⟨V,hv,rfl⟩ := mem_image.mp hf
    obtain ⟨vb,vc⟩ := mem_powersetCard.mp hv
    refine ⟨union_subset ex (vb.trans bx'),?_,disjoint_union_left.mpr
      ⟨ea,disjoint_of_subset_left vb ab.symm⟩⟩
    rw [card_union_of_disjoint (disjoint_of_subset_right vb eb)]; omega
  have wc : W.card ≤ 2^b := calc
    _ ≤ (B.powersetCard 2).card := card_image_le
    _ ≤ B.powerset.card := card_le_card fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1
    _ = _ := by rw [card_powerset,bc]
  obtain ⟨U,ua,uc,hu⟩ := avoiding_pair H pen xp ax' al lc rc dis poor W hw
    (by rw [ac]; exact Nat.lt_succ_of_le (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ wc)))
  have eu := disjoint_of_subset_right ua ea
  have ub := disjoint_of_subset_left ua ab
  have w (F) (hf : F ∈ ({E ∪ U} : Finset (Finset α))) :
      F ⊆ X ∧ F.card + 2 = q ∧ Disjoint F B := by
    rw [mem_singleton.mp hf]
    exact ⟨union_subset ex (ua.trans ax'), by rw [card_union_of_disjoint eu]; omega,
      disjoint_union_left.mpr ⟨eb,ub⟩⟩
  obtain ⟨V,vb,vc,hv⟩ := avoiding_pair H pen xp bx' br rc lc dis.symm poor _ w
    (by rw [card_singleton,one_mul,bc]; exact Nat.lt_succ_self _)
  have wf : E ∪ V ∈ W := mem_image.mpr ⟨V,mem_powersetCard.mpr ⟨vb,vc⟩,rfl⟩
  have d := disjoint_of_subset_right ua (hw _ wf).2.2
  obtain ⟨y,hy,hn⟩ := occ _ (union_subset (hw _ wf).1 (ua.trans ax'))
    (by rw [card_union_of_disjoint d,uc]; exact (hw _ wf).2.1)
  have yp := H.inside _ hy
  rw [← cover,mem_union] at yp
  rcases yp with yl|yr
  · rw [union_right_comm] at hn hy
    exact hv _ (mem_singleton_self _) y hy hn yl
  · exact hu _ wf y hy hn yr

end KiwiLean.R052
