module

public import KiwiLean.R052.Stability
public import KiwiLean.R052.Descent

@[expose] public section

/-! R052. An order-compatible closure of bounded Carathéodory number.
We first lower the degree of polynomial growth, then the slope of affine growth.
Neither induction uses general position. -/

open Finset
namespace KiwiLean.R052

variable {α : Type*} [DecidableEq α] {P : Finset α} {q : ℕ} (H : Hull P q)

def HasHole (n : ℕ) := ∃ S ⊆ P, S.card = n ∧ EmptyOn H S

private theorem occupied_or_hole {X : Finset α} {n l : ℕ} (xp : X ⊆ P)
    (qx : q < X.card) (nx : n ≤ X.card) (ql : q ≤ l)
    (u : Uniform (fun T => (H.cl T).card) X l) :
    Occupied H X ∨ HasHole H n := by
  by_cases occ : Occupied H X
  · exact Or.inl occ
  unfold Occupied at occ
  push Not at occ
  obtain ⟨B,hb,bc,be⟩ := occ
  have eq := eq_of_subset_of_card_le (H.ext (hb.trans xp))
    (card_le_card (show H.cl B ⊆ B from fun y hy => be y hy))
  have empty := empty_of_unoccupied H qx (fun S hs sc => by
    have e := u _ hs _ hb (sc.trans bc.symm) (sc.le.trans ql)
    dsimp only at e
    rw [e,← eq,bc]) xp
  obtain ⟨S,hs,hc⟩ := exists_subset_card_eq nx
  exact Or.inr ⟨S,hs.trans xp,hc,fun T ht => empty T (ht.trans hs)⟩

/-- Either we already have a hole, we can lower the growth exponent on m
new points, or we can localize hull witnesses on t old points. -/
theorem ordered_step (α : Type*) [DecidableEq α] (q n m t r C : ℕ) :
    ∃ N : ℕ, ∀ {P : Finset α} (H : Hull P q) (f : α → ℕ), OrderedHull H f →
      ∀ X ⊆ P, N ≤ X.card → Growth H X (r+1) C →
        HasHole H n ∨ (∃ Y ⊆ P, Y.card = m ∧ Growth H Y r (q*(q*C*(q+q)^r))) ∨
          Localized H X t := by
  let l := q+q*m+2*q+t+1
  let b := C*l^(r+1)
  obtain ⟨a,ha⟩ := stable_ramsey α q m (2*q+2*t+1)
  obtain ⟨N,hN⟩ := uniform_ramsey α b l (a+b+q+n+1)
  refine ⟨N,?_⟩
  intro P H f ord X xp big g
  have bound (T : Finset α) (tx : T ⊆ X) (tl : T.card ≤ l) : (H.cl T).card ≤ b := by
    by_cases ne : T.Nonempty
    · exact (g _ tx ne).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left tl _))
    have emp : H.cl T = ∅ := eq_empty_of_forall_notMem fun y hy => by
      obtain ⟨x,hx,_⟩ := ord.between T (tx.trans xp) y hy
      exact ne ⟨x,hx⟩
    simp [emp]
  obtain ⟨U,ux,uc,u⟩ := hN X big _ bound
  have up := ux.trans xp
  rcases occupied_or_hole H up (by omega) (show n ≤ U.card by omega)
      (by unfold l; omega) u with occ | done
  · right
    by_cases rich : Across H U m
    · left
      obtain ⟨F,A,hf,hs,Y,yp,yc,dis,wit⟩ := rich
      refine ⟨Y,yp,yc,growth_drop_of_witnesses H (w := q) (X := U)
        (fun S h => g S (h.trans ux)) u hf hs ?_ dis (by unfold l; rw [yc]; omega)⟩
      intro y hy
      obtain ⟨T,ta,tc,mem⟩ := wit y hy
      exact ⟨T,ta,tc,by rwa [union_comm]⟩
    right
    obtain ⟨V,vu,vc,stable⟩ := ha H f ord U up (by omega) rich
    have vp := vu.trans up
    obtain ⟨L,W,Z,R,sub,lc,rc,wc,hL,hR,dis,space⟩ :=
      spaced_subset f (ord.inj.mono (coe_subset.mpr vp)) q t vc
    have loc := localize H ord stable vp sub lc rc hL hR dis space
    simp only [union_subset_iff] at sub
    obtain ⟨⟨⟨lv,wv⟩,_⟩,rv⟩ := sub
    have incl := (union_subset (union_subset lv rv) wv).trans vu
    have ec : (L ∪ R).card ≤ 2*q := by have := card_union_le L R; omega
    have sl : (L ∪ R ∪ W).card ≤ l := by
      have := card_union_le (L ∪ R) W
      unfold l
      omega
    have ind := independent_of_uniform H up (show b < U.card by omega)
      (fun S h => bound S (h.trans ux)) u incl sl
    exact ⟨L ∪ R,W,incl.trans ux,ec,wc,fun x hx => ind x (mem_union_right _ hx),
      fun T h => occ T ((h.trans wv).trans vu),loc⟩
  · exact Or.inl done

theorem affine_holes (α : Type*) [DecidableEq α] (q n C D : ℕ) :
    ∃ N : ℕ, ∀ {P : Finset α} (H : Hull P q) (f : α → ℕ), OrderedHull H f →
      ∀ X ⊆ P, N ≤ X.card → AffineGrowth H X C D → HasHole H n := by
  induction C generalizing D with
  | zero =>
    refine ⟨D+1, fun H _ _ X xp big g => ?_⟩
    have := (card_le_card (H.ext xp)).trans (g X Subset.rfl (card_pos.mp (by omega)))
    simp only [zero_mul,zero_add] at this
    omega
  | succ C ih =>
    obtain ⟨m,step⟩ := ih ((C+1)*(2*q)+D)
    let K := C+1+D
    let a := q*(q*K)+1
    obtain ⟨N,hN⟩ := ordered_step α q n a (q*m) 0 K
    refine ⟨N,fun H f ord X xp big g => ?_⟩
    have linear : Growth H X (0+1) K := by
      intro S sx pos
      rw [pow_one]
      unfold K
      rw [Nat.add_mul]
      exact (g _ sx pos).trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right D (card_pos.mpr pos)) _)
    rcases hN H f ord X xp big linear with done | ⟨Y,yp,yc,bound⟩ | loc
    · exact done
    · have h := (card_le_card (H.ext yp)).trans (bound Y Subset.rfl
        (card_pos.mp (by rw [yc]; exact Nat.succ_pos _)))
      rw [pow_zero,mul_one,pow_zero,mul_one,yc] at h
      exact False.elim ((Nat.lt_succ_self _).not_ge h)
    · obtain ⟨Y,yp,yc,lower⟩ := decrease_slope H ord xp loc g
      exact step H f ord Y yp yc.ge lower

theorem ordered_growth_holes (α : Type*) [DecidableEq α] (q n r C : ℕ) :
    ∃ N : ℕ, ∀ {P : Finset α} (H : Hull P q) (f : α → ℕ), OrderedHull H f →
      ∀ X ⊆ P, N ≤ X.card → Growth H X r C → HasHole H n := by
  induction r generalizing C with
  | zero =>
    refine ⟨C+1, fun H _ _ X xp big g => ?_⟩
    have := (card_le_card (H.ext xp)).trans (g X Subset.rfl (card_pos.mp (by omega)))
    simp only [pow_zero,mul_one] at this
    omega
  | succ r ih =>
    obtain ⟨m,step⟩ := ih (q*(q*C*(q+q)^r))
    obtain ⟨t,linear⟩ := affine_holes α q n (C*(2*q+1)^(r+1)) 0
    obtain ⟨N,hN⟩ := ordered_step α q n m t r C
    refine ⟨N,fun H f ord X xp big g => ?_⟩
    rcases hN H f ord X xp big g with done | ⟨Y,yp,yc,lower⟩ | loc
    · exact done
    · exact step H f ord Y yp yc.ge lower
    · obtain ⟨W,wx,wc,gw⟩ := linear_of_localized H loc g
      exact linear H f ord W (wx.trans xp) wc.ge (fun S sw ne => by
        simpa only [pow_one,Nat.add_zero] using gw S sw ne)

/-- A bound on the closure of every q-set suffices, even if some of those
sets have redundant generators. -/
theorem ordered_holes (α : Type*) [DecidableEq α] (q n C : ℕ) :
    ∃ N : ℕ, ∀ P : Finset α, N ≤ P.card → ∀ (H : Hull P q) (f : α → ℕ), OrderedHull H f →
      (∀ T ⊆ P, T.card = q → (H.cl T).card ≤ C) → HasHole H n := by
  obtain ⟨N,hN⟩ := ordered_growth_holes α q n q C
  refine ⟨max q N, fun P big H f ord cap => ?_⟩
  exact hN H f ord P Subset.rfl (max_le_iff.mp big).2 (growth_of_cap H (max_le_iff.mp big).1 cap)

#print axioms ordered_holes

end KiwiLean.R052
