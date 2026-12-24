import KiwiLean.R404.ExteriorArms
import KiwiLean.R404.GateFanCurves

/-! The four outer contacts must alternate. If adjacent contacts have
the same colour, the two complementary arcs of the rim complete
disjoint perpendicular crossings, contradicting the Hex intersection
theorem. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set Clock
open scoped Classical

variable {n R m : ℕ} {z : Site} {ω : Config}

private theorem wrap_walk (rp : 2 ≤ R) {x y : Site} (hx : latticeDist 0 x = R)
    (hy : latticeDist 0 y = R) :
    Walk {q | latticeDist 0 q = R ∧
      (rimKey R q ≤ rimKey R x ∨ rimKey R y ≤ rimKey R q)} x y := by
  let a := rimAt R 0
  let b := rimAt R (8*R-1)
  have ea : latticeDist 0 a = R := Int.ofNat_inj.mp (rimAt_dist le_rfl (by omega))
  have eb : latticeDist 0 b = R := Int.ofNat_inj.mp (rimAt_dist (by omega) (by omega))
  have ka : rimKey R a = 0 := key_rimAt le_rfl (by omega)
  have kb : rimKey R b = 8*R-1 := key_rimAt (by omega) (by omega)
  have step : adjacent a b := by
    simp only [a,b,rimAt,adjacent,abs_eq_max_neg]
    split_ifs <;> dsimp only <;> omega
  have P := (rim_walk rp ea hx (ka.trans_le (rim_bounds rp hx).1)).symm
  have Q := (rim_walk rp hy eb (by have := rim_bounds rp hy; omega)).symm
  let V := {q | latticeDist 0 q = R ∧
      (rimKey R q ≤ rimKey R x ∨ rimKey R y ≤ rimKey R q)}
  refine Walk.trans ?_ (Q.mono (V:=V) (fun _ h => ⟨h.1,Or.inr h.2.1⟩))
  exact Walk.tail (P.mono (V:=V) (fun _ h => ⟨h.1,Or.inl h.2.2⟩)) step
    ⟨eb,Or.inr Q.1.2.1⟩

namespace Exterior
variable (A : Exterior n z R m ω)

def contact (i : Bool × Bool) : Site := A.hit i.1 i.2 - z

theorem radius (i : Bool × Bool) : latticeDist 0 (A.contact i) = R := by
  simpa only [contact,latticeDist,sub_zero] using A.edge i.1 i.2

theorem gap {i j : Bool × Bool} (h : i.1 ≠ j.1) :
    2*m < latticeDist (A.contact i) (A.contact j) := by
  have eq : j.1 = !i.1 := by cases hi : i.1 <;> cases hj : j.1 <;> simp_all
  rw [← latticeDist_add_left z,contact,contact,add_sub_cancel,add_sub_cancel,eq]
  exact A.apart i.1 i.2 j.2 _ (A.road _ _).target_mem (by rw [A.edge]; omega)
    _ (A.road _ _).target_mem

private theorem close_pair (inB : boxAround z R ⊆ axisRectangle 0 0 n n)
    {i j : Bool × Bool} (ne : i ≠ j) (eq : i.1 = j.1)
    {D : Set Site} (rim : ∀ q ∈ D, latticeDist 0 q = R)
    (path : Walk D (A.contact i) (A.contact j)) :
    ∃ V ⊆ axisRectangle 0 0 n n, (∀ x ∈ V,
      (R < latticeDist z x ∧ ω x = !i.1) ∨ x-z ∈ D) ∧
      ∃ a b, face n i.1 true a ∧ face n i.1 false b ∧ Walk V a b := by
  let V := {x | x ∈ axisRectangle 0 0 n n ∧
    ((R < latticeDist z x ∧ ω x = !i.1) ∨ x-z ∈ D)}
  have sub (l : Bool × Bool) (hs : l.1 = i.1) (hl : A.contact l ∈ D) :
      A.region l.1 l.2 ⊆ V := by
    intro x hx
    refine ⟨A.board _ _ hx,?_⟩
    rcases A.outer _ _ hx with h|out
    · exact Or.inr (h.symm ▸ hl)
    exact Or.inl ⟨lt_of_not_ge (show ¬ latticeDist z x ≤ R from out),by rw [A.colour _ _ _ hx,hs]⟩
  have bridge : Walk V (A.hit i.1 i.2) (A.hit j.1 j.2) := by
    have H := path.add_left (V:=V) z (by
      intro q hq
      refine ⟨inB ?_,by right; rwa [add_sub_cancel_left]⟩
      change latticeDist z (z+q) ≤ R
      simpa only [latticeDist,sub_zero,add_sub_cancel_left] using (rim q hq).le)
    simpa only [contact,add_sub_cancel] using H
  have walk := ((A.road _ _).mono (sub i rfl path.1)).trans
    (bridge.trans ((A.road _ _).mono (sub j eq.symm path.target_mem)).symm)
  refine ⟨V,fun _ h => h.1,fun _ h => h.2,?_⟩
  have hi := A.side i.1 i.2
  have hj := A.side j.1 j.2
  have nn : i.2 ≠ j.2 := fun h => ne (Prod.ext eq h)
  cases v : i.2 <;> cases u : j.2
  · exact (nn (v.trans u.symm)).elim
  · exact ⟨_,_,by rw [eq,←u]; exact hj,by rw [←v]; exact hi,walk.symm⟩
  · exact ⟨_,_,by rw [←v]; exact hi,by rw [eq,←u]; exact hj,walk⟩
  exact (nn (v.trans u.symm)).elim

private theorem conflict (np : 0 < n) (inB : boxAround z R ⊆ axisRectangle 0 0 n n)
    {i j l k : Bool × Bool} (ne : i ≠ j) (ne' : l ≠ k)
    (same : i.1 = j.1) (other : l.1 = k.1) (inv : l.1 = !i.1)
    {D E : Set Site} (rim : ∀ q ∈ D, latticeDist 0 q = R)
    (rim' : ∀ q ∈ E, latticeDist 0 q = R) (dis : Disjoint D E)
    (p : Walk D (A.contact i) (A.contact j)) (q : Walk E (A.contact l) (A.contact k)) : False := by
  obtain ⟨V,v,allV,a,b,ha,hb,P⟩ := A.close_pair inB ne same rim p
  obtain ⟨W,w,allW,c,d,hc,hd,Q⟩ := A.close_pair inB ne' other rim' q
  rw [inv] at hc hd allW
  obtain ⟨x,hx,hy⟩ := face_meet np ha hb hc hd v w P Q
  rcases allV x hx with ⟨h,g⟩|h <;> rcases allW x hy with ⟨h',g'⟩|h'
  · have eq := g.symm.trans g'
    cases i.1 <;> simp_all
  · exact h.ne' (by simpa only [latticeDist,sub_zero] using rim' _ h')
  · exact h'.ne' (by simpa only [latticeDist,sub_zero] using rim _ h)
  exact disjoint_left.mp dis h h'

private theorem opposite {i j l : Bool × Bool} (ne : i ≠ j) (a : i ≠ l) (b : j ≠ l)
    (same : i.1 = j.1) : l.1 = !i.1 := by
  have ii : i.2 ≠ j.2 := fun h => ne (Prod.ext same h)
  by_contra miss
  have eq : i.1 = l.1 := by cases hi : i.1 <;> cases hl : l.1 <;> simp_all
  have u : i.2 ≠ l.2 := fun h => a (Prod.ext eq h)
  have v : j.2 ≠ l.2 := fun h => b (Prod.ext (same.symm.trans eq) h)
  cases hi : i.2 <;> cases hj : j.2 <;> cases hl : l.2 <;> simp_all

theorem ordering (np : 0 < n) (rp : 2 ≤ R) (inB : boxAround z R ⊆ axisRectangle 0 0 n n) :
    ∃ f : Fin 4 ≃ Bool × Bool, Monotone (fun i => rimKey R (A.contact (f i))) ∧
      ∃ c : Bool, ∀ i, (!(f i).1) = parityColor c i := by
  let e : Fin 4 ≃ Bool × Bool := (Fintype.equivFinOfCardEq (by decide : Fintype.card (Bool × Bool) = 4)).symm
  let key := fun i => rimKey R (A.contact (e i))
  let f := (Tuple.sort key).trans e
  have order : Monotone (fun i => rimKey R (A.contact (f i))) := Tuple.monotone_sort key
  have strict {i j : Fin 4} (lt : i < j) (diff : (f i).1 ≠ (f j).1) :
      rimKey R (A.contact (f i)) < rimKey R (A.contact (f j)) := by
    refine lt_of_le_of_ne (order lt.le) ?_
    intro eq
    have same := (rimAt_key (A.radius (f i))).symm.trans
      ((congrArg (rimAt (R:ℤ)) eq).trans (rimAt_key (A.radius (f j))))
    have := A.gap diff
    rw [same,latticeDist_self] at this
    omega
  have walk {i j : Fin 4} (le : i ≤ j) :=
    rim_walk rp (A.radius (f i)) (A.radius (f j)) (order le)
  have first : (f 0).1 ≠ (f 1).1 := by
    intro same
    have a := opposite (f.injective.ne (by decide : (0:Fin 4) ≠ 1))
      (f.injective.ne (by decide : (0:Fin 4) ≠ 2)) (f.injective.ne (by decide : (1:Fin 4) ≠ 2)) same
    have b := opposite (f.injective.ne (by decide : (0:Fin 4) ≠ 1))
      (f.injective.ne (by decide : (0:Fin 4) ≠ 3)) (f.injective.ne (by decide : (1:Fin 4) ≠ 3)) same
    have gap := strict (by decide : (1:Fin 4) < 2) (by rw [←same,a]; simp)
    exact A.conflict np inB (f.injective.ne (by decide)) (f.injective.ne (by decide))
      same (a.trans b.symm) a (fun _ h => h.1) (fun _ h => h.1)
      (disjoint_left.mpr fun _ h h' => gap.not_ge (h'.2.1.trans h.2.2))
      (walk (by decide)) (walk (by decide))
  have mid : (f 1).1 ≠ (f 2).1 := by
    intro same
    have a := opposite (f.injective.ne (by decide : (1:Fin 4) ≠ 2))
      (f.injective.ne (by decide : (1:Fin 4) ≠ 0)) (f.injective.ne (by decide : (2:Fin 4) ≠ 0)) same
    have b := opposite (f.injective.ne (by decide : (1:Fin 4) ≠ 2))
      (f.injective.ne (by decide : (1:Fin 4) ≠ 3)) (f.injective.ne (by decide : (2:Fin 4) ≠ 3)) same
    have x := strict (by decide : (0:Fin 4) < 1) first
    have y := strict (by decide : (2:Fin 4) < 3) (by rw [←same,b]; simp)
    exact A.conflict np inB (f.injective.ne (by decide)) (f.injective.ne (by decide))
      same (a.trans b.symm) a (fun _ h => h.1) (fun _ h => h.1)
      (disjoint_left.mpr fun _ h h' => h'.2.elim
        (fun l => x.not_ge (h.2.1.trans l)) (fun l => y.not_ge (l.trans h.2.2)))
      (walk (by decide)) (wrap_walk rp (A.radius _) (A.radius _))
  have last : (f 2).1 ≠ (f 3).1 := by
    intro same
    exact first ((opposite (f.injective.ne (by decide : (2:Fin 4) ≠ 3))
      (f.injective.ne (by decide : (2:Fin 4) ≠ 0)) (f.injective.ne (by decide : (3:Fin 4) ≠ 0)) same).trans
      (opposite (f.injective.ne (by decide : (2:Fin 4) ≠ 3))
      (f.injective.ne (by decide : (2:Fin 4) ≠ 1)) (f.injective.ne (by decide : (3:Fin 4) ≠ 1)) same).symm)
  refine ⟨f,order,!(f 0).1,?_⟩
  have inv (x y : Bool) (h : x ≠ y) : y = !x := by cases x <;> cases y <;> simp_all
  intro i
  fin_cases i <;> simp [parityColor,inv _ _ last,inv _ _ mid,inv _ _ first]

end Exterior
#print axioms Exterior.ordering
end KiwiLean.R404.Triangular.Nolin.Gates
