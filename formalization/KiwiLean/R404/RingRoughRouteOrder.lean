import KiwiLean.R404.RingRoughRouteSeparation

/-! Order the last contacts with an intermediate square, retaining
both the simple through paths and the suffixes outside that square.
The original last sites remain attached to their own contacts. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
open Set Clock Corridor Seam.Arms Nolin Nolin.Gates PivotalAngle
open scoped Classical

private theorem ordered_colors {f : Fin 4 → ℤ} (ord : StrictMono f) (τ : Equiv.Perm (Fin 4))
    (cross : interlace (f (τ 0)) (f (τ 1)) (f (τ 2)) (f (τ 3))) (w : Bool) :
    ∃ b : Bool, ∀ i, parityColor b (τ i) = parityColor w i := by
  simp only [interlace,ord.lt_iff_lt] at cross
  have a := τ.injective.ne (show (0:Fin 4) ≠ 1 by decide)
  have b := τ.injective.ne (show (0:Fin 4) ≠ 2 by decide)
  have c := τ.injective.ne (show (0:Fin 4) ≠ 3 by decide)
  have d := τ.injective.ne (show (1:Fin 4) ≠ 2 by decide)
  have e := τ.injective.ne (show (1:Fin 4) ≠ 3 by decide)
  have g := τ.injective.ne (show (2:Fin 4) ≠ 3 by decide)
  have flip : ((τ 0).val % 2 = 0 ∧ (τ 1).val % 2 = 1 ∧ (τ 2).val % 2 = 0 ∧ (τ 3).val % 2 = 1) ∨
      ((τ 0).val % 2 = 1 ∧ (τ 1).val % 2 = 0 ∧ (τ 2).val % 2 = 1 ∧ (τ 3).val % 2 = 0) := by omega
  rcases flip with ⟨p,q,r,s⟩ | ⟨p,q,r,s⟩
  · exact ⟨w,fun i => by fin_cases i <;> simp [parityColor,p,q,r,s]⟩
  exact ⟨!w,fun i => by fin_cases i <;> simp [parityColor,p,q,r,s]⟩

variable {R : ℝ} {s t : ℕ} {u : Config}

structure CutRoutes (A : Routes R s u) (t : ℕ) where
  phase : Bool
  perm : Equiv.Perm (Fin 4)
  colors : ∀ i, parityColor A.first (perm i) = parityColor phase i
  x : Fin 4 → Site
  rim : ∀ i, latticeDist 0 (x i) = t
  order : StrictMono (fun i => rimKey t (x i))
  path : Fin 4 → Set Site
  sub : ∀ i, path i ⊆ A.trace (perm i)
  simple : ∀ i, Simple (path i) (A.start (perm i)) (A.last (perm i))
  leg : ∀ i, Walk (path i ∩ insert (x i) (boxAround 0 t)ᶜ) (x i) (A.last (perm i))

theorem cut_routes (A : Routes R s u) (rp : 0 < R) (size : 2 ≤ t) (low : s+1 ≤ t)
    (room : boxAround 0 t ⊆ inside R) (far : ∀ i, t < latticeDist 0 (A.last i)) :
    Nonempty (CutRoutes A t) := by
  choose P sub simple using fun i => prune
    ((domain rp).1.subset ((A.sub i).trans sdiff_subset)) (A.path i)
  choose x rim leg using fun i => last_square_contact (simple i).1 ((A.rim i).trans_le low) (far i)
  let Q := fun i => P i ∩ insert (x i) (boxAround 0 t)ᶜ
  have off : Pairwise fun i j => Disjoint (Q i) (Q j) :=
    fun {i j} ne => (A.off ne).mono (inter_subset_left.trans (sub i)) (inter_subset_left.trans (sub j))
  let f := fun i => rimKey t (x i)
  have inj : Function.Injective f := by
    intro i j h
    have eq := (rimAt_key (rim i)).symm.trans ((congrArg (rimAt (t:ℤ)) h).trans (rimAt_key (rim j)))
    exact by_contra fun ne => disjoint_left.mp (off ne) (leg i).1 (eq.symm ▸ (leg j).1)
  have cross : interlace (f 0) (f 1) (f 2) (f 3) := by
    by_contra miss
    have join := split_if_not_interlace size (rim 0) (rim 2) (rim 1) (rim 3)
      (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) miss
    exact A.cyclic (carry_connectors (P:=Q) room (fun i _ h => (A.sub i (sub i h.1)).1)
      (fun _ _ h => h.2) off leg join)
  let σ := Tuple.sort f
  have sorted : StrictMono (fun i => f (σ i)) :=
    (Tuple.monotone_sort f).strictMono_of_injective (inj.comp σ.injective)
  obtain ⟨b,color⟩ := ordered_colors sorted σ.symm (by simpa only [Equiv.apply_symm_apply] using cross) A.first
  exact ⟨⟨b,σ,fun i => by simpa only [Equiv.symm_apply_apply] using (color (σ i)).symm,
    x ∘ σ,fun i => rim _,sorted,P ∘ σ,fun i => sub _,fun i => simple _,fun i => leg _⟩⟩

#print axioms cut_routes
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
