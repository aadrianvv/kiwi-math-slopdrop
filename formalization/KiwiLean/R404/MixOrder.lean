import KiwiLean.R404.MixSplit

/-! # Alternation at last inner contacts -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
open Set Filter MeasureTheory Nolin Nolin.Gates Clock PivotalAngle
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Classical

theorem flipParity (c : Bool) (i : Fin 4) : parityColor (!c) i = !(parityColor c i) := by
  cases c <;> fin_cases i <;> rfl

theorem inverse_parity {f : Fin 4 → ℤ} (sorted : StrictMono f)
    (τ : Equiv.Perm (Fin 4))
    (alt : interlace (f (τ 0)) (f (τ 1)) (f (τ 2)) (f (τ 3))) (w : Bool) :
    ∃ c : Bool, ∀ i, parityColor c (τ i) = parityColor w i := by
  obtain ⟨c,h⟩ := order_parity sorted τ alt true
  rcases Bool.eq_or_eq_not c w with rfl|e
  · exact ⟨true,h⟩
  refine ⟨false,fun i => ?_⟩
  show parityColor (!true) (τ i) = _
  rw [flipParity,h,e,flipParity,Bool.not_not]

variable {R T : ℕ} {u v : Fin 4 → Site} (P : Passages R T u v)
include P

theorem Passages.keys (rad : ∀ i, latticeDist 0 (u i) = R) :
    Function.Injective (fun i => rimKey R (u i)) := by
  intro i j eq
  by_contra ne
  have e := (rimAt_key (rad i)).symm.trans ((congrArg (rimAt R) eq).trans (rimAt_key (rad j)))
  exact disjoint_left.mp (P.apart ne) (P.road i).1 (e.symm ▸ (P.road j).1)

theorem Passages.order (charts : DomainCharts) (rp : 2 ≤ R) (rt : R ≤ T)
    (rad : ∀ i, latticeDist 0 (u i) = R) (edge : ∀ i, latticeDist 0 (v i) = T)
    (seq : StrictMono (fun i => rimKey T (v i))) (w : Bool) :
    ∃ σ : Equiv.Perm (Fin 4), StrictMono (fun i => rimKey R (u (σ i))) ∧
      ∃ c : Bool, ∀ i, parityColor w (σ i) = parityColor c i := by
  obtain ⟨M⟩ := charts _ (domain_box T)
  let D : Pointed (boxAround 0 T) := ⟨M,1,norm_one⟩
  choose x eq mid using fun i => Contact.have_mid D (edge i)
  have ord : StrictMono (fun i => (x i).key) := by simpa only [Contact.key,eq] using seq
  let f := fun i => (x i).angle
  have inj : Function.Injective f := by
    intro i j h
    by_contra ne
    exact midway (mid i) (fun e => ord.injective.ne ne (congrArg (rimKey T) e)) h
  let τ := Tuple.sort f
  have sorted : StrictMono (fun i => (x (τ i)).angle) :=
    (Tuple.monotone_sort f).strictMono_of_injective (inj.comp τ.injective)
  have ukey := P.keys rad
  have no : ¬Split T (v (τ 0)) (v (τ 2)) (v (τ 1)) (v (τ 3)) := by
    simpa only [eq] using angles_meet (sorted (show (0:Fin 4) < 1 by decide))
      (sorted (show (1:Fin 4) < 2 by decide)) (sorted (show (2:Fin 4) < 3 by decide))
  have alt : interlace (rimKey R (u (τ 0))) (rimKey R (u (τ 1)))
      (rimKey R (u (τ 2))) (rimKey R (u (τ 3))) := by
    by_contra miss
    exact no (P.split rt (τ.injective.ne (by decide)) (τ.injective.ne (by decide))
      (τ.injective.ne (by decide)) (τ.injective.ne (by decide))
      (split_if_not_interlace rp (rad _) (rad _) (rad _) (rad _)
        (ukey.ne (τ.injective.ne (by decide))) (ukey.ne (τ.injective.ne (by decide)))
        (ukey.ne (τ.injective.ne (by decide))) (ukey.ne (τ.injective.ne (by decide))) miss))
  have key (i j : Fin 4) (ne : i ≠ j) : (x (τ i)).key ≠ (x (τ j)).key :=
    ord.injective.ne (τ.injective.ne ne)
  have inter := Contact.crossings (rp.trans rt) (sorted (show (0:Fin 4) < 1 by decide))
    (sorted (show (1:Fin 4) < 2 by decide)) (sorted (show (2:Fin 4) < 3 by decide))
    (key _ _ (by decide)) (key _ _ (by decide)) (key _ _ (by decide)) (key _ _ (by decide))
  obtain ⟨d,color⟩ := order_parity ord τ inter w
  let σ := Tuple.sort (fun i => rimKey R (u i))
  have rank : StrictMono (fun i => rimKey R (u (σ i))) :=
    (Tuple.monotone_sort (fun i => rimKey R (u i))).strictMono_of_injective (ukey.comp σ.injective)
  obtain ⟨c,res⟩ := inverse_parity rank (τ.trans σ.symm) (by
    simp only [Equiv.trans_apply,Equiv.apply_symm_apply];exact alt) d
  refine ⟨σ,rank,c,fun i => ?_⟩
  simpa only [Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.symm_apply_apply] using
    (color (τ.symm (σ i))).trans (res (τ.symm (σ i))).symm

#print axioms Passages.order
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
