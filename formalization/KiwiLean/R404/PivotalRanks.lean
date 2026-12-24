import KiwiLean.R404.PivotalSentinels
import KiwiLean.R404.GateAlternation
import KiwiLean.R404.GateAllArms

/-! # Alternation in the chart of the stopped square

Take first hits on the rim. Their colors alternate in the physical
key order, so the interlacing property implies that they alternate
in the chart order as well. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Set Real KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Peel Nolin Nolin.Gates Clock
open scoped Classical

variable {R m : ℕ} {D : Pointed (boxAround 0 R)}

theorem order_parity {f : Fin 4 → ℤ} (sorted : StrictMono f)
    (τ : Equiv.Perm (Fin 4))
    (alt : interlace (f (τ 0)) (f (τ 1)) (f (τ 2)) (f (τ 3))) (w : Bool) :
    ∃ c : Bool, ∀ i, parityColor w (τ i) = parityColor c i := by
  simp only [interlace,sorted.lt_iff_lt,Fin.lt_def] at alt
  have unique (i j : Fin 4) (ne : i ≠ j) : (τ i).val ≠ (τ j).val :=
    fun e => ne (τ.injective (Fin.ext e))
  have a := unique 0 1 (by decide)
  have b := unique 0 2 (by decide)
  have c := unique 0 3 (by decide)
  have d := unique 1 2 (by decide)
  have e := unique 1 3 (by decide)
  have g := unique 2 3 (by decide)
  refine ⟨parityColor w (τ 0),?_⟩
  have same : (τ 2).val % 2 = (τ 0).val % 2 := by omega
  have odd1 : (τ 1).val % 2 ≠ (τ 0).val % 2 := by omega
  have odd3 : (τ 3).val % 2 ≠ (τ 0).val % 2 := by omega
  intro i
  fin_cases i
  · rfl
  · change parityColor w (τ 1) = !(parityColor w (τ 0))
    unfold parityColor
    split_ifs <;> first | omega | simp
  · change parityColor w (τ 2) = parityColor w (τ 0)
    simp only [parityColor,same]
  change parityColor w (τ 3) = !(parityColor w (τ 0))
  unfold parityColor
  split_ifs <;> first | omega | simp

theorem ordered_contacts (rp : 2 ≤ R) (x : Fin 4 → Contact D)
    (sorted : StrictMono (fun i => (x i).key))
    (far : ∀ i j, i ≠ j → 1 < latticeDist (x i).x (x j).x) (w : Bool) :
    ∃ τ : Equiv.Perm (Fin 4), StrictMono (fun i => (x (τ i)).angle) ∧
      ∃ c : Bool, ∀ i, parityColor w (τ i) = parityColor c i := by
  let f := fun i => (x i).angle
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    exact Contact.far_diff (far i j ne) eq
  let τ := Tuple.sort f
  have ord : StrictMono (fun i => (x (τ i)).angle) :=
    (Tuple.monotone_sort f).strictMono_of_injective (inj.comp τ.injective)
  refine ⟨τ,ord,order_parity sorted τ ?_ w⟩
  have key (i j : Fin 4) (ne : i ≠ j) : (x (τ i)).key ≠ (x (τ j)).key :=
    sorted.injective.ne (τ.injective.ne ne)
  exact Contact.crossings rp (ord (show 0 < (1:Fin 4) by decide))
    (ord (show 1 < (2:Fin 4) by decide)) (ord (show 2 < (3:Fin 4) by decide))
    (key _ _ (by decide)) (key _ _ (by decide)) (key _ _ (by decide)) (key _ _ (by decide))

theorem first_contact {ω : Config} (rp : 2 ≤ R) (A : Threads ω {z | latticeDist 0 z = R})
    (inside : ∀ i, A.region i ⊆ boxAround 0 R) (i : Fin 4) :
    ∃ x, latticeDist 0 x = R ∧ Walk (A.region i ∩ insert x (boxAround 0 (R-1)))
      (neighbor (A.direction i)) x := by
  obtain ⟨t,ht,path⟩ := A.reaches i
  have size (j : Fin 6) : latticeDist 0 (neighbor j) = 1 := by fin_cases j <;> rfl
  have near : neighbor (A.direction i) ∈ boxAround 0 (R-1) := by
    change latticeDist 0 _ ≤ _
    rw [size]
    omega
  change latticeDist 0 t = R at ht
  rcases path.stay_or_first_exit near with full|⟨u,x,stop,e,hx,off⟩
  · have le : latticeDist 0 t ≤ R-1 := full.target_mem.2
    omega
  have le : latticeDist 0 x ≤ R := inside _ hx
  change ¬latticeDist 0 x ≤ R-1 at off
  refine ⟨x,by omega,?_⟩
  exact (stop.mono (inter_subset_inter Subset.rfl (subset_insert _ _))).tail e ⟨hx,Or.inl rfl⟩

#print axioms ordered_contacts
#print axioms first_contact
end KiwiLean.R404.Triangular.PivotalAngle
