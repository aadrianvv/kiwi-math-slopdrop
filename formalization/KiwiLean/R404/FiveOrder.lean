import KiwiLean.R404.FiveLayout
import KiwiLean.R404.FiveSwitch
import KiwiLean.R404.GateAlternation

/-! A pair of deletions which both leave alternating contacts
determines the cyclic order of all five contacts up to rotation. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Five
open Set Clock Function Nolin Nolin.Gates
open scoped Classical

variable {R m : ℕ} {a b : Fin 5} {x : Fin 5 → Site} {f : Fin 5 → Bool}

def Deletion (R : ℕ) (x : Fin 5 → Site) (f : Fin 5 → Bool) (a : Fin 5) : Prop :=
  f a = true ∧ ∃ e : Fin 4 → Fin 5, (∀ i, e i ≠ a) ∧ StrictMono (fun i => rimKey R (x (e i))) ∧
    ∃ c : Bool, ∀ i, f (e i) = parityColor c i

private instance decAfter (f : Fin 5 → Bool) (i : Fin 5) : Decidable (alternatingAfter f i) := by
  unfold alternatingAfter; infer_instance

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 10000 in
private theorem rotate (ne : a ≠ b) (A : alternatingAfter f a) (B : alternatingAfter f b) :
    ∃ k : Fin 5, ((k+1=a ∧ k+2=b) ∨ (k+1=b ∧ k+2=a)) ∧ ∀ i, f (k+i) = kind i := by
  have check : ∀ c d e g h : Bool, let X := ![c,d,e,g,h]; ∀ p q : Fin 5, p ≠ q →
      alternatingAfter X p → alternatingAfter X q →
      ∃ k : Fin 5, ((k+1=p ∧ k+2=q) ∨ (k+1=q ∧ k+2=p)) ∧ ∀ i, X (k+i) = kind i := by decide
  have ok := check (f 0) (f 1) (f 2) (f 3) (f 4)
  have eq : ![f 0,f 1,f 2,f 3,f 4] = f := by funext i; fin_cases i <;> rfl
  rw [eq] at ok
  exact ok a b ne A B

set_option maxHeartbeats 1500000 in
private theorem inc_eq {g : Fin 4 → Fin 5} (inc : StrictMono g) (skip : ∀ i, g i ≠ a) :
    ∀ i, g i = a.succAbove i := by
  have check : ∀ a b c d t : Fin 5, a < b → b < c → c < d →
      a ≠ t → b ≠ t → c ≠ t → d ≠ t → ∀ i, ![a,b,c,d] i = t.succAbove i := by decide
  have eq := check (g 0) (g 1) (g 2) (g 3) a (inc (by decide)) (inc (by decide)) (inc (by decide))
    (skip _) (skip _) (skip _) (skip _)
  rw [show ![g 0,g 1,g 2,g 3] = g by funext i; fin_cases i <;> rfl] at eq
  exact eq

private theorem alt {σ : Equiv.Perm (Fin 5)} (sorted : StrictMono (fun i => rimKey R (x (σ i))))
    (hit : Deletion R x f a) : alternatingAfter (f ∘ σ) (σ.symm a) := by
  obtain ⟨col,e,ne,order,c,ok⟩ := hit
  have inc : StrictMono (σ.symm ∘ e) := by
    intro i j ij
    apply sorted.lt_iff_lt.mp
    simpa only [comp_apply,Equiv.apply_symm_apply] using order ij
  have eq := inc_eq (a:=σ.symm a) inc (fun i => σ.symm.injective.ne (ne i))
  refine ⟨by simpa only [comp_apply,Equiv.apply_symm_apply] using col,c,?_⟩
  intro i
  rw [←eq]; simp only [comp_apply,Equiv.apply_symm_apply,ok]

theorem sorted_layout (rp : 2 ≤ R) (radius : ∀ i, latticeDist 0 (x i) = R)
    (sep : Pairwise fun i j => 2*m < latticeDist (x i) (x j))
    (ne : a ≠ b) (A : Deletion R x f a) (B : Deletion R x f b) :
    ∃ π : Equiv.Perm (Fin 5), (∀ i, f (π i) = kind i) ∧
      ((π 1=a ∧ π 2=b) ∨ (π 1=b ∧ π 2=a)) ∧ Nonempty (Layout R m (x ∘ π)) := by
  let key i := rimKey R (x i)
  have inj : Injective key := by
    intro i j eq
    have same := (rimAt_key (radius i)).symm.trans
      ((congrArg (rimAt R) eq).trans (rimAt_key (radius j)))
    by_contra diff
    have : 2*m < latticeDist (x i) (x j) := sep diff
    rw [same,latticeDist_self] at this
    omega
  let σ := Tuple.sort key
  have sorted : StrictMono (fun i => rimKey R (x (σ i))) :=
    (Tuple.monotone_sort key).strictMono_of_injective (inj.comp σ.injective)
  obtain ⟨k,pair,col⟩ := rotate (σ.symm.injective.ne ne) (alt sorted A) (alt sorted B)
  let π := (Equiv.addLeft k).trans σ
  let K (i : Fin 5) := key (π i) + if 5 ≤ k.val + i.val then 8*(R:ℤ) else 0
  have range (i : Fin 5) : 0 ≤ key (π i) ∧ key (π i) < 8*(R:ℤ) := rim_bounds rp (radius _)
  refine ⟨π,col,?_,⟨⟨K,?_,?_,?_⟩⟩⟩
  · rcases pair with ⟨h,g⟩ | ⟨h,g⟩
    · exact .inl ⟨σ.eq_symm_apply.mp h,σ.eq_symm_apply.mp g⟩
    exact .inr ⟨σ.eq_symm_apply.mp h,σ.eq_symm_apply.mp g⟩
  · intro i
    have := range i
    unfold K
    split <;> omega
  · intro i j ij
    have dist := sep (π.injective.ne ij.ne)
    have forward (lt : k+i < k+j) : key (π i) + 2*(m:ℤ) ≤ key (π j) ∧
        key (π j) + 2*(m:ℤ) ≤ key (π i) + 8*(R:ℤ) :=
      rimKey_gap (radius _) (radius _) dist (sorted lt).le
    have back (lt : k+j < k+i) : key (π j) + 2*(m:ℤ) ≤ key (π i) ∧
        key (π i) + 2*(m:ℤ) ≤ key (π j) + 8*(R:ℤ) :=
      rimKey_gap (radius _) (radius _) (by rwa [latticeDist_comm]) (sorted lt).le
    have check : ∀ a i j : Fin 5, i < j → if (5 ≤ a.val+i.val) ↔ (5 ≤ a.val+j.val)
        then a+i < a+j else a+j < a+i := by decide
    have ord := check k i j ij
    unfold K
    split_ifs at ord ⊢ <;> first | (have := forward ord; omega) | (have := back ord; omega)
  intro i
  have := range i
  change cyclic R (K i) = x (π i)
  have eq : rimAt R (key (π i)) = x (π i) := rimAt_key (radius _)
  unfold K cyclic
  split_ifs <;> first | (apply Eq.trans _ eq; congr 1; omega)

#print axioms sorted_layout
end KiwiLean.R404.Triangular.Five
