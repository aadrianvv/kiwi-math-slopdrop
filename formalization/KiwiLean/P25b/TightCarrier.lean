import KiwiLean.P25b.TightCut
import KiwiLean.P25a.CodingCriteria

/-! R408 §2. Place both frames and the central name on the retained
finite row. Thus the raw child guards are drawn from the data and the
parent guard, including at a cut through an ordered carrier. -/

namespace KiwiLean.P25b
open Finset KiwiLean.R418 KiwiLean.P25a
set_option autoImplicit false

variable {α : Type*} {G : GroupOn α} {I : ℚ ↪ α} {m h : ℕ}

private theorem exterior_right (seq : Carrier G I) {a z : ℚ} (az : a ≤ z)
    (r : ℚ ↪o ℚ) (small : ∀ t, r t < a) : I z ∉ PersistentPatch G (I ∘ r) := by
  classical
  have off : ∀ x ∈ ({I z} : Finset α), ∃ t ∉ Set.Iio a, I t = x :=
    fun _ hx => ⟨z,not_lt.mpr az,(mem_singleton.mp hx).symm⟩
  have good := convex_gap_indiscernible seq.1 Set.ordConnected_Iio off
  rw [empty_union] at good
  exact fun bad => bad ∅ (fun n p q _ _ => good n (p.trans r) (q.trans r)
    (fun i => small (p i)) (fun i => small (q i)))

theorem tight_carrier [Countable α] [DecidableEq α] (seq : Carrier G I)
    (cl : Closed G) (laws : SequenceLaws G)
    (bound : UniformPatches G) (frame : Framing G h) (hm : h+h+1 ≤ m)
    {W : Finset α} (e : Fin (4*m+10) ↪o ℚ) (inW : ∀ i, I (e i) ∈ W) :
    TightCut G m W := by
  classical
  let N := 4*m+10
  let a : Fin N := ⟨2*h+m+3,by unfold N; omega⟩
  let b : Fin N := ⟨h,by unfold N; omega⟩
  let c : Fin N := ⟨h+m+2,by unfold N; omega⟩
  let l (i : Fin (m+1)) : Fin N := ⟨h+1+i.val,by unfold N; omega⟩
  let v (i : Fin (m+1)) : Fin N := ⟨2*h+m+4+i.val,by unfold N; omega⟩
  let p (i : Fin h) : Fin N := ⟨i.val,by unfold N; omega⟩
  let q (i : Fin h) : Fin N := ⟨h+m+3+i.val,by unfold N; omega⟩
  let f := (Order.iso_of_countable_dense ℚ (Set.Iio (e a))).some
  let r : ℚ ↪o ℚ := f.toOrderEmbedding.trans (OrderEmbedding.subtype _)
  let t (i : Fin N) (hi : i < a) := f.symm ⟨e i,e.strictMono hi⟩
  have eq (i : Fin N) (hi : i < a) : r (t i hi) = e i := congrArg Subtype.val
    (f.apply_symm_apply _)
  have st {i j : Fin N} {hi : i < a} {hj : j < a} (ij : i < j) : t i hi < t j hj :=
    f.symm.strictMono (e.strictMono ij)
  have ba : b < a := by unfold a b; simp only [Fin.lt_def]; omega
  have ca : c < a := by unfold a c; simp only [Fin.lt_def]; omega
  have la (i) : l i < a := by unfold a l; simp only [Fin.lt_def]; omega
  have pa (i) : p i < a := by unfold a p; simp only [Fin.lt_def]; omega
  have qa (i) : q i < a := by unfold a q; simp only [Fin.lt_def]; omega
  let M := Set.Ioo (t b ba) (t c ca)
  have inside (i) : t (l i) (la i) ∈ M :=
    ⟨st (hi := ba) (hj := la i) (by unfold b l; simp only [Fin.lt_def]; omega),st (hi := la i) (hj := ca) (by unfold c l; simp only [Fin.lt_def]; omega)⟩
  let : Nonempty M := ⟨⟨_,inside 0⟩⟩
  let j := (Order.iso_of_countable_dense ℚ M).some
  let d : ℚ ↪o ℚ := j.toOrderEmbedding.trans (OrderEmbedding.subtype _)
  let u (i) := j.symm ⟨_,inside i⟩
  have hit (i) : d (u i) = t (l i) (la i) := congrArg Subtype.val (j.apply_symm_apply _)
  let P : Fin h ↪o ℚ := .ofStrictMono (fun i => t (p i) (pa i))
    (fun i k lt => st (hi := pa i) (hj := pa k) (by unfold p; simp only [Fin.lt_def]; omega))
  let Q : Fin h ↪o ℚ := .ofStrictMono (fun i => t (q i) (qa i))
    (fun i k lt => st (hi := qa i) (hj := qa k) (by unfold q; simp only [Fin.lt_def]; omega))
  have lo (i z) : P i < d z :=
    lt_trans (st (hi := pa i) (hj := ba) (by unfold p b; simp only [Fin.lt_def]; omega)) (j z).property.1
  have hi (i z) : d z < Q i :=
    lt_trans (j z).property.2 (st (hi := ca) (hj := qa i) (by unfold q c; simp only [Fin.lt_def]; omega))
  let J := r.toEmbedding.trans I
  let L := d.toEmbedding.trans J
  have jr := seq.subrow r
  have k := jr.subrow d
  let S := insert (L (u 0)) (univ.image (J ∘ P) ∪ univ.image (J ∘ Q))
  let X := sweep G S (PersistentPatch G L)
  have size : S.card ≤ m := by
    have cp : (univ.image (J ∘ P)).card ≤ h := card_image_le.trans (by simp)
    have cq : (univ.image (J ∘ Q)).card ≤ h := card_image_le.trans (by simp)
    exact (card_insert_le ..).trans ((Nat.add_le_add_right
      ((card_union_le ..).trans (Nat.add_le_add cp cq)) 1).trans hm)
  have onset (i) : L (u i) = I (e (l i)) := by
    change I (r (d (u i))) = _
    rw [hit,eq _ (la i)]
  have sub : S ⊆ W := by
    intro z hz
    rcases mem_insert.mp hz with rfl|b'
    · rw [onset]; exact inW _
    rcases mem_union.mp b' with h'|h'
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h'
      change I (r (t _ (pa i))) ∈ W
      rw [eq _ (pa i)]; exact inW _
    obtain ⟨i,_,rfl⟩ := mem_image.mp h'
    change I (r (t _ (qa i))) ∈ W
    rw [eq _ (qa i)]; exact inW _
  have fin : ExteriorFinite G X := laws.swept bound k (k.own (u 0)) (mem_insert_self ..)
  apply tight_balanced stable_sweep (fin.supported cl stable_sweep) sub size
  · let mid := (OrderEmbedding.ofStrictMono l (by intro i j ij; unfold l; simp only [Fin.lt_def]; omega)).trans e
    apply many_side (I := I) mid (fun _ => inW _)
    intro i
    change I (e (l i)) ∈ X
    rw [← onset]
    exact subset_sweep (k.own _)
  let tail := (OrderEmbedding.ofStrictMono v (by intro i j ij; unfold v; simp only [Fin.lt_def]; omega)).trans e
  apply many_side (I := I) tail (fun _ => inW _)
  rintro i ⟨g,hg,y,hy,gy⟩
  have left (i : Fin h) : g (J (P i)) = J (P i) :=
    hg.2 _ (mem_insert_of_mem (mem_union_left _
      (mem_image_of_mem (J ∘ P) (mem_univ i))))
  have right (i : Fin h) : g (J (Q i)) = J (Q i) :=
    hg.2 _ (mem_insert_of_mem (mem_union_right _
      (mem_image_of_mem (J ∘ Q) (mem_univ i))))
  have z := frame J jr d P Q lo hi g hg.1 left right y hy
  rw [gy] at z
  exact exterior_right seq (e.monotone (show a ≤ v i by unfold a v; simp only [Fin.le_def]; omega))
    r (fun x => (f x).property) z

theorem tight_cuts [Infinite α] [Countable α] [DecidableEq α] (laws : TupleLaws G)
    (cl : Closed G) (o : ∀ n, Finite (TupleOrbits G α n)) :
    ∃ b m, ∀ W : Finset α, b ≤ W.card → TightCut G m W := by
  have rows := laws.rows
  have seq := laws.sequences
  have bound := uniform_palette rows seq laws o
  obtain ⟨n,test⟩ := rows.uniform_order o
  let m := (n+4)+(n+4)+5
  obtain ⟨b,hb⟩ := retained o (4*m+10)
  refine ⟨b,m,?_⟩
  intro W hw
  obtain ⟨I,ind,e,hit⟩ := hb W hw
  by_cases c : Carrier G I
  · exact tight_carrier c cl seq bound (seq.frame test) (by unfold m; omega) e hit
  apply tight_cell rows laws.tail cl o (row_of_not_carrier ind c) (by unfold m; omega)
  let d : Fin 6 ↪o Fin (4*m+10) := .ofStrictMono
    (fun i => ⟨i.val,by omega⟩) (fun _ _ h => h)
  exact many_side (I := I) (W := W) (X := Set.range I) (d.trans e) (fun _ => hit _)
    (fun i => Set.mem_range_self (e (d i)))

#print axioms tight_carrier
#print axioms tight_cuts
end KiwiLean.P25b
