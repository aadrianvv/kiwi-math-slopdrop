import KiwiLean.S0047.FiniteShortPrefix
import KiwiLean.S0047.FiniteClassListEnergy
import KiwiLean.S0047.FiniteTenTable

/-! The finite list form of the character inequality, without importing a
structural classification of all strip donors in degrees 16–64. The ordered
list argument and adjacent-key distinctness proof are those of this repository's
FiniteListCertificate and FiniteSortedCertificate. We specialize its use to the
fixed S₂₆ pipeline here; no old declaration or atlas is changed. -/
namespace KiwiLean.S0047.FiniteAtlas26.PhysicalList
noncomputable section

structure Entry where
  rows : List ℕ
  weight : ℕ
  sym : ℤ
  alt : ℤ

def Entry.cls (e : Entry) := rowCutType e.rows
def Entry.rank (p : Bool) (e : Entry) := if p then e.sym else e.alt

def Entry.Valid (n : ℕ) (X : Multiset ℕ → ℤ) (e : Entry) : Prop :=
  validRows e.rows n n ∧ classSize n e.cls = e.weight ∧
  twiceSignedRow true X e.cls = e.sym ∧ twiceSignedRow false X e.cls = e.alt

instance (n : ℕ) (X : Multiset ℕ → ℤ) (e : Entry) : Decidable (Entry.Valid n X e) := by
  unfold Entry.Valid validRows
  infer_instance

def Entry.value (F : RowEvaluator) (v : List ℕ) (e : Entry) :=
  if readRow v 0 < v.length then
    (-1:ℤ)^(e.cls.sum+e.cls.card) * F (turnedRows v) e.rows
  else F v e.rows

def Checked (n : ℕ) (X : Multiset ℕ → ℤ) (L : List Entry) :=
  (∀ e ∈ L, Entry.Valid n X e) ∧ (L.map Entry.cls).Nodup

theorem checked_order {n : ℕ} {X : Multiset ℕ → ℤ} {L : List Entry} (C : Checked n X L) :
    ∀ c ∈ L.map Entry.cls, c ∈ quickClassCatalogue n := by
  intro c hc
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hc
  apply List.mem_toFinset.mpr
  refine List.mem_map.mpr ⟨e.rows,?_,rfl⟩
  rw [quickPartitionRows_eq]
  exact (mem_partitionRows _ _ _).mpr (C.1 e he).1

def listGood (n : ℕ) (F : RowEvaluator) (U : Bool → ℤ) (L : List Entry) (v : List ℕ) (p : Bool) :=
  let r := (L.map (fun e => (e.weight:ℤ) * e.rank p * e.value F v)).sum
  let x := (L.map (fun e => (e.weight:ℤ) * (e.rank p)^2)).sum
  let y := (L.map (fun e => (e.weight:ℤ) * (e.value F v)^2)).sum
  decide (0 < r ∧ (U p-x) * (n.factorial-y) < r^2)

def listCheck (n : ℕ) (F : RowEvaluator) (U : Bool → ℤ) (L : List Entry)
    (limit : List ℕ → ℕ) (v : List ℕ) :=
  let cut := L.take (limit v)
  !rowNeedsBoth v || (listGood n F U cut v true && listGood n F U cut v false)

theorem list_good {n : ℕ} {X : Multiset ℕ → ℤ} {L : List Entry} (C : Checked n X L)
    (F : RowEvaluator) (U : Bool → ℤ) (v : List ℕ) (p : Bool) :
    prefixGood n X (shortTarget n F v) U (L.map Entry.cls).toFinset p =
      listGood n F U L v p := by
  have S (e : Entry) (he : e ∈ L) :
      classSize n e.cls = e.weight ∧ twiceSignedRow p X e.cls = e.rank p ∧
        shortTarget n F v e.cls = e.value F v := by
    obtain ⟨rows,w,x,y⟩ := C.1 e he
    refine ⟨w,by cases p;exact y;exact x,?_⟩
    simp only [shortTarget,Entry.value,Entry.cls,quickFullRows_cut n e.rows rows]
  have R : correlation (L.map Entry.cls).toFinset (classSize n) (twiceSignedRow p X)
      (shortTarget n F v) = (L.map (fun e => (e.weight:ℤ) * e.rank p * e.value F v)).sum := by
    rw [correlation,List.sum_toFinset _ C.2,List.map_map]
    exact congrArg List.sum (List.map_congr_left (fun e he => by
      simp only [Function.comp_apply,(S e he).1,(S e he).2.1,(S e he).2.2]))
  have A : energy (L.map Entry.cls).toFinset (classSize n) (twiceSignedRow p X) =
      (L.map (fun e => (e.weight:ℤ) * (e.rank p)^2)).sum := by
    rw [energy,List.sum_toFinset _ C.2,List.map_map]
    exact congrArg List.sum (List.map_congr_left (fun e he => by
      simp only [Function.comp_apply,(S e he).1,(S e he).2.1]))
  have B : energy (L.map Entry.cls).toFinset (classSize n) (shortTarget n F v) =
      (L.map (fun e => (e.weight:ℤ) * (e.value F v)^2)).sum := by
    rw [energy,List.sum_toFinset _ C.2,List.map_map]
    exact congrArg List.sum (List.map_congr_left (fun e he => by
      simp only [Function.comp_apply,(S e he).1,(S e he).2.2]))
  simp only [prefixGood,listGood,R,A,B]

theorem check_eq {n : ℕ} {X : Multiset ℕ → ℤ} {L : List Entry} (C : Checked n X L)
    (F : RowEvaluator) (U : Bool → ℤ) (limit : List ℕ → ℕ) :
    shortPairCheck n F X U (L.map Entry.cls) limit = listCheck n F U L limit := by
  funext v
  have H : Checked n X (L.take (limit v)) := by
    refine ⟨fun e he => C.1 e (List.mem_of_mem_take he),?_⟩
    rw [List.map_take]
    exact C.2.sublist (List.take_sublist ..)
  simp only [shortPairCheck,listCheck,prefixAt,←List.map_take,list_good H]


def sortKey (n w : ℕ) (s t : ℤ) (v : List ℕ) : ℕ :=
  (w * (s^2+t^2)).toNat * 2^(n+1) + tenPartCode v

def Entry.key (n : ℕ) (e : Entry) := sortKey n e.weight e.sym e.alt e.rows

theorem checked_of_sort {n : ℕ} {X : Multiset ℕ → ℤ} {L : List Entry}
    (valid : L.all (fun e => decide (Entry.Valid n X e)) = true)
    (sorted : (L.map (Entry.key n)).IsChain (· > ·)) : Checked n X L := by
  have H (e : Entry) (he : e ∈ L) := of_decide_eq_true (List.all_eq_true.mp valid e he)
  refine ⟨H,?_⟩
  let k (c : Multiset ℕ) := sortKey n (classSize n c) (twiceSignedRow true X c)
    (twiceSignedRow false X c) (quickFullRows n c)
  have E : (L.map Entry.cls).map k = L.map (Entry.key n) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro e he
    obtain ⟨v,w,s,t⟩ := H e he
    have V : quickFullRows n e.cls = e.rows := quickFullRows_cut n e.rows v
    simp only [Function.comp_apply,k,Entry.key,w,s,t,V]
  rw [←E] at sorted
  exact List.Nodup.of_map _ (List.isChain_iff_pairwise.mp sorted).nodup


#print axioms checked_of_sort
#print axioms check_eq

end
end KiwiLean.S0047.FiniteAtlas26.PhysicalList
