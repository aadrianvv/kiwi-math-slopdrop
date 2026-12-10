import KiwiLean.Wave3_7SignedPackages
import KiwiLean.Wave3_7Triangular

/-! Exact simultaneous prescription in degrees 0,...,d by adding positively dilated
wedges of ambient dimension d+2. The initial (possibly signed) contribution is given
by its gcd-invariant coefficient functions, as for the separate cut package. -/
namespace KiwiLean.Wave3_7
open Finset
noncomputable section

/-- All entries are explicit packages of wedge lattice counts of dimension d+2. -/
structure LowerPackage (d : ℕ) where
  i : ℕ
  p : ℕ
  hi : i≤d
  hp : 2≤p
  caps : CapPackage (d-i) i p

def LowerPackage.table {d} (B : LowerPackage d) (j g : ℕ) : ℚ :=
  if j≤B.i then B.caps.H j g else 0

def LowerPackage.coefficient {d} (B : LowerPackage d) (j k : ℕ) : ℚ :=
  B.table j (k.gcd B.p)

/-- Dilation-k count of every actual wedge in the package, with multiplicity. -/
def LowerPackage.count {d} (B : LowerPackage d) (k : ℕ) : ℚ :=
  (B.caps.scales.map fun m =>
    (Nat.card (Wedge (d-B.i+1) B.caps.a B.p B.caps.U (m*k)
      (fun _ : Fin B.i => 1) (fun _ => 1)) : ℚ)).sum

theorem LowerPackage.count_eq {d} (B : LowerPackage d) (k : ℕ) :
    B.count k = B.caps.ordinary.eval (k:ℚ) +
      ∑ j ∈ range (d+1), (k:ℚ)^j*B.coefficient j k := by
  rw [LowerPackage.count,B.caps.count_eq]
  congr 1
  calc
    _ = ∑ j ∈ range (B.i+1), (k:ℚ)^j*B.coefficient j k := by
      apply sum_congr rfl
      intro j hj
      simp [LowerPackage.coefficient,LowerPackage.table,Nat.le_of_lt_succ (mem_range.mp hj)]
    _ = _ := sum_subset (range_mono (Nat.succ_le_succ B.hi)) (by
      intro j _ hj
      have h : B.i<j := by simpa using hj
      simp [LowerPackage.coefficient,LowerPackage.table,not_le.mpr h])

private def coord {d} (B : LowerPackage d) (j s : ℕ) := divisorCoeff B.p (B.table j) s

private theorem coord_zero {d} (B : LowerPackage d) (j s : ℕ) (h : B.i<j ∨ B.p<s) :
    coord B j s = 0 := by
  rcases h with h | h
  · simp [coord,divisorCoeff,LowerPackage.table,not_le.mpr h]
  · have hs : ¬s∣B.p := fun hs => (Nat.le_of_dvd (by have := B.hp; omega) hs).not_gt h
    simp [coord,divisorCoeff,hs]

private theorem oriented (d i p : ℕ) (hi : i≤d) (hp : 2≤p) (s : Bool) :
    ∃ B : LowerPackage d, B.i=i ∧ B.p=p ∧
      (if s then 0<coord B i p else coord B i p<0) := by
  obtain ⟨B,C,_,_,_,h⟩ := signed_cap_packages (d-i) i p hp
  let L : LowerPackage d := ⟨i,p,hi,hp,B⟩
  let R : LowerPackage d := ⟨i,p,hi,hp,C⟩
  have hb : coord L i p = divisorCoeff p (B.H i) p := by
    apply congrArg (fun f => divisorCoeff p f p)
    funext g; simp [L,LowerPackage.table]
  have hc : coord R i p = divisorCoeff p (C.H i) p := by
    apply congrArg (fun f => divisorCoeff p f p)
    funext g; simp [R,LowerPackage.table]
  rw [← hb,← hc] at h
  rcases mul_neg_iff.mp h with ⟨l,r⟩ | ⟨l,r⟩
  · cases s
    · exact ⟨R,rfl,rfl,r⟩
    · exact ⟨L,rfl,rfl,l⟩
  · cases s
    · exact ⟨L,rfl,rfl,l⟩
    · exact ⟨R,rfl,rfl,r⟩

private theorem list_expansion {d} (L : List (LowerPackage d)) (B : ℕ)
    (hB : ∀ t ∈ L, t.p ≤ B+1) (j k : ℕ) :
    (L.map fun t => t.coefficient j k).sum = (L.map fun t => coord t j 1).sum +
      ∑ u ∈ range B, if u+2 ∣ k then (L.map fun t => coord t j (u+2)).sum else 0 := by
  induction L with
  | nil => simp
  | cons t L ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [show t.coefficient j k = _ from divisor_expansion t.p B (by have := t.hp; omega)
      (hB t (by simp)) (t.table j) k, ih (fun x hx => hB x (by simp [hx]))]
    rw [show (∑ u ∈ range B, if u+2 ∣ k then coord t j (u+2) + (L.map fun z => coord z j (u+2)).sum else 0) =
      (∑ u ∈ range B, if u+2 ∣ k then coord t j (u+2) else 0) +
      (∑ u ∈ range B, if u+2 ∣ k then (L.map fun z => coord z j (u+2)).sum else 0) by
        rw [← sum_add_distrib]; apply sum_congr rfl; intro u _; split <;> simp_all]
    unfold coord; ring

private theorem index_mod (w j u : ℕ) (hu : u<w) : (u+w*j)%w = u := by simp [Nat.mod_eq_of_lt hu]
private theorem index_div (w j u : ℕ) (hu : u<w) : (u+w*j)/w = j := by
  rw [Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hu,Nat.zero_add]

/-- Every residual gcd-invariant array through degree d, with common initial period P,
can be corrected to any list of *minimal* periods by adding a list of genuine
(d+2)-dimensional wedge packages. D is the common positive multiplicity of the
initial package. No geometric realization of the sum is assumed here. -/
theorem prescribe_lower_periods (d P w : ℕ) (hP : 0<P) (hw : 0<w) (hbound : P≤w+1)
    (initial : ℕ → ℕ → ℚ) (target : ℕ → ℕ)
    (ht : ∀ j≤d, 0<target j ∧ target j≤w+1) :
    ∃ (D : ℕ) (L : List (LowerPackage d)), 0<D ∧
      ∀ j≤d, ∃ c : ℚ,
        (∀ k, (D:ℚ)*initial j (k.gcd P) + (L.map fun B => B.coefficient j k).sum =
          c+(if target j ∣ k then (D:ℚ) else 0)) ∧
        ∀ t, (∀ k : ℕ, (D:ℚ)*initial j ((k+t).gcd P) + (L.map fun B => B.coefficient j (k+t)).sum =
          (D:ℚ)*initial j (k.gcd P) + (L.map fun B => B.coefficient j k).sum) ↔ target j ∣ t := by
  classical
  let N := w*(d+1)
  have ih (x : ℕ) (hx : x<N) : x/w≤d := by
    have := (Nat.div_lt_iff_lt_mul hw).mpr (show x<(d+1)*w by simpa [N,Nat.mul_comm] using hx)
    omega
  let pack (x : ℕ) (s : Bool) : LowerPackage d :=
    (oriented d (min (x/w) d) (x%w+2) (min_le_right ..) (by omega) s).choose
  have spec (x : ℕ) (s : Bool) := (oriented d (min (x/w) d) (x%w+2)
    (min_le_right ..) (by omega) s).choose_spec
  let v (x : ℕ) (s : Bool) (y : ℕ) := coord (pack x s) (y/w) (y%w+2)
  let a (y : ℕ) := divisorCoeff P (initial (y/w)) (y%w+2)
  let b (y : ℕ) : ℚ := if target (y/w)=y%w+2 then 1 else 0
  have diag (x : ℕ) (hx : x<N) : 0<v x true x ∧ v x false x<0 := by
    have ht := (spec x true).2.2
    have hf := (spec x false).2.2
    simpa [v,pack,min_eq_left (ih x hx)] using And.intro ht hf
  have tri (x : ℕ) (hx : x<N) (y : ℕ) (hxy : x<y) (s : Bool) : v x s y=0 := by
    apply coord_zero
    rw [(spec x s).1,(spec x s).2.1,min_eq_left (ih x hx)]
    have dx := Nat.mod_add_div x w
    have dy := Nat.mod_add_div y w
    have dm : x/w ≤ y/w := Nat.div_le_div_right hxy.le
    rcases lt_or_eq_of_le dm with h | h
    · exact Or.inl h
    · right; rw [h] at dx; omega
  obtain ⟨D,T,hD,hT,hsolve⟩ := integral_triangular_packages N v diag tri a b
  let L := T.map fun t => pack t.1 t.2
  have hL : ∀ t ∈ L, t.p≤w+1 := by
    intro t ht
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht
    rw [(spec x.1 x.2).2.1]
    have := Nat.mod_lt x.1 hw; omega
  refine ⟨D,L,hD,?_⟩
  intro j hj
  let c := (D:ℚ)*divisorCoeff P (initial j) 1 + (L.map fun t => coord t j 1).sum -
    (if target j=1 then (D:ℚ) else 0)
  have coord_eq (u : ℕ) (hu : u<w) :
      (D:ℚ)*divisorCoeff P (initial j) (u+2) + (L.map fun t => coord t j (u+2)).sum =
      (if target j=u+2 then (D:ℚ) else 0) := by
    have lo : u+w*j < N := by
      calc
        _ < w+w*j := Nat.add_lt_add_right hu _
        _ = w*(j+1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.succ_le_succ hj)
    have h := hsolve _ lo
    simpa [L,a,b,v,index_mod w j u hu,index_div w j u hu,Function.comp_def,mul_ite] using h
  have eqn (k : ℕ) : (D:ℚ)*initial j (k.gcd P) + (L.map fun t => t.coefficient j k).sum =
      c+(if target j ∣ k then (D:ℚ) else 0) := by
    rw [divisor_expansion P w hP hbound (initial j) k,list_expansion L w hL j k,mul_add,mul_sum]
    let row (u : ℕ) := if u+2 ∣ k ∧ target j=u+2 then (D:ℚ) else 0
    have sum_id :
        (∑ u ∈ range w, (D:ℚ)*(if u+2 ∣ k then divisorCoeff P (initial j) (u+2) else 0)) +
        (∑ u ∈ range w, if u+2 ∣ k then (L.map fun t => coord t j (u+2)).sum else 0) =
        ∑ u ∈ range w, row u := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro u hu
      by_cases h : u+2 ∣ k
      · simpa [row,h] using coord_eq u (mem_range.mp hu)
      · simp [row,h]
    have small := (ht j hj).1
    have big := (ht j hj).2
    have hr : ∑ u ∈ range w, row u =
        (if target j ∣ k then (D:ℚ) else 0) - (if target j=1 then (D:ℚ) else 0) := by
      by_cases h1 : target j=1
      · simp [row,h1]
      · have idx : target j-2<w := by omega
        have hidx : target j-2+2=target j := by omega
        rw [sum_eq_single (target j-2)]
        · simp [row,hidx,h1]
        · intro u _ hu
          have hne : target j ≠ u+2 := by omega
          simp [row,hne]
        · simp [mem_range.mpr idx]
    dsimp only [c]
    linarith only [sum_id,hr]
  refine ⟨c,eqn,?_⟩
  intro t
  simp_rw [eqn]
  exact indicator_period_iff _ _ _ _ (by exact_mod_cast hD.ne')

#print axioms LowerPackage.count_eq
#print axioms prescribe_lower_periods
end
end KiwiLean.Wave3_7
