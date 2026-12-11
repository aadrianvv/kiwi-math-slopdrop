import KiwiLean.WeightEnumerator.Wave41_8Enumerator

namespace KiwiLean.Wave41_8
open scoped BigOperators

structure Clause (I : Type*) where
  width : ℕ
  vars : Fin width → I
  forbidden : Mask (Fin width)

def Clause.sat {I : Type*} (C : Clause I) (m : Mask I) : Prop :=
  m ∘ C.vars ≠ C.forbidden

def formulaSat {I J : Type*} (C : J → Clause I) (m : Mask I) : Prop :=
  ∀ j,(C j).sat m

def guarded {I K : Type*} (C : Clause I) (e : I → K) (z : K) (b : Bit) : Clause K where
  width := C.width+1
  vars := Fin.cases z (e ∘ C.vars)
  forbidden := Fin.cases b C.forbidden

theorem guarded_sat {I K : Type*} (C : Clause I) (e : I → K) (z : K) (b : Bit) (m : Mask K) :
    (guarded C e z b).sat m ↔ m z≠b ∨ C.sat (m∘e) := by
  classical
  unfold Clause.sat
  have E : m ∘ (guarded C e z b).vars=(guarded C e z b).forbidden ↔
      m z=b ∧ (m ∘ e) ∘ C.vars=C.forbidden := by
    constructor
    · intro H
      refine ⟨congrFun H (⟨0,Nat.zero_lt_succ _⟩ : Fin (C.width+1)),?_⟩
      funext a
      exact congrFun H a.succ
    · rintro ⟨H,J⟩
      funext a
      refine Fin.cases H (fun i => congrFun J i) a
  exact (not_congr E).trans not_and_or

def mustZero {I : Type*} (i : I) : Clause I := ⟨1,fun _ => i,fun _ => 1⟩

theorem mustZero_sat {I : Type*} (i : I) (m : Mask I) : (mustZero i).sat m ↔ m i=0 := by
  unfold mustZero Clause.sat
  have H : m ∘ (fun _ : Fin 1 => i)=(fun _ => (1:Bit)) ↔ m i=1 :=
    ⟨fun h => congrFun h 0,fun h => funext (fun _ => h)⟩
  change ¬(m ∘ (fun _ : Fin 1 => i)=(fun _ => (1:Bit))) ↔ m i=0
  rw [not_congr H]
  rcases bit_zero_or_one (m i) with h|h <;> rw [h] <;> decide

variable {A B U V : Type*}
abbrev SelVars (A B : Type*) := Unit ⊕ (A ⊕ B)
abbrev SelClauses (A B U V : Type*) := (U ⊕ V) ⊕ (A ⊕ B)

def selected (F : U → Clause A) (G : V → Clause B) :
    SelClauses A B U V → Clause (SelVars A B)
  | .inl (.inl j) => guarded (F j) (fun u => .inr (.inl u)) (.inl ()) 0
  | .inl (.inr j) => guarded (G j) (fun v => .inr (.inr v)) (.inl ()) 1
  | .inr (.inl u) => guarded (mustZero u) (fun u => .inr (.inl u)) (.inl ()) 1
  | .inr (.inr v) => guarded (mustZero v) (fun v => .inr (.inr v)) (.inl ()) 0

def selAssign (z : Bit) (x : Mask A) (y : Mask B) : Mask (SelVars A B) :=
  Sum.elim (fun _ => z) (Sum.elim x y)

theorem selected_sat_zero (F : U → Clause A) (G : V → Clause B) (x : Mask A) (y : Mask B) :
    formulaSat (selected F G) (selAssign 0 x y) ↔ formulaSat F x ∧ y=0 := by
  constructor
  · intro h
    refine ⟨fun j => ?_,funext (fun b => ?_)⟩
    · have H := (guarded_sat (F j) (fun u => (Sum.inr (.inl u) : SelVars A B)) (Sum.inl ()) 0 (selAssign 0 x y)).mp (h (.inl (.inl j)))
      exact H.resolve_left (by simp [selAssign])
    · have H := (guarded_sat (mustZero b) (fun v => (Sum.inr (.inr v) : SelVars A B)) (Sum.inl ()) 0 (selAssign 0 x y)).mp (h (.inr (.inr b)))
      exact (mustZero_sat b y).mp (H.resolve_left (by simp [selAssign]))
  · rintro ⟨hF,rfl⟩ j
    rcases j with (j|j) <;> rcases j with j|j
    · exact (guarded_sat ..).mpr (Or.inr (hF j))
    · exact (guarded_sat ..).mpr (Or.inl (by change (0:Bit)≠1; decide))
    · exact (guarded_sat ..).mpr (Or.inl (by change (0:Bit)≠1; decide))
    · exact (guarded_sat ..).mpr (Or.inr ((mustZero_sat j 0).mpr rfl))

theorem selected_sat_one (F : U → Clause A) (G : V → Clause B) (x : Mask A) (y : Mask B) :
    formulaSat (selected F G) (selAssign 1 x y) ↔ formulaSat G y ∧ x=0 := by
  constructor
  · intro h
    refine ⟨fun j => ?_,funext (fun b => ?_)⟩
    · have H := (guarded_sat (G j) (fun u => (Sum.inr (.inr u) : SelVars A B)) (Sum.inl ()) 1 (selAssign 1 x y)).mp (h (.inl (.inr j)))
      exact H.resolve_left (by simp [selAssign])
    · have H := (guarded_sat (mustZero b) (fun v => (Sum.inr (.inl v) : SelVars A B)) (Sum.inl ()) 1 (selAssign 1 x y)).mp (h (.inr (.inl b)))
      exact (mustZero_sat b x).mp (H.resolve_left (by simp [selAssign]))
  · rintro ⟨hG,rfl⟩ j
    rcases j with (j|j) <;> rcases j with j|j
    · exact (guarded_sat ..).mpr (Or.inl (by change (1:Bit)≠0; decide))
    · exact (guarded_sat ..).mpr (Or.inr (hG j))
    · exact (guarded_sat ..).mpr (Or.inr ((mustZero_sat j 0).mpr rfl))
    · exact (guarded_sat ..).mpr (Or.inl (by change (1:Bit)≠0; decide))

theorem selected_width_pos (F : U → Clause A) (G : V → Clause B) (j : SelClauses A B U V) :
    0<(selected F G j).width := by
  rcases j with (j|j) <;> rcases j with j|j <;> simp [selected,guarded,mustZero]

theorem selected_width_le (F : U → Clause A) (G : V → Clause B)
    (hF : ∀ j,(F j).width≤3) (hG : ∀ j,(G j).width≤3) (j : SelClauses A B U V) :
    (selected F G j).width≤4 := by
  rcases j with (j|j) <;> rcases j with j|j <;> simp [selected,guarded,mustZero] <;> first | exact Nat.lt_succ_of_le (hF _) | exact Nat.lt_succ_of_le (hG _)

#print axioms selected_sat_zero
#print axioms selected_sat_one
end KiwiLean.Wave41_8
