import KiwiLean.R411.LowOrderSpline

/-! Four-knot tests for all pairs with 7 ≤ n ≤ 16, 3 ≤ k ≤ n-4.
A common rational envelope and the two comparisons use integer arithmetic
throughout. These checks cover the coarse central bound 3/(2k+1) itself. -/
namespace KiwiLean.R411.Spline.Four

structure Knots where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def knots : Fin 10 → Knots
  | 0 => ⟨1148860834,1507244527,1735958570,1815292891⟩
  | 1 => ⟨1093132720,1389954448,1574095482,1637115289⟩
  | 2 => ⟨1045542336,1296501059,1448804495,1500395936⟩
  | 3 => ⟨1004764164,1220670808,1349422255,1392683753⟩
  | 4 => ⟨969604518,1158096133,1268900787,1305888558⟩
  | 5 => ⟨939067380,1105676378,1202458197,1234590258⟩
  | 6 => ⟨912346363,1061175088,1146763935,1175050607⟩
  | 7 => ⟨888795206,1022950395,1099440395,1124621867⟩
  | 8 => ⟨867896372,989775596,1058751566,1081383283⟩
  | 9 => ⟨849233827,960718763,1023403823,1043911388⟩

def order (s : Fin 10) : ℕ := 7 + s.val
def scale : ℤ := 32000000000

def ends (s : Fin 10) : Fin 4 → ℤ × ℤ
  | 0 => (0,(knots s).a)
  | 1 => ((knots s).a,(knots s).b)
  | 2 => ((knots s).b,(knots s).c)
  | 3 => ((knots s).c,(knots s).d)

def grid (s : Fin 10) (c : Fin 4) (i : Fin 32) : ℤ × ℤ :=
  let (p,q) := ends s c
  let u := p*(32-(i.val:ℤ)) + (i.val:ℤ)*q
  (u,u+q-p)

def control (s : Fin 10) (c : Fin 4) (i : Fin 32) (j : ℕ) : ℤ :=
  let z := knots s
  let (u,w) := grid s c i
  2*singleControl (order s) j u w z.a - 2*singleControl (order s) j u w z.b +
    2*singleControl (order s) j u w z.c - singleControl (order s) j u w z.d

def controlsOK (s : Fin 10) (c : Fin 4) (i : Fin 32) (j : ℕ) : Prop :=
  let n := order s
  let v := (2 : ℤ)^(n-1)*control s c i j;
  -(39*scale^n) ≤ 20*v ∧ 20*v ≤ scale^n

instance (s : Fin 10) (c : Fin 4) (i : Fin 32) (j : ℕ) :
    Decidable (controlsOK s c i j) := by unfold controlsOK; infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem controls_ok :
    ∀ (s : Fin 10) (c : Fin 4) (i : Fin 32) (j : Fin 17),
      j.val ≤ order s → controlsOK s c i j.val := by decide +kernel

theorem controls_bound (s : Fin 10) (c : Fin 4) (i : Fin 32) {j : ℕ} (hj : j ≤ order s) :
    controlsOK s c i j := by
  have hn : order s ≤ 16 := by unfold order; have := s.isLt; omega
  exact controls_ok s c i ⟨j, by omega⟩ hj

def jet (s : Fin 10) (k : ℕ) : ℚ :=
  let z := knots s
  let n := order s
  let r := n-k
  ((2*z.a^r-2*z.b^r+2*z.c^r-z.d^r : ℤ) : ℚ) * n.factorial * 2^(n-1) * (n+k) * (2*k).factorial /
    ((10:ℚ)^(9*r) * n * (n+k).factorial * 2^k * k.factorial)

def compareOK (s : Fin 10) (k : ℕ) : Prop :=
  let n := order s
  0 < jet s k ∧ 3/((2*k+1:ℕ):ℚ) < jet s k ∧
    (nearPref n k)^n * (nearBase n k)^k < (jet s k)^n

instance (s : Fin 10) (k : ℕ) : Decidable (compareOK s k) := by unfold compareOK; infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem strict_comparisons :
    ∀ (s : Fin 10) (k : Fin 13), 3 ≤ k.val → k.val + 4 ≤ order s → compareOK s k.val := by
  decide +kernel

#print axioms controls_bound
#print axioms strict_comparisons
end KiwiLean.R411.Spline.Four
