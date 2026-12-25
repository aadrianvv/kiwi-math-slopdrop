import KiwiLean.S0047.EnlargedTwelveResidualGeometry

/-! The exact failure set of the five central slots under the residual
area inequalities. The first four columns determine the whole diagram
in each exceptional case, since then the area bound is attained. -/
namespace KiwiLean.S0047.TwelveResidual

def residualHeaders : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(16,10,10,10,10), (17,12,10,10,10),
   (18,12,12,10,10), (18,14,10,10,10),
   (19,12,12,12,10), (19,14,12,10,10), (19,16,10,10,10),
   (20,14,12,12,10), (20,14,14,10,10), (20,16,12,10,10),
   (20,18,10,10,10), (20,12,12,12,12)]

def capacity (a : ℕ) := (a-3)/2

private theorem rigid {a b c q v r : ℕ} (ar : a+b+c+q+7*v ≥ 78+2*r)
    (ab : b ≤ a) (bc : c ≤ b) (cq : q ≤ c) (qv : v ≤ q)
    (qmax : q ≤ 12) (rmax : r ≤ 20)
    (small : capacity a + capacity b + capacity c + capacity q + capacity v < r) :
    v = 10 ∧ a+b+c+q = 8+2*r ∧ (r,a,b,c,q) ∈ residualHeaders := by
  unfold capacity at small
  have v10 : v = 10 := by omega
  subst v
  have mass : a+b+c+q = 8+2*r := by omega
  have ev : a%2=0 ∧ b%2=0 ∧ c%2=0 ∧ q%2=0 := by omega
  refine ⟨rfl,mass,?_⟩
  clear small ar
  simp only [residualHeaders,List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq]
  have qr : q = 10 ∨ q = 12 := by omega
  have cr : c = 10 ∨ c = 12 := by omega
  have br : b = 10 ∨ b = 12 ∨ b = 14 := by omega
  rcases qr with rfl|rfl <;> rcases cr with rfl|rfl <;> rcases br with rfl|rfl|rfl <;>
    norm_num <;> omega

theorem five_capacity (μ : YoungDiagram) (r : ℕ) (upper : r ≤ 20)
    (area : μ.card = 78 + 2*r) (cut : μ.rowLen 0 + μ.rowLen 1 ≤ 22)
    (head : μ.colLen 0 + μ.colLen 1 + μ.colLen 2 + μ.colLen 3 ≤ 2*r+19)
    (lo : 9 ≤ μ.colLen 3) (hi : μ.colLen 3 ≤ 12) :
    (r ≤ capacity (μ.colLen 0) + capacity (μ.colLen 1) + capacity (μ.colLen 2) +
      capacity (μ.colLen 3) + capacity (μ.colLen 4) ∧
      6 ≤ μ.colLen 5 ∧ 6 ≤ μ.colLen 6 ∧ 3 ≤ μ.colLen 7 ∧ 1 ≤ μ.colLen 8) ∨
    (μ.colLen 4 = 10 ∧ μ.colLen 0 + μ.colLen 1 + μ.colLen 2 + μ.colLen 3 = 8+2*r ∧
      (r,μ.colLen 0,μ.colLen 1,μ.colLen 2,μ.colLen 3) ∈ residualHeaders) := by
  obtain ⟨A,H⟩ := height_bounds μ r area cut head lo hi
  by_cases h : r ≤ capacity (μ.colLen 0) + capacity (μ.colLen 1) + capacity (μ.colLen 2) +
      capacity (μ.colLen 3) + capacity (μ.colLen 4)
  · exact Or.inl ⟨h,H⟩
  right
  exact rigid A (μ.colLen_anti 0 1 (by decide)) (μ.colLen_anti 1 2 (by decide))
    (μ.colLen_anti 2 3 (by decide)) (μ.colLen_anti 3 4 (by decide)) hi upper (by omega)
#print axioms five_capacity
end KiwiLean.S0047.TwelveResidual
