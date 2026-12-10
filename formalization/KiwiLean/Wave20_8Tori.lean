import KiwiLean.Wave20_8

/-! The four further torus witnesses from the Wave 20.8 release. Each finite
occupancy check uses kernel reduction. The previously proved modular bound
then gives optimality for all four sides. -/
namespace KiwiLean.Wave20_8

set_option maxRecDepth 10000
set_option maxHeartbeats 0

def holes9 : Finset (Point 9) :=
  {(0,0),(0,1),(0,6),(1,1),(1,3),(2,0),(2,7),(3,4),
   (3,5),(4,7),(4,8),(5,0),(5,2),(5,3),(6,5),(6,8),
   (7,6),(7,8),(8,2),(8,4)}

def holes12 : Finset (Point 12) :=
  {(0,0),(0,5),(1,3),(1,5),(2,7),(2,8),(2,9),(3,0),
   (3,11),(4,6),(4,8),(5,2),(5,3),(6,1),(6,4),(7,6),
   (7,10),(8,1),(8,7),(9,9),(9,10),(9,11),(10,4),(10,6),
   (11,0),(11,2)}

def holes15 : Finset (Point 15) :=
  {(0,0),(0,12),(1,9),(1,11),(2,5),(2,13),(3,8),(3,10),
   (4,10),(4,13),(5,3),(5,4),(5,6),(5,7),(6,2),(6,4),
   (7,2),(7,14),(8,12),(8,14),(9,9),(9,11),(10,7),(10,9),
   (11,5),(11,8),(12,1),(12,6),(13,1),(13,3),(14,0),(14,7)}

def holes18 : Finset (Point 18) :=
  {(0,0),(0,9),(1,15),(1,17),(2,6),(2,14),(3,16),(3,17),
   (4,1),(4,3),(5,8),(5,17),(6,9),(6,11),(6,12),(7,4),
   (7,12),(8,6),(8,16),(9,5),(9,8),(10,2),(10,11),(11,4),
   (11,13),(12,0),(12,1),(12,2),(13,13),(13,15),(14,14),(14,15),
   (15,7),(15,10),(16,5),(16,7),(17,3),(17,10)}

private theorem optimum_of_witness {n : ℕ} [NeZero n] (hn : 3 ∣ n)
    (S : Finset (Point n)) (hs : TwoHit S) (hc : S.card = 2*n+2) :
    ∃ U : Finset (Point n), TwoHit U ∧ U.card = 2*n+2 ∧
      ∀ T : Finset (Point n), TwoHit T → U.card ≤ T.card :=
  ⟨S,hs,hc,fun T ht => hc ▸ two_hit_lower_bound hn T ht⟩

theorem additional_torus_optima (n : ℕ) (hn : n = 9 ∨ n = 12 ∨ n = 15 ∨ n = 18) :
    ∃ S : Finset (Point n), TwoHit S ∧ S.card = 2*n+2 ∧
      ∀ T : Finset (Point n), TwoHit T → S.card ≤ T.card := by
  rcases hn with rfl | rfl | rfl | rfl
  · exact optimum_of_witness (by decide) holes9
      (by intro d; cases d <;> decide +kernel) (by decide +kernel)
  · exact optimum_of_witness (by decide) holes12
      (by intro d; cases d <;> decide +kernel) (by decide +kernel)
  · exact optimum_of_witness (by decide) holes15
      (by intro d; cases d <;> decide +kernel) (by decide +kernel)
  · exact optimum_of_witness (by decide) holes18
      (by intro d; cases d <;> decide +kernel) (by decide +kernel)

#print axioms additional_torus_optima
end KiwiLean.Wave20_8
