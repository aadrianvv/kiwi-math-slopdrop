module

public import KiwiLean.Wave39_8

/-! The literal 70-vertex polarity witness for Wave 39.8. -/

@[expose] public section
namespace KiwiLean.Wave39_8

/-- Adjacency rows of the bundled polarity witness, in its original vertex order.
Bit j of row i records the ordered adjacency (i,j). -/
def witnessRows : Array ℕ := #[
  0x3fe000000000000000, 0x002404040404040410, 0x002808080808080820,
  0x003010101010101040, 0x002080808080808082, 0x002101010101010104,
  0x002202020202020208, 0x040108009000420010, 0x080082040110004020,
  0x100201004804008040, 0x009004010042080002, 0x010040900208040004,
  0x020400480081100008, 0x2000001fe000000000, 0x008208002090040100,
  0x004081002048100210, 0x100400803002000020, 0x0400420024010800c0,
  0x020110002204004802, 0x081000402800820404, 0x010804002100409008,
  0x20001fe00000000000, 0x010100240802100080, 0x020200300100080010,
  0x004040210084021020, 0x008080280200410440, 0x080800205001040202,
  0x040400220050008804, 0x101000208408004108, 0x201fe0000000000000,
  0x020022011008008400, 0x008020820801005010, 0x040024004200900120,
  0x004020408102040840, 0x010021080010020002, 0x100030040080480204,
  0x080028100044010088, 0x2000000000001fe000, 0x041000880104002200,
  0x100800410210002090, 0x010210008041002420, 0x080104000088002040,
  0x004402100800402102, 0x020088004402003004, 0x008041041000802808,
  0x20000000001fe00000, 0x080401008200281000, 0x011002004080210810,
  0x008100500400208220, 0x020800840040220140, 0x100048020100300402,
  0x004204081000204084, 0x040080010800240008, 0x200000001fe0000000,
  0x100084100021020800, 0x080050080022008110, 0x0210010200204400a0,
  0x010408010020804240, 0x040200440028011002, 0x008002008024100004,
  0x004100804030080408, 0x20000000000000007f, 0x001008040201008001,
  0x040801100082004401, 0x080200810400500801, 0x100102080040841001,
  0x008410004108020081, 0x010080421004080101, 0x020044008810010201,
  0x002020202020202001
]

/-- The literal adjacency matrix, with no need for finite-field operations
during the certificate replay. -/
def witnessAdj (v x : Fin 70) : Bool :=
  (witnessRows[v.val]'(by exact v.isLt)).testBit x.val

private theorem witnessAdj_symm : ∀ v x : Fin 70, witnessAdj v x = witnessAdj x v := by
  decide +kernel

private theorem witnessAdj_diag : ∀ v : Fin 70, witnessAdj v v = false := by
  decide +kernel

/-- The polarity graph after the three published vertex deletions. -/
@[no_expose] def witnessGraph : SimpleGraph (Fin 70) where
  Adj v x := witnessAdj v x = true
  symm := ⟨by
    intro v x hv
    simpa only [witnessAdj_symm v x] using hv⟩
  loopless := ⟨by
    intro v hv
    exact Bool.noConfusion ((witnessAdj_diag v).symm.trans hv)⟩

theorem witnessGraph_adj (v x : Fin 70) :
    witnessGraph.Adj v x ↔ witnessAdj v x = true := Iff.rfl

instance (v x : Fin 70) : Decidable (witnessGraph.Adj v x) :=
  decidable_of_iff _ (witnessGraph_adj v x).symm

private def commonBits (v x : Fin 70) : ℕ :=
  witnessRows[v.val]'(by exact v.isLt) &&& witnessRows[x.val]'(by exact x.isLt)

private theorem commonBits_check : ∀ v x : Fin 70,
    v = x ∨ commonBits v x = 0 ∨ commonBits v x = 2^(commonBits v x).log2 := by
  decide +kernel

private theorem commonBits_has {v x y : Fin 70} (hv : witnessGraph.Adj v y)
    (hx : witnessGraph.Adj y x) : (commonBits v x).testBit y.val = true := by
  have h1 := (witnessGraph_adj _ _).mp hv
  have h2 := (witnessGraph_adj _ _).mp hx.symm
  rw [commonBits, Nat.testBit_and]
  change (witnessAdj v y && witnessAdj x y) = true
  rw [h1, h2]
  rfl

theorem witnessGraph_uniqueCommon : UniqueCommon witnessGraph := by
  intro v x u w hne hvu hux hvw hwx
  have hu := commonBits_has hvu hux
  have hw := commonBits_has hvw hwx
  rcases commonBits_check v x with he | hz | hone
  · exact (hne he).elim
  · simp [hz] at hu
  · have hu' := (congrArg (fun n : ℕ => n.testBit u.val) hone).symm.trans hu
    have hw' := (congrArg (fun n : ℕ => n.testBit w.val) hone).symm.trans hw
    simp only [Nat.testBit_two_pow, decide_eq_true_eq] at hu' hw'
    exact Fin.ext (hu'.symm.trans hw')

theorem witnessGraph_noFourCycle : NoFourCycle witnessGraph :=
  (noFourCycle_iff_uniqueCommon _).mpr witnessGraph_uniqueCommon

private theorem witnessDegreeSum :
    (∑ v : Fin 70, (Finset.univ.filter (fun x => witnessAdj v x = true)).card) = 602 := by
  decide +kernel

theorem witnessGraph_card_edges : witnessGraph.edgeFinset.card = 301 := by
  have hsum := witnessGraph.sum_degrees_eq_twice_card_edges
  simp only [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter, witnessGraph_adj,
    witnessDegreeSum] at hsum
  omega

theorem exists_graph_70_301 :
    ∃ (G : SimpleGraph (Fin 70)) (_ : DecidableRel G.Adj),
      UniqueCommon G ∧ G.edgeFinset.card = 301 :=
  ⟨witnessGraph,inferInstance,witnessGraph_uniqueCommon,witnessGraph_card_edges⟩

#print axioms witnessGraph_uniqueCommon
#print axioms witnessGraph_card_edges
#print axioms exists_graph_70_301

end KiwiLean.Wave39_8
