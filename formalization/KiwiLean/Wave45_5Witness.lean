module

public import KiwiLean.Wave45_5Core
public import KiwiLean.Wave45_5Planar
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Fintype.Basic

/-! Literal straight-line witnesses for each requested edge count. -/

@[expose] public section
namespace KiwiLean.Wave45_5

private structure RawWitness where
  points : List (ℤ × ℤ)
  edges : List (ℕ × ℕ)

private def RawWitness.pointAt (w : RawWitness) (i : ℕ) : ℤ × ℤ :=
  w.points[i]?.getD (0,0)

private abbrev RawWitness.Vertex (w : RawWitness) := Fin w.points.length

private def RawWitness.graph (w : RawWitness) : SimpleGraph w.Vertex where
  Adj a b := a ≠ b ∧ ((a.val,b.val) ∈ w.edges ∨ (b.val,a.val) ∈ w.edges)
  symm := ⟨fun _ _ ⟨hne,h⟩ => ⟨hne.symm,h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance (w : RawWitness) : DecidableRel w.graph.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ ((a.val,b.val) ∈ w.edges ∨ (b.val,a.val) ∈ w.edges)))

private def RawWitness.separated (w : RawWitness) (e f : ℕ × ℕ) : Prop :=
  e.1 ≠ f.1 → e.1 ≠ f.2 → e.2 ≠ f.1 → e.2 ≠ f.2 →
    0 < turn (w.pointAt e.1) (w.pointAt e.2) (w.pointAt f.1) *
        turn (w.pointAt e.1) (w.pointAt e.2) (w.pointAt f.2) ∨
    0 < turn (w.pointAt f.1) (w.pointAt f.2) (w.pointAt e.1) *
        turn (w.pointAt f.1) (w.pointAt f.2) (w.pointAt e.2)

private instance (w : RawWitness) (e f : ℕ × ℕ) : Decidable (w.separated e f) := by
  unfold RawWitness.separated
  infer_instance

private theorem turn_swap_first (a b c : ℤ × ℤ) : turn b a c = -turn a b c := by
  unfold turn
  ring

private theorem RawWitness.separated_swap_left (w : RawWitness) (e f : ℕ × ℕ) :
    w.separated e.swap f ↔ w.separated e f := by
  constructor
  · intro h h₁ h₂ h₃ h₄
    have he := h h₃ h₄ h₁ h₂
    simp only [Prod.fst_swap, Prod.snd_swap] at he
    rw [turn_swap_first (w.pointAt e.1) (w.pointAt e.2) (w.pointAt f.1),
      turn_swap_first (w.pointAt e.1) (w.pointAt e.2) (w.pointAt f.2), neg_mul_neg] at he
    simpa only [mul_comm] using he
  · intro h h₁ h₂ h₃ h₄
    have he := h h₃ h₄ h₁ h₂
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [turn_swap_first (w.pointAt e.1) (w.pointAt e.2) (w.pointAt f.1),
      turn_swap_first (w.pointAt e.1) (w.pointAt e.2) (w.pointAt f.2), neg_mul_neg]
    simpa only [mul_comm] using he

private theorem RawWitness.separated_comm (w : RawWitness) (e f : ℕ × ℕ) :
    w.separated e f ↔ w.separated f e := by
  constructor <;> intro h h₁ h₂ h₃ h₄ <;>
    exact (h h₁.symm h₃.symm h₂.symm h₄.symm).symm

private theorem RawWitness.separated_swap_right (w : RawWitness) (e f : ℕ × ℕ) :
    w.separated e f.swap ↔ w.separated e f :=
  (w.separated_comm e f.swap).trans ((w.separated_swap_left f e).trans (w.separated_comm f e))

private def RawWitness.checkSeparation (w : RawWitness) : Bool :=
  w.edges.all fun e => w.edges.all fun f => decide (w.separated e f)

private theorem RawWitness.separated_of_check (w : RawWitness) (h : w.checkSeparation = true)
    (e f : ℕ × ℕ) (he : e ∈ w.edges ∨ e.swap ∈ w.edges)
    (hf : f ∈ w.edges ∨ f.swap ∈ w.edges) : w.separated e f := by
  have hpair (a b : ℕ × ℕ) (ha : a ∈ w.edges) (hb : b ∈ w.edges) : w.separated a b :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h a ha) b hb)
  rcases he with he | he <;> rcases hf with hf | hf
  · exact hpair e f he hf
  · exact (w.separated_swap_right e f).mp (hpair e f.swap he hf)
  · exact (w.separated_swap_left e f).mp (hpair e.swap f he hf)
  · exact (w.separated_swap_left e f).mp ((w.separated_swap_right e.swap f).mp
      (hpair e.swap f.swap he hf))

private def RawWitness.checked (w : RawWitness) (m : ℕ) : Prop :=
  w.graph.edgeFinset.card = m ∧ specialty w.graph = answer m ∧
  (∀ a b : w.Vertex, w.pointAt a.val = w.pointAt b.val → a = b) ∧
  (∀ a b c : w.Vertex, a ≠ b → a ≠ c → b ≠ c →
    turn (w.pointAt a.val) (w.pointAt b.val) (w.pointAt c.val) ≠ 0) ∧
  w.checkSeparation = true

private instance (w : RawWitness) (m : ℕ) : Decidable (w.checked m) := by
  unfold RawWitness.checked
  infer_instance

private theorem RawWitness.planar_of_checked (w : RawWitness) (m : ℕ)
    (h : w.checked m) : HasStraightLineDrawing w.graph := by
  obtain ⟨_,_,hinj,hgen,hsep⟩ := h
  apply hasStraightLineDrawing_of_integer w.graph (fun a => w.pointAt a.val) hinj hgen
  intro a b c d hab hcd hac had hbc hbd
  have h := w.separated_of_check hsep (a.val,b.val) (c.val,d.val) hab.2 hcd.2
  exact h (fun he => hac (Fin.ext he)) (fun he => had (Fin.ext he))
    (fun he => hbc (Fin.ext he)) (fun he => hbd (Fin.ext he))

/- The row comments identify the catalogue graph and its deleted edges.
   The 26-edge row has leaves at vertices 0 and 9 of the indicated graph6
   triangulation. The 31-edge row uses the source's leaf augmentation of
   the icosahedron, and the 32-edge row uses Sah–Sawhney's prior insertion. -/
private def witnessData : ℕ → RawWitness
  -- E|~G, deleting (3,4), (0,3)
  | 10 => ⟨[(-4,2), (3903,-4), (-1,3903), (403,1700), (1198,1196), (1704,403)],
    [(0,1), (0,2), (0,4), (0,5), (1,2), (1,4), (1,5), (2,3), (2,4),
     (4,5)]⟩
  -- E|~G, deleting (0,4)
  | 11 => ⟨[(3,4), (3903,3), (4,3899), (398,1704), (1203,1198), (1697,403)],
    [(0,1), (0,2), (0,3), (0,5), (1,2), (1,4), (1,5), (2,3), (2,4),
     (3,4), (4,5)]⟩
  -- E|tw
  | 12 => ⟨[(3,0), (504,1), (-2,502), (96,201), (203,100), (203,199)],
    [(0,1), (0,2), (0,3), (0,4), (1,2), (1,4), (1,5), (2,3), (2,5),
     (3,4), (3,5), (4,5)]⟩
  -- F|tJw, deleting (4,5), (1,5)
  | 13 => ⟨[(0,0), (20398,-1), (-2,20399), (4798,7798), (9597,3704), (13199,3600), (9596,7102)],
    [(0,1), (0,2), (0,3), (0,4), (1,2), (1,4), (1,6), (2,3), (2,6),
     (3,4), (3,6), (4,6), (5,6)]⟩
  -- F|fJw, deleting (0,1)
  | 14 => ⟨[(-3,4), (21599,0), (0,21600), (3097,8503), (4800,4803), (8502,3102), (7597,7600)],
    [(0,2), (0,3), (0,4), (0,5), (1,2), (1,5), (1,6), (2,3), (2,6),
     (3,4), (3,6), (4,5), (4,6), (5,6)]⟩
  -- F|fJw
  | 15 => ⟨[(-1,-4), (21604,-4), (-2,21599), (3096,8496), (4798,4801), (8499,3097), (7601,7603)],
    [(0,1), (0,2), (0,3), (0,4), (0,5), (1,2), (1,5), (1,6), (2,3),
     (2,6), (3,4), (3,6), (4,5), (4,6), (5,6)]⟩
  -- G|tIJ{, deleting (6,7), (1,6)
  | 16 => ⟨[(1,3), (85703,0), (2,85699), (22003,31596), (42502,14300), (59299,13499), (63496,13300), (45500,26401)],
    [(0,1), (0,2), (0,3), (0,4), (1,2), (1,4), (1,5), (1,7), (2,3),
     (2,7), (3,4), (3,7), (4,5), (4,7), (5,6), (5,7)]⟩
  -- G~eMI{, deleting (0,2)
  | 17 => ⟨[(4,2), (91900,1), (0,91898), (32304,21600), (25897,8496), (27599,4802), (40802,3100), (43704,7601)],
    [(0,1), (0,3), (0,4), (0,5), (0,6), (1,2), (1,3), (1,6), (1,7),
     (2,3), (3,4), (3,7), (4,5), (4,7), (5,6), (5,7), (6,7)]⟩
  -- G|nIJ[
  | 18 => ⟨[(-2,-3), (73203,1), (-1,73199), (4803,34203), (14398,29403), (33600,13703), (46800,13199), (33600,25897)],
    [(0,1), (0,2), (0,3), (0,4), (0,5), (1,2), (1,5), (1,6), (1,7),
     (2,3), (2,4), (2,7), (3,4), (4,5), (4,7), (5,6), (5,7), (6,7)]⟩
  -- H|eMzd`, deleting (5,6), (0,5)
  | 19 => ⟨[(-4,4), (306897,4), (-1,306902), (53101,105304), (49500,47298), (48600,32797), (96300,51102), (119701,121200), (142197,142701)],
    [(0,1), (0,2), (0,3), (0,4), (0,6), (1,2), (1,6), (1,7), (1,8),
     (2,3), (2,7), (2,8), (3,4), (3,6), (3,7), (4,5), (4,6), (6,7),
     (7,8)]⟩
  -- H|tZHkF, deleting (5,8)
  | 20 => ⟨[(-2,0), (406197,1), (-2,406196), (98402,167402), (173997,76397), (191398,138201), (177903,188303), (126602,216199), (165299,180901)],
    [(0,1), (0,2), (0,3), (0,4), (1,2), (1,4), (1,5), (1,6), (2,3),
     (2,6), (2,7), (3,4), (3,5), (3,7), (4,5), (5,6), (5,7), (6,7),
     (6,8), (7,8)]⟩
  -- H|tJHc^
  | 21 => ⟨[(-2,2), (78202,0), (3,78199), (16803,33804), (33798,16804), (44104,20299), (34496,34496), (20301,44102), (29897,29898)],
    [(0,1), (0,2), (0,3), (0,4), (1,2), (1,4), (1,5), (1,6), (2,3),
     (2,6), (2,7), (3,4), (3,7), (3,8), (4,5), (4,8), (5,6), (5,8),
     (6,7), (6,8), (7,8)]⟩
  -- I|fYJCv?w, deleting (8,9), (4,5)
  | 22 => ⟨[(-2,-1), (231796,3), (-2,231797), (40201,86797), (41599,46000), (84596,51201), (119198,69404), (105102,99496), (74796,105000), (99700,91302)],
    [(0,1), (0,2), (0,3), (0,4), (0,5), (1,2), (1,5), (1,6), (1,7),
     (2,3), (2,7), (2,8), (3,4), (3,5), (3,8), (5,6), (5,8), (6,7),
     (6,8), (6,9), (7,8), (7,9)]⟩
  -- I|fYJCv?w, deleting (4,5)
  | 23 => ⟨[(0,-3), (231796,0), (2,231802), (40204,86801), (41598,45999), (84600,51203), (119196,69399), (105103,99496), (74797,104997), (99703,91302)],
    [(0,1), (0,2), (0,3), (0,4), (0,5), (1,2), (1,5), (1,6), (1,7),
     (2,3), (2,7), (2,8), (3,4), (3,5), (3,8), (5,6), (5,8), (6,7),
     (6,8), (6,9), (7,8), (7,9), (8,9)]⟩
  -- I|tJHc\@w
  | 24 => ⟨[(2,-2), (162399,-2), (-1,162398), (35397,68998), (69000,35396), (86303,47103), (72497,72496), (47104,86298), (60903,60903), (66700,66703)],
    [(0,1), (0,2), (0,3), (0,4), (1,2), (1,4), (1,5), (1,6), (2,3),
     (2,6), (2,7), (3,4), (3,7), (3,8), (4,5), (4,8), (5,6), (5,8),
     (5,9), (6,7), (6,9), (7,8), (7,9), (8,9)]⟩
  -- J|tJHc\@wK_, deleting (6,10), (5,10)
  | 25 => ⟨[(2,-4), (4822799,0), (3,4822796), (1053600,2051996), (2041800,1067202), (2520297,1465397), (2171699,2106604), (1413901,2551398), (1812304,1818601), (2031904,1957003), (2241304,1842997)],
    [(0,1), (0,2), (0,3), (0,4), (1,2), (1,4), (1,5), (1,6), (2,3),
     (2,6), (2,7), (3,4), (3,7), (3,8), (4,5), (4,8), (5,6), (5,8),
     (5,9), (6,7), (6,9), (7,8), (7,9), (8,9), (9,10)]⟩
  -- I|tJHc\@w with leaves at 0 and 9
  | 26 => ⟨[(-1,-1), (1299202,4), (-4,1299198), (283203,551996), (552004,283198), (690402,376799), (580002,579999), (376796,690399), (487198,487198), (533599,533603), (115702,17701), (546299,526696)],
    [(0,1), (0,2), (0,3), (0,4), (0,10), (1,2), (1,4), (1,5), (1,6),
     (2,3), (2,6), (2,7), (3,4), (3,7), (3,8), (4,5), (4,8), (5,6),
     (5,8), (5,9), (6,7), (6,9), (7,8), (7,9), (8,9), (9,11)]⟩
  -- J|eMIDpEW]_
  | 27 => ⟨[(3,0), (5198300,-1), (-3,5198297), (999100,1824104), (1159701,871200), (1280401,520802), (2173298,430899), (2599199,852603), (2105397,1820997), (1730402,1230002), (1788596,781103)],
    [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (1,2), (1,6), (1,7),
     (1,8), (2,3), (2,8), (3,4), (3,8), (3,9), (4,5), (4,9), (4,10),
     (5,6), (5,10), (6,7), (6,10), (7,8), (7,9), (7,10), (8,9), (9,10)]⟩
  -- K~eKMD@UGX_|, deleting (1,2), (0,2)
  | 28 => ⟨[(-3,-2), (22346404,-2), (-1,22346398), (8302803,5198302), (7208399,1824099), (6376798,871202), (6335998,520798), (10030799,430899), (12535196,852602), (11959199,1820997), (9403197,1230002), (8936401,781098)],
    [(0,1), (0,3), (0,4), (0,5), (0,6), (0,7), (1,3), (1,7), (1,8),
     (1,9), (2,3), (3,4), (3,9), (4,5), (4,9), (4,10), (5,6), (5,10),
     (5,11), (6,7), (6,11), (7,8), (7,11), (8,9), (8,10), (8,11), (9,10),
     (10,11)]⟩
  -- K|eMIDpCWw_z, deleting (0,3)
  | 29 => ⟨[(4,-3), (25183101,0), (-3,25183104), (5055601,8242802), (4480802,4155496), (6166296,3185597), (10632603,2344199), (12796801,4300697), (10364503,8775201), (8787004,6149402), (6701299,5193603), (9016798,4234699)],
    [(0,1), (0,2), (0,4), (0,5), (0,6), (1,2), (1,6), (1,7), (1,8),
     (2,3), (2,8), (3,4), (3,8), (3,9), (3,10), (4,5), (4,10), (5,6),
     (5,10), (5,11), (6,7), (6,11), (7,8), (7,9), (7,11), (8,9), (9,10),
     (9,11), (10,11)]⟩
  -- icosahedron
  | 31 => ⟨[(13596,6403), (11197,11202), (6398,13596), (7198,9597), (9604,7199), (26398,-2), (-4,26396), (3998,11199), (6404,6403), (11204,4002), (9599,9597), (-3,-4), (13202,6901)],
    [(0,1), (0,4), (0,5), (0,9), (0,10), (0,12), (1,2), (1,5), (1,6),
     (1,10), (2,3), (2,6), (2,7), (2,10), (3,4), (3,7), (3,8), (3,10),
     (4,8), (4,9), (4,10), (5,6), (5,9), (5,11), (6,7), (6,11), (7,8),
     (7,11), (8,9), (8,11), (9,11)]⟩
  -- icosahedron
  | 32 => ⟨[(5097,2399), (4198,4200), (2399,5103), (2696,3596), (3597,2701), (9904,1), (-4,9904), (1503,4201), (2396,2404), (4198,1504), (3596,3603), (-1,0), (4299,3403)],
    [(0,1), (0,4), (0,5), (0,9), (0,10), (0,12), (1,2), (1,5), (1,6),
     (1,10), (1,12), (2,3), (2,6), (2,7), (2,10), (3,4), (3,7), (3,8),
     (3,10), (4,8), (4,9), (4,10), (5,6), (5,9), (5,11), (6,7), (6,11),
     (7,8), (7,11), (8,9), (8,11), (9,11)]⟩
  | _ => ⟨[],[]⟩

set_option maxHeartbeats 0 in
private theorem allWitnesses_checked (m : ℕ) (hm : InRange m) :
    (witnessData m).checked m := by
  obtain ⟨hmin,hmax,hne⟩ := hm
  interval_cases m
  all_goals first | contradiction | decide +kernel

/-- Every requested edge count has an actual plane straight-line witness
with exactly the claimed specialty. -/
theorem exists_planar_witness {m : ℕ} (hm : InRange m) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      HasStraightLineDrawing G ∧ G.edgeFinset.card = m ∧ specialty G = answer m := by
  let w := witnessData m
  have h := allWitnesses_checked m hm
  exact ⟨w.points.length,w.graph,inferInstance,w.planar_of_checked m h,h.1,h.2.1⟩

end KiwiLean.Wave45_5

#print axioms KiwiLean.Wave45_5.exists_planar_witness
