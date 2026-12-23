module

public import KiwiLean.S0410.Basic
public import KiwiLean.S0410.Endpoints
public import Init.Data.Array.Lemmas
public import Mathlib.Data.Nat.Bits

@[expose] public section

namespace KiwiLean.S0410

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def facetTable : List Triple := [
  t 0 0 9, t 0 1 8, t 0 2 7, t 0 3 6, t 0 4 5,
  t 0 5 4, t 0 6 3, t 0 7 2, t 0 8 1, t 0 9 0,
  t 1 0 8, t 1 1 7, t 1 2 6, t 1 3 5, t 1 4 4,
  t 1 5 3, t 1 6 2, t 1 7 1, t 1 8 0, t 2 0 7,
  t 2 1 6, t 2 2 5, t 2 3 4, t 2 4 3, t 2 5 2,
  t 2 6 1, t 2 7 0, t 3 0 6, t 3 1 5, t 3 2 4,
  t 3 3 3, t 3 4 2, t 3 5 1, t 3 6 0, t 4 0 5,
  t 4 1 4, t 4 2 3, t 4 3 2, t 4 4 1, t 4 5 0,
  t 5 0 4, t 5 1 3, t 5 2 2, t 5 3 1, t 5 4 0,
  t 6 0 3, t 6 1 2, t 6 2 1, t 6 3 0, t 7 0 2,
  t 7 1 1, t 7 2 0, t 8 0 1, t 8 1 0, t 9 0 0]

theorem facetTable_eq : facetTable = triples 9 := by
  decide +kernel

def facet (i : ℕ) : Triple := facetTable.getD i (t 0 0 0)

theorem facet_eq_getD_triples (i : ℕ) :
    facet i = (triples 9).getD i (t 0 0 0) := by
  rw [facet, facetTable_eq]

def width : ℕ → ℕ
  | 5 => 21
  | 6 => 28
  | 7 => 36
  | 8 => 45
  | _ => 0

def mask5 : Array ℕ := #[1, 3, 7, 15, 31, 62, 60, 56, 48, 32, 65, 195, 455, 975, 2014, 1980, 1848, 1584, 1056, 2113, 6339, 14791, 31694, 32668, 30520, 26160, 17440, 34881, 104643, 244166, 261004, 259864, 222768, 148512, 297025, 891074, 1030532, 1045256, 1009168, 672800, 1345600, 1939584, 2076928, 2056704, 1721344, 1345536, 1937408, 2039808, 1720320, 1343488, 1900544, 1703936, 1310720, 1572864, 1048576]

def mask6 : Array ℕ := #[1, 3, 7, 15, 30, 60, 120, 112, 96, 64, 129, 387, 903, 1934, 3868, 7736, 7280, 6240, 4160, 8321, 24963, 58246, 124684, 249368, 236592, 202848, 135232, 270465, 811394, 1893124, 4048392, 3902480, 3348512, 2232384, 4464768, 13394176, 31244800, 33129472, 28510208, 19009536, 38019072, 114049024, 131629056, 129040384, 86114304, 172228608, 247988224, 261095424, 220200960, 171966464, 243269632, 218103808, 167772160, 201326592, 134217728]

def mask7 : Array ℕ := #[1, 3, 7, 14, 28, 56, 112, 224, 192, 128, 257, 771, 1798, 3596, 7192, 14384, 28768, 24768, 16512, 33025, 99074, 230916, 461832, 923664, 1847328, 1597504, 1065088, 2130176, 6390272, 14877696, 29755392, 59510784, 51912704, 34619392, 69238784, 207683584, 482476032, 964952064, 856162304, 571473920, 1142947840, 3426746368, 7927234560, 7264534528, 4865392640, 9730785280, 29125246976, 32480690176, 22011707392, 44023414784, 62277025792, 55834574848, 42949672960, 51539607552, 34359738368]

def mask8 : Array ℕ := #[1, 3, 6, 12, 24, 48, 96, 192, 384, 256, 513, 1538, 3076, 6152, 12304, 24608, 49216, 98432, 65792, 131584, 394240, 788480, 1576960, 3153920, 6307840, 12615680, 8454144, 16908288, 50593792, 101187584, 202375168, 404750336, 809500672, 545259520, 1090519040, 3254779904, 6509559808, 13019119616, 26038239232, 17716740096, 35433480192, 105226698752, 210453397504, 420906795008, 292057776128, 584115552256, 1717986918400, 3435973836800, 2473901162496, 4947802324992, 14293651161088, 10995116277760, 21990232555520, 26388279066624, 17592186044416]

def facetMask : ℕ → ℕ → ℕ
  | 5, i => mask5.getD i 0
  | 6, i => mask6.getD i 0
  | 7, i => mask7.getD i 0
  | 8, i => mask8.getD i 0
  | _, _ => 0

theorem mask5_eq : mask5 = ((List.range 55).map (fun i => maskFrom (facet i) (triples 5))).toArray := by
  decide +kernel

theorem mask6_eq : mask6 = ((List.range 55).map (fun i => maskFrom (facet i) (triples 6))).toArray := by
  decide +kernel

theorem mask7_eq : mask7 = ((List.range 55).map (fun i => maskFrom (facet i) (triples 7))).toArray := by
  decide +kernel

theorem mask8_eq : mask8 = ((List.range 55).map (fun i => maskFrom (facet i) (triples 8))).toArray := by
  decide +kernel

theorem array_map_getD {α β : Type*} (l : List α) (f : α → β) (i : ℕ)
    (h : i < l.length) (default : β) :
    (l.map f).toArray.getD i default = f l[i] := by
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    List.getElem?_eq_getElem (by simpa using h)]
  simp

theorem array_map_range_getD {β : Type*} (n : ℕ) (f : ℕ → β) (i : ℕ)
    (h : i < n) (default : β) :
    ((List.range n).map f).toArray.getD i default = f i := by
  rw [array_map_getD (List.range n) f i (by simpa using h)]
  rw [List.getElem_range (by simpa using h)]

theorem facetMask_correct (q i : ℕ) (hq : 5 ≤ q) (hq' : q ≤ 8) (hi : i < 55) :
    facetMask q i = maskFrom (facet i) (triples q) := by
  interval_cases q
  · change mask5.getD i 0 = _
    rw [mask5_eq]
    simpa using (array_map_range_getD 55 (fun i => maskFrom (facet i) (triples 5)) i (by simpa using hi) 0)
  · change mask6.getD i 0 = _
    rw [mask6_eq]
    simpa using (array_map_range_getD 55 (fun i => maskFrom (facet i) (triples 6)) i (by simpa using hi) 0)
  · change mask7.getD i 0 = _
    rw [mask7_eq]
    simpa using (array_map_range_getD 55 (fun i => maskFrom (facet i) (triples 7)) i (by simpa using hi) 0)
  · change mask8.getD i 0 = _
    rw [mask8_eq]
    simpa using (array_map_range_getD 55 (fun i => maskFrom (facet i) (triples 8)) i (by simpa using hi) 0)

theorem width_correct (q : ℕ) (hq : 5 ≤ q) (hq' : q ≤ 8) :
    width q = (triples q).length := by
  interval_cases q <;> decide +kernel

theorem unionMasks_lt (F bs : List Triple) : unionMasks F bs < 2 ^ bs.length := by
  induction bs generalizing F with
  | nil => simp [unionMasks_nil]
  | cons b bs ih =>
      rw [unionMasks_cons]
      have h := ih F
      cases hbit : F.any (fun a => b.leq a) <;>
        simp [Nat.bit, pow_succ, hbit] at * <;> omega

def fastPopcount (n : ℕ) : ℕ := (Nat.bits n).count true

theorem fastPopcount_eq_popcount (w n : ℕ) (h : n < 2 ^ w) :
    fastPopcount n = popcount w n := by
  induction w generalizing n with
  | zero =>
      have hn : n = 0 := by simp at h; omega
      subst n
      rfl
  | succ w ih =>
      by_cases hn : n = 0
      · subst n
        simp [fastPopcount, popcount]
      · let b := n.bodd
        let m := n.div2
        have hbit : n = Nat.bit b m := (Nat.bit_bodd_div2 n).symm
        have hb : m = 0 → b = true := by
          apply Nat.bit_ne_zero_iff.mp
          rw [← hbit]
          exact hn
        have hbits : n.bits = b :: m.bits := by
          rw [hbit, Nat.bits_append_bit m b hb]
        have hm : m < 2 ^ w := by
          change n / 2 < 2 ^ w
          rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
          simpa [pow_succ, Nat.mul_comm] using h
        calc
          fastPopcount n = b.toNat + fastPopcount m := by
            unfold fastPopcount
            rw [hbits, List.count_cons]
            cases hb : b <;> simp [add_comm]
          _ = b.toNat + popcount w m := by rw [ih m hm]
          _ = popcount (w+1) n := by rw [hbit, popcount_bit]

def fastProfile4 (a b c d q : ℕ) : ℕ :=
  fastPopcount (facetMask q a ||| facetMask q b ||| facetMask q c ||| facetMask q d)

theorem fastProfile4_eq (a b c d q : ℕ) (hq : 5 ≤ q) (hq' : q ≤ 8)
    (ha : a < 55) (hb : b < 55) (hc : c < 55) (hd : d < 55) :
    fastProfile4 a b c d q = quartetProfile (facet a) (facet b) (facet c) (facet d) q := by
  have hbound : facetMask q a ||| facetMask q b ||| facetMask q c ||| facetMask q d <
      2 ^ width q := by
    simpa only [unionMasks, Nat.or_zero, Nat.lor_assoc, width_correct q hq hq',
      facetMask_correct q a hq hq' ha, facetMask_correct q b hq hq' hb,
      facetMask_correct q c hq hq' hc, facetMask_correct q d hq hq' hd] using
      (unionMasks_lt [facet a, facet b, facet c, facet d] (triples q))
  simp only [fastProfile4, quartetProfile, listProfile, unionMasks]
  rw [fastPopcount_eq_popcount _ _ hbound]
  rw [width_correct q hq hq', facetMask_correct q a hq hq' ha,
    facetMask_correct q b hq hq' hb, facetMask_correct q c hq hq' hc,
    facetMask_correct q d hq hq' hd]
  simp only [Nat.or_zero, Nat.lor_assoc]

end KiwiLean.S0410
