module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import KiwiLean.AuditA3MassLaws
public import KiwiLean.AuditA3Basic

import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The exceptional binary mass comparison. -/

@[expose] public section
namespace KiwiLean.AuditA3

private instance primeTwoFact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private abbrev vf₂ (n : ℕ) : ℕ := padicValNat 2 n.factorial
private abbrev κ₂ (d : ℕ) : ℕ := vf₂ (d-1)
private abbrev sd₂ (n : ℕ) : ℕ := (Nat.digits 2 n).sum

private theorem vf₂_eq (n : ℕ) : vf₂ n = n - sd₂ n := by
  simpa using sub_one_mul_padicValNat_factorial (p := 2) n

private theorem vf₂_add_digits (n : ℕ) : vf₂ n + sd₂ n = n := by
  rw [vf₂_eq, Nat.sub_add_cancel (Nat.digit_sum_le _ _)]

private theorem vf₂_mono : Monotone vf₂ := by
  intro a b hab
  obtain ⟨c,hc⟩ := Nat.factorial_dvd_factorial hab
  have hc0 : c ≠ 0 := by
    intro hc0
    simp [hc0] at hc
    exact Nat.factorial_ne_zero b hc
  have h := padicValNat.mul (p := 2) (Nat.factorial_ne_zero a) hc0
  rw [← hc] at h
  change vf₂ b = vf₂ a + padicValNat 2 c at h
  omega

private theorem vf₂_double (a : ℕ) : vf₂ (2*a) = a + vf₂ a := by
  rw [Nat.add_comm]
  exact padicValNat_factorial_mul (p := 2) a

private theorem binary_digit_sum_pos {a : ℕ} (ha : a ≠ 0) : 0 < sd₂ a := by
  have h := padicValNat_factorial_lt_of_ne_zero 2 ha
  have h' := vf₂_add_digits a
  change vf₂ a < a at h
  omega

private theorem binary_digit_sum_le_length (n : ℕ) :
    sd₂ n ≤ (Nat.digits 2 n).length := by
  have hl : ∀ x ∈ Nat.digits 2 n, x ≤ 1 :=
    fun x hx => Nat.le_of_lt_succ (Nat.digits_lt_base (by decide) hx)
  change (Nat.digits 2 n).sum ≤ _
  generalize Nat.digits 2 n = L at hl ⊢
  induction L with
  | nil => rfl
  | cons a L ih =>
    have ha := hl a List.mem_cons_self
    have htail := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    simpa only [List.sum_cons,List.length_cons,Nat.succ_eq_add_one,Nat.add_comm] using
      Nat.add_le_add ha htail

private theorem binary_six_mul_log_bound (q : ℕ) (hq : 64 ≤ q) :
    6 * (Nat.log 2 q + 3) ≤ q := by
  have hexp : ∀ u, 6 ≤ u → 6*(u+3) ≤ 2^u := by
    intro u hu
    induction u,hu using Nat.le_induction with
    | base => decide
    | succ u hu ih =>
      rw [pow_succ]
      omega
  apply (hexp _ (Nat.le_log_of_pow_le (by decide) (by simpa using hq))).trans
  exact Nat.pow_log_le_self _ (by omega)

private theorem large_binary_digit_sum {q e : ℕ} (hq : 64 ≤ q) (he : e < 2*q) :
    6*sd₂ (e+q-1) ≤ q := by
  have hq' := Nat.lt_pow_succ_log_self (by decide : 1 < 2) q
  have hpow : e+q-1 < 2^(Nat.log 2 q+3) := by
    rw [show Nat.log 2 q + 3 = (Nat.log 2 q).succ + 2 by omega, pow_add]
    norm_num
    omega
  have hdig := (Nat.digits_length_le_iff (by decide : 1 < 2) (e+q-1)).mpr hpow
  exact (Nat.mul_le_mul_left _ ((binary_digit_sum_le_length _).trans hdig)).trans
    (binary_six_mul_log_bound q hq)

private theorem binary_q_le_k {q e k : ℕ} (hq : q < e) (hk : κ₂ (e+q) ≤ k) : q ≤ k := by
  have h := vf₂_mono (show 2*q ≤ e+q-1 by omega)
  rw [vf₂_double] at h
  change vf₂ (e+q-1) ≤ k at hk
  omega

private theorem binary_r_le {q e k : ℕ}
    (he : e < 2*q) (hk : k+q < κ₂ e+e) : k-q ≤ κ₂ q+q := by
  have h := vf₂_mono (show e-1 ≤ 2*(q-1) by omega)
  rw [vf₂_double] at h
  change k + q < vf₂ (e-1) + e at hk
  change _ ≤ vf₂ (q-1) + q
  omega

private def binaryGood (q e k : ℕ) : Prop :=
  let b := 2*q-e
  let r := k-q
  let L := (3*q+1)/2
  κ₂ q ≤ r-b ∧ r ≤ κ₂ q+q ∧ κ₂ L < r-b

private theorem large_binary_good {q e k : ℕ} (hq : 64 ≤ q) (he : q < e)
    (he' : e < 2*q) (hlo : κ₂ (e+q) ≤ k) (hhi : k+q < κ₂ e+e) :
    binaryGood q e k := by
  let b := 2*q-e
  let L := (3*q+1)/2
  have hb : 0 < b := by dsimp [b]; omega
  have hbk : b < sd₂ (e+q-1) - sd₂ (e-1) := by
    have h1 := vf₂_add_digits (e+q-1)
    have h2 := vf₂_add_digits (e-1)
    change vf₂ (e+q-1) ≤ k at hlo
    change k+q < vf₂ (e-1)+e at hhi
    dsimp [b]
    omega
  have hpos := binary_digit_sum_pos (a := e-1) (by omega)
  have hS := large_binary_digit_sum hq he'
  have hbase := vf₂_add_digits (e+q-1)
  have hlarge : L ≤ k-q-b := by
    change vf₂ (e+q-1) ≤ k at hlo
    dsimp [b,L] at *
    omega
  have hvq := padicValNat_factorial_le 2 (q-1)
  have hvL := padicValNat_factorial_le 2 (L-1)
  have hsmall : q ≤ L := by dsimp [L]; omega
  refine ⟨?_, binary_r_le he' hhi, ?_⟩
  · exact (hvq.trans (by omega : q-1 ≤ L)).trans hlarge
  · exact (hvL.trans_lt (by omega : L-1 < L)).trans_le hlarge

private def binaryException (q e k : ℕ) : Prop :=
  (q=3 ∧ e=5 ∧ k=4) ∨ (q=5 ∧ e=9 ∧ k=10) ∨
    (q=11 ∧ e=21 ∧ k=26) ∨ (q=11 ∧ e=21 ∧ k=27)

private def κ₂Fast (a : ℕ) : ℕ := a-1-sd₂ (a-1)

private theorem κ₂Fast_eq (a : ℕ) : κ₂Fast a = κ₂ a := (vf₂_eq (a-1)).symm

private def binaryGoodFast (q e k : ℕ) : Prop :=
  let b := 2*q-e
  let r := k-q
  let L := (3*q+1)/2
  κ₂Fast q ≤ r-b ∧ r ≤ κ₂Fast q+q ∧ κ₂Fast L < r-b

private instance (q e k : ℕ) : Decidable (binaryGoodFast q e k) := by
  unfold binaryGoodFast
  infer_instance

private instance (q e k : ℕ) : Decidable (binaryException q e k) := by
  unfold binaryException
  infer_instance

private def smallCheck (q : ℕ) : Bool :=
  (List.range' (q+1) (q-1)).all fun e =>
    let lo := κ₂Fast (e+q)
    let hi := κ₂Fast e + e-q
    (List.range' lo (hi-lo)).all fun k => decide (binaryGoodFast q e k ∨ binaryException q e k)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem smallCheck_all : (List.range 64).all smallCheck = true := by decide +kernel

private theorem small_binary_good_or_exception {q e k : ℕ} (hq : q < 64)
    (he : q < e) (he' : e < 2*q) (hlo : κ₂ (e+q) ≤ k) (hhi : k+q < κ₂ e+e) :
    binaryGood q e k ∨ binaryException q e k := by
  have hqcheck := List.all_eq_true.mp smallCheck_all q (List.mem_range.mpr hq)
  unfold smallCheck at hqcheck
  have hecheck := List.all_eq_true.mp hqcheck e (List.mem_range'_1.mpr (by omega))
  obtain h := List.all_eq_true.mp hecheck k (List.mem_range'_1.mpr (by
    simp only [κ₂Fast_eq]
    omega))
  exact (of_decide_eq_true h).imp_left (by
    intro H
    simpa only [binaryGoodFast, binaryGood, κ₂Fast_eq] using H)

/-- Candidate root counts modulo `2^t`. The recurrence at every entry
is checked independently below. Row zero supplies the empty residue class. -/
private def binaryCountTable : List (List ℕ) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [1, 2, 2, 4, 4, 8, 8, 16, 16, 32, 32, 64, 64, 128, 128, 256, 256, 512, 512, 1024, 1024, 2048, 2048, 4096, 4096, 8192, 8192, 16384, 16384, 32768, 32768, 65536, 65536, 131072, 131072, 262144, 262144, 524288, 524288, 1048576, 1048576, 2097152, 2097152, 4194304, 4194304, 8388608, 8388608, 16777216, 16777216],
  [1, 2, 3, 5, 8, 12, 20, 32, 48, 80, 128, 192, 320, 512, 768, 1280, 2048, 3072, 5120, 8192, 12288, 20480, 32768, 49152, 81920, 131072, 196608, 327680, 524288, 786432, 1310720, 2097152, 3145728, 5242880, 8388608, 12582912, 20971520, 33554432, 50331648, 83886080, 134217728, 201326592, 335544320, 536870912, 805306368, 1342177280, 2147483648, 3221225472, 5368709120],
  [1, 2, 4, 8, 9, 16, 32, 64, 72, 128, 256, 512, 576, 1024, 2048, 4096, 4608, 8192, 16384, 32768, 36864, 65536, 131072, 262144, 294912, 524288, 1048576, 2097152, 2359296, 4194304, 8388608, 16777216, 18874368, 33554432, 67108864, 134217728, 150994944, 268435456, 536870912, 1073741824, 1207959552, 2147483648, 4294967296, 8589934592, 9663676416, 17179869184, 34359738368, 68719476736, 77309411328],
  [1, 2, 4, 8, 12, 20, 33, 65, 128, 192, 320, 528, 1040, 2048, 3072, 5120, 8448, 16640, 32768, 49152, 81920, 135168, 266240, 524288, 786432, 1310720, 2162688, 4259840, 8388608, 12582912, 20971520, 34603008, 68157440, 134217728, 201326592, 335544320, 553648128, 1090519040, 2147483648, 3221225472, 5368709120, 8858370048, 17448304640, 34359738368, 51539607552, 85899345920, 141733920768, 279172874240, 549755813888],
  [1, 2, 4, 8, 16, 24, 40, 80, 129, 256, 512, 768, 1280, 2560, 4128, 8192, 16384, 24576, 40960, 81920, 132096, 262144, 524288, 786432, 1310720, 2621440, 4227072, 8388608, 16777216, 25165824, 41943040, 83886080, 135266304, 268435456, 536870912, 805306368, 1342177280, 2684354560, 4328521728, 8589934592, 17179869184, 25769803776, 42949672960, 85899345920, 138512695296, 274877906944, 549755813888, 824633720832, 1374389534720],
  [1, 2, 4, 8, 16, 28, 52, 96, 144, 257, 513, 1024, 1792, 3328, 6144, 9216, 16448, 32832, 65536, 114688, 212992, 393216, 589824, 1052672, 2101248, 4194304, 7340032, 13631488, 25165824, 37748736, 67371008, 134479872, 268435456, 469762048, 872415232, 1610612736, 2415919104, 4311744512, 8606711808, 17179869184, 30064771072, 55834574848, 103079215104, 154618822656, 275951648768, 550829555712, 1099511627776, 1924145348608, 3573412790272],
  [1, 2, 4, 8, 16, 32, 64, 128, 176, 288, 544, 1025, 2048, 4096, 8192, 16384, 22528, 36864, 69632, 131200, 262144, 524288, 1048576, 2097152, 2883584, 4718592, 8912896, 16793600, 33554432, 67108864, 134217728, 268435456, 369098752, 603979776, 1140850688, 2149580800, 4294967296, 8589934592, 17179869184, 34359738368, 47244640256, 77309411328, 146028888064, 275146342400, 549755813888, 1099511627776, 2199023255552, 4398046511104, 6047313952768],
  [1, 2, 4, 8, 16, 32, 64, 128, 200, 336, 640, 1088, 2049, 4097, 8193, 16385, 32768, 51200, 86016, 163840, 278528, 524544, 1048832, 2097408, 4194560, 8388608, 13107200, 22020096, 41943040, 71303168, 134283264, 268500992, 536936448, 1073807360, 2147483648, 3355443200, 5637144576, 10737418240, 18253611008, 34376515584, 68736253952, 137455730688, 274894684160, 549755813888, 858993459200, 1443109011456, 2748779069440, 4672924418048, 8800387989504],
  [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 1280, 2112, 4224, 8320, 16640, 32769, 65536, 131072, 196608, 393216, 655360, 1081344, 2162688, 4259840, 8519680, 16777728, 33554432, 67108864, 100663296, 201326592, 335544320, 553648128, 1107296256, 2181038080, 4362076160, 8590196736, 17179869184, 34359738368, 51539607552, 103079215104, 171798691840, 283467841536, 566935683072, 1116691496960, 2233382993920, 4398180728832, 8796093022208, 17592186044416],
  [1, 2, 4, 8, 16, 32, 64, 128, 256, 448, 832, 1536, 2368, 4608, 8960, 17664, 33024, 65537, 131073, 262144, 458752, 851968, 1572864, 2424832, 4718592, 9175040, 18087936, 33816576, 67109888, 134218752, 268435456, 469762048, 872415232, 1610612736, 2483027968, 4831838208, 9395240960, 18522046464, 34628173824, 68720525312, 137440002048, 274877906944, 481036337152, 893353197568, 1649267441664, 2542620639232, 4947802324992, 9620726743040, 18966575579136]
]

private def tableMass (d t : ℕ) : ℚ :=
  ((binaryCountTable.getD d []).getD t 0 : ℚ)/(2:ℚ)^t

private def tablePart (a t : ℕ) : ℚ := if a = 0 then 0 else tableMass a (t-a)

private def tableCandidate (d t a : ℕ) : ℚ := tablePart a t + tablePart (d-a) t

private theorem table_zero : ∀ d : Fin 12, 0 < d.val → tableMass d.val 0 = 1 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem table_upper :
    ∀ (d : Fin 12) (t : Fin 49) (a : Fin 12), 0 < d.val → 0 < t.val → a.val ≤ d.val →
      tableCandidate d.val t.val a.val ≤ 2 * tableMass d.val t.val := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem table_attained :
    ∀ (d : Fin 12) (t : Fin 49), 0 < d.val → 0 < t.val →
      ∃ a : Fin 12, a.val ≤ d.val ∧ tableCandidate d.val t.val a.val = 2 * tableMass d.val t.val := by
  decide +kernel

private theorem mass_eq_table {m : ℕ → ℕ → ℚ} (H : MassLaws 2 m (vpFact 2))
    {d t : ℕ} (hd : 0 < d) (hd12 : d < 12) (ht49 : t < 49) : m d t = tableMass d t := by
  induction t using Nat.strong_induction_on generalizing d with
  | h t ih =>
    by_cases ht : t = 0
    · subst t
      rw [(H.saturation hd 0).mpr (Nat.zero_le _), table_zero ⟨d,hd12⟩ hd]
    have htpos : 0 < t := Nat.pos_of_ne_zero ht
    have step {a : ℕ} (ha : 0 < a) (had : a ≤ d) : m a (t-a) = tableMass a (t-a) :=
      ih (t-a) (by omega) ha (by omega) (by omega)
    have hsingle : splitScore m t [d] = tableCandidate d t 0 := by
      simp [splitScore,tableCandidate,tablePart,hd.ne', step hd le_rfl]
    have hpair {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hs : a+b=d) :
        splitScore m t [a,b] = tableCandidate d t a := by
      have hba : d-a=b := by omega
      simp [splitScore, tableCandidate, tablePart, ha.ne', hb.ne', hba,
        step ha (by omega), step hb (by omega)]
    apply le_antisymm
    · calc
        m d t ≤ (2 * tableMass d t) / (2:ℚ) := by
          apply H.recUpper hd htpos
          intro parts hparts
          obtain ⟨hsize,hpos,hsum⟩ := hparts
          rcases parts with _ | ⟨a,parts⟩
          · simp at hsum
            omega
          rcases parts with _ | ⟨b,parts⟩
          · have he : a = d := by simpa using hsum
            subst a
            rw [hsingle]
            exact table_upper ⟨d,hd12⟩ ⟨t,ht49⟩ 0 hd htpos (Nat.zero_le _)
          cases parts with
          | nil =>
            have ha := hpos a List.mem_cons_self
            have hb := hpos b (List.mem_cons_of_mem _ List.mem_cons_self)
            have hab : a+b=d := by simpa using hsum
            have had : a ≤ d := by omega
            rw [hpair ha hb hab]
            exact table_upper ⟨d,hd12⟩ ⟨t,ht49⟩ ⟨a,had.trans_lt hd12⟩ hd htpos had
          | cons a' rest =>
            simp only [List.length_cons] at hsize
            omega
        _ = tableMass d t := by ring
    · obtain ⟨a,had,haEq⟩ := table_attained ⟨d,hd12⟩ ⟨t,ht49⟩ hd htpos
      change a.val ≤ d at had
      change tableCandidate d t a.val = 2 * tableMass d t at haEq
      have onePart : Split 2 d [d] := by
        simp [Split, hd]
      by_cases hzero : a.val = 0
      · rw [hzero, ← hsingle] at haEq
        have hx := H.recLower hd htpos onePart
        rw [haEq] at hx
        linarith
      by_cases heq : a.val = d
      · have hh : tableCandidate d t a.val = tableCandidate d t 0 := by
          simp [heq,tableCandidate,tablePart,hd.ne']
        rw [hh, ← hsingle] at haEq
        have hx := H.recLower hd htpos onePart
        rw [haEq] at hx
        linarith
      have ha : 0 < a.val := Nat.pos_of_ne_zero hzero
      have hb : 0 < d-a.val := by omega
      have hs : a.val+(d-a.val)=d := Nat.add_sub_of_le had
      have twoPart : Split 2 d [a.val,d-a.val] := by
        refine ⟨by simp,?_,by simpa using hs⟩
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl <;> assumption
      rw [← hpair ha hb hs] at haEq
      have hr := H.recLower hd htpos twoPart
      rw [haEq] at hr
      linarith

private theorem exception_mass_bound {m : ℕ → ℕ → ℚ} (H : MassLaws 2 m (vpFact 2))
    {q e k : ℕ} (h : binaryException q e k) :
    m q (k+e) ≤ (q : ℚ)/((e : ℚ)+q) * m q k := by
  have hd : 0 < q := by rcases h with ⟨rfl,-,-⟩|⟨rfl,-,-⟩|⟨rfl,-,-⟩|⟨rfl,-,-⟩ <;> decide
  have hq : q < 12 := by rcases h with ⟨rfl,-,-⟩|⟨rfl,-,-⟩|⟨rfl,-,-⟩|⟨rfl,-,-⟩ <;> decide
  have ht : k+e < 49 := by
    rcases h with ⟨-,rfl,rfl⟩|⟨-,rfl,rfl⟩|⟨-,rfl,rfl⟩|⟨-,rfl,rfl⟩ <;> decide
  rw [mass_eq_table H hd hq ht, mass_eq_table H hd hq (by omega : k < 49)]
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel

private theorem good_mass_bound {m : ℕ → ℕ → ℚ} (H : MassLaws 2 m (vpFact 2))
    {q e k : ℕ} (hq : 0 < q) (he : e < 2*q) (hk : q ≤ k)
    (hperiod : EventualPeriod 2 m (vpFact 2) q) (h : binaryGood q e k) :
    m q (k+e) ≤ (q : ℚ)/((e : ℚ)+q) * m q k := by
  let b := 2*q-e
  let r := k-q
  let L := (3*q+1)/2
  obtain ⟨hlo,hhi,hblock⟩ := h
  change κ₂ q ≤ r-b at hlo
  change r ≤ κ₂ q+q at hhi
  change κ₂ L < r-b at hblock
  have hb : 0 < r-b := Nat.zero_lt_of_lt hblock
  have hL : 0 < L := by dsimp [L]; omega
  have hm := H.block hq hL (show vpFact 2 (L-1) < r-b from hblock)
  have hqL : (3:ℚ)*q ≤ 2*(L:ℚ) := by exact_mod_cast (show 3*q ≤ 2*L by dsimp [L]; omega)
  have htwo : (q : ℚ)/L ≤ 2/3 := by
    apply (div_le_iff₀ (by exact_mod_cast hL)).mpr
    linarith
  have hrounds : m q (k+e) = m q (r-b)/8 := by
    have h₁ := hperiod (r-b) hlo
    have h₂ := hperiod (r-b+q) (hlo.trans (Nat.le_add_right _ _))
    have h₃ := hperiod (r-b+q+q) ((hlo.trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _))
    rw [show k+e = r-b+q+q+q by dsimp [r,b] at *; omega, h₃,h₂,h₁]
    ring
  have hbase : m q (κ₂ q+q) = 1/2 := by
    rw [hperiod (κ₂ q) le_rfl, (H.saturation hq _).mpr (vf₂_mono (Nat.sub_le _ _))]
    norm_num
  have hbelow : (1:ℚ)/2 ≤ m q r := hbase ▸ (H.antitone hq) hhi
  have hfirst : (1:ℚ)/4 ≤ m q k := by
    have hr : vpFact 2 (q-1) ≤ r := hlo.trans (Nat.sub_le _ _)
    rw [show k = r+q by dsimp [r]; omega, hperiod r hr]
    linarith
  have hden : (0:ℚ) < (e:ℚ)+q := by positivity
  have hthird : (1:ℚ)/3 ≤ (q:ℚ)/((e:ℚ)+q) := by
    apply (le_div_iff₀ hden).mpr
    have heR : (e:ℚ) < 2*(q:ℚ) := by exact_mod_cast he
    linarith
  calc
    m q (k+e) ≤ (1:ℚ)/12 := by rw [hrounds]; linarith [hm.trans htwo]
    _ = ((1:ℚ)/3)*(1/4) := by norm_num
    _ ≤ (q:ℚ)/((e:ℚ)+q)*m q k := mul_le_mul hthird hfirst (by norm_num) (by positivity)

/-- The entire exceptional binary comparison, including all finite residual cases. -/
theorem binaryBridge_of_laws {m : ℕ → ℕ → ℚ} (H : MassLaws 2 m (vpFact 2)) :
    BinaryBridge m (vpFact 2) := by
  intro q e k hq hqe he hlo hhi hp
  have hk := binary_q_le_k hqe hlo
  by_cases h : 64 ≤ q
  · exact good_mass_bound H hq he hk hp (large_binary_good h hqe he hlo hhi)
  · rcases small_binary_good_or_exception (by omega) hqe he hlo hhi with hg | hexc
    · exact good_mass_bound H hq he hk hp hg
    · exact exception_mass_bound H hexc

#print axioms binaryBridge_of_laws

end KiwiLean.AuditA3
