import KiwiLean.Wave13_4.Walks

/-! A unique bit-block representation for the accepted walks. -/

namespace KiwiLean.Wave13_4
open PopState

def downLetters : List Bool → List PopLetter := List.map fun b => if b then .d1 else .d0
def upLetters : List Bool → List PopLetter := List.map fun b => if b then .u1 else .u0
def markCount (bs : List Bool) : ℕ := bs.countP id

structure PopBlock where
  downs : List Bool
  ups : List Bool
  repeats : ℕ
  deriving DecidableEq

def PopBlock.Valid (k : ℕ) (b : PopBlock) : Prop :=
  b.downs ≠ [] ∧ markCount b.downs = markCount b.ups ∧
    markCount b.downs < k ∧ (b.repeats ≠ 0 → 0 < markCount b.downs)

def PopBlock.word (b : PopBlock) : List PopLetter :=
  downLetters b.downs ++ .first :: (upLetters b.ups ++ List.replicate b.repeats .repeatMax)

def PopBlock.width (b : PopBlock) : ℕ := 1 + b.ups.length + b.repeats

theorem markCount_cons (x : Bool) (xs : List Bool) :
    markCount (x :: xs) = (if x then 1 else 0) + markCount xs := by
  cases x <;> simp [markCount, Nat.add_comm]

theorem walk_downLetters (h : ℕ) (bs : List Bool) :
    walkHeight h (downLetters bs) =
      if bs.length ≤ h then some (h - bs.length) else none := by
  induction bs generalizing h with
  | nil => simp [downLetters,walkHeight]
  | cons b bs ih =>
    unfold downLetters at ih
    cases b <;> cases h <;> simp [downLetters,walkHeight,isUp,ih]

theorem walk_upLetters (h : ℕ) (bs : List Bool) :
    walkHeight h (upLetters bs) = some (h + bs.length) := by
  induction bs generalizing h with
  | nil => simp [upLetters,walkHeight]
  | cons b bs ih =>
    unfold upLetters at ih
    cases b <;> simp [walkHeight,upLetters,isUp,ih] <;> omega

theorem walk_repeats (h r : ℕ) :
    walkHeight h (List.replicate r .repeatMax) = some (h + r) := by
  induction r generalizing h with
  | zero => simp [walkHeight]
  | succ r ih => simp [List.replicate_succ,walkHeight,isUp,ih,Nat.add_assoc,Nat.add_left_comm]; omega

theorem PopBlock.walk (b : PopBlock) (h : ℕ) :
    walkHeight h b.word =
      if b.downs.length ≤ h then some (h - b.downs.length + b.width) else none := by
  rw [PopBlock.word, walkHeight_append, walk_downLetters]
  split <;> simp [walkHeight, walkHeight_append, walk_upLetters, walk_repeats,
    PopBlock.width, isUp, Nat.add_assoc]

theorem PopBlock.degree (b : PopBlock) : upCount b.word = b.width := by
  have H := walk_length_identity b.word (by
    rw [b.walk,ite_eq_left (le_refl _),Nat.sub_self,zero_add] :
      walkHeight b.downs.length b.word = some b.width)
  rw [show b.word.length = b.downs.length + b.width by
    simp [PopBlock.word,PopBlock.width,downLetters,upLetters,Nat.add_assoc,Nat.add_left_comm] ; omega] at H
  omega

end KiwiLean.Wave13_4

namespace KiwiLean.Wave13_4
open PopState

def upPhase (k : ℕ) (positive : Bool) (n : ℕ) (hn : n < k) : PopState k :=
  if h : n = 0 then if positive then paidPositive else paidZero
  else debt ⟨n-1,by omega⟩

theorem upPhase_accepts {k : ℕ} (p : Bool) (n : ℕ) (hn : n < k) :
    accepts (upPhase k p n hn) = decide (n = 0) := by
  by_cases h : n = 0 <;> cases p <;> simp [upPhase,h,accepts,paidPositive,paidZero,debt]

theorem run_downLetters_from_down {k : ℕ} (i : Fin k) (bs : List Bool)
    (h : i.val + markCount bs < k) :
    popRun (down i) (downLetters bs) = some (down ⟨i.val + markCount bs,h⟩) := by
  induction bs generalizing i with
  | nil => simp [downLetters,popRun,markCount]
  | cons b bs ih =>
    revert h
    simp only [markCount_cons]
    intro h
    cases b
    · simp only [Bool.false_eq_true,ite_false,zero_add] at h ⊢
      simpa only [downLetters,List.map_cons,Bool.false_eq_true,ite_false,popRun,down,
        popStep,Option.bind_some] using ih i h
    · simp only [ite_true] at h ⊢
      have hn : i.val + 1 < k := by omega
      have H := ih ⟨i.val+1,hn⟩ (by change i.val + 1 + markCount bs < k; omega)
      simpa only [downLetters,List.map_cons,ite_true,popRun,down,popStep,Option.bind_some,
        beginDown,dite_eq_left hn,Nat.add_assoc] using H

theorem run_downLetters {k : ℕ} (s : Fin 4) (bs : List Bool) (hne : bs ≠ [])
    (h : markCount bs < k) :
    popRun (.inl s : PopState k) (downLetters bs) = some (down ⟨markCount bs,h⟩) := by
  cases bs with
  | nil => exact (hne rfl).elim
  | cons b bs =>
    revert h
    simp only [markCount_cons]
    intro h
    cases b
    · simp only [Bool.false_eq_true,ite_false] at h ⊢
      have h0 : 0 < k := by omega
      simpa only [downLetters,List.map_cons,Bool.false_eq_true,ite_false,popRun,
        popStep,beginDown,dite_eq_left h0,Option.bind_some] using
          run_downLetters_from_down (⟨0,h0⟩ : Fin k) bs h
    · simp only [ite_true] at h ⊢
      have h1 : 1 < k := by omega
      simpa only [downLetters,List.map_cons,ite_true,popRun,popStep,beginDown,
        dite_eq_left h1,Option.bind_some] using run_downLetters_from_down (⟨1,h1⟩ : Fin k) bs h

theorem popStep_first {k : ℕ} (a : Fin k) :
    popStep (down a) .first = some (upPhase k (decide (a.val ≠ 0)) a.val a.isLt) := by
  by_cases h : a.val = 0 <;> simp [popStep,down,upPhase,h]

theorem upPhase_zeroStep {k : ℕ} (p : Bool) (n : ℕ) (hn : n < k) :
    popStep (upPhase k p n hn) .u0 = some (upPhase k p n hn) := by
  by_cases h : n = 0 <;> cases p <;> simp [upPhase,h,popStep,paidPositive,paidZero,debt]

theorem upPhase_oneStep {k : ℕ} (n : ℕ) (hn : n < k) (h : 0 < n) :
    popStep (upPhase k true n hn) .u1 = some (upPhase k true (n-1) (by omega)) := by
  have hn0 : n ≠ 0 := by omega
  by_cases hf : n-1 = 0
  · simp [upPhase,hn0,hf,debt,popStep]
  · simp [upPhase,hn0,hf,debt,popStep]

theorem run_upLetters {k : ℕ} (n : ℕ) (hn : n < k) (p : Bool)
    (hp : n ≠ 0 → p = true) (bs : List Bool) (h : markCount bs ≤ n) :
    popRun (upPhase k p n hn) (upLetters bs) =
      some (upPhase k p (n-markCount bs) (by omega)) := by
  induction bs generalizing n with
  | nil => simp [upLetters,popRun,markCount]
  | cons b bs ih =>
    revert h
    simp only [markCount_cons]
    intro h
    cases b
    · simp only [Bool.false_eq_true,ite_false,zero_add] at h ⊢
      simpa only [upLetters,List.map_cons,Bool.false_eq_true,ite_false,popRun,
        upPhase_zeroStep,Option.bind_some] using ih n hn hp h
    · simp only [ite_true] at h ⊢
      have h0 : 0 < n := by omega
      have H : p = true := hp (by omega)
      subst p
      have hh := ih (n-1) (by omega) (fun _ => rfl) (by omega)
      simp only [show n - (1 + markCount bs) = n - 1 - markCount bs by omega]
      simpa only [upLetters,List.map_cons,ite_true,popRun, upPhase_oneStep n hn h0,
        Option.bind_some] using hh

theorem run_repeat_from_fold {k : ℕ} (r : ℕ) :
    popRun (foldRun : PopState k) (List.replicate r .repeatMax) = some foldRun := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [List.replicate_succ,popRun]
    have H : popStep (foldRun : PopState k) .repeatMax = some foldRun := rfl
    simpa only [H,Option.bind_some] using ih

theorem run_repeat_from_paid {k : ℕ} (r : ℕ) :
    popRun (paidPositive : PopState k) (List.replicate (r+1) .repeatMax) = some foldRun := by
  rw [List.replicate_succ,popRun]
  have H : popStep (paidPositive : PopState k) .repeatMax = some foldRun := rfl
  simpa only [H,Option.bind_some] using run_repeat_from_fold (k:=k) r

theorem PopBlock.run {k : ℕ} {b : PopBlock} (h : b.Valid k) (s : Fin 4) :
    ∃ t : Fin 4, popRun (.inl s : PopState k) b.word = some (.inl t) := by
  obtain ⟨hne,he,hk,hr⟩ := h
  rw [PopBlock.word,popRun_append,run_downLetters s _ hne hk]
  simp only [Option.bind_some,popRun,popStep_first]
  rw [popRun_append]
  rw [run_upLetters (markCount b.downs) hk (decide (markCount b.downs ≠ 0))
    (fun h => decide_eq_true h) _ he.ge]
  simp only [Option.bind_some,← he,Nat.sub_self]
  cases hR : b.repeats with
  | zero =>
    by_cases hZ : markCount b.downs = 0
    · exact ⟨1,by simp [upPhase,hZ,popRun,paidZero]⟩
    · exact ⟨2,by simp [upPhase,hZ,popRun,paidPositive]⟩
  | succ r =>
    have hZ : markCount b.downs ≠ 0 := Nat.ne_of_gt (hr (by omega))
    exact ⟨3,by simpa [upPhase,hZ,foldRun] using
      run_repeat_from_paid (k:=k) r⟩

end KiwiLean.Wave13_4

namespace KiwiLean.Wave13_4
open PopState

def AcceptFrom {k : ℕ} (s : PopState k) (w : List PopLetter) : Prop :=
  (popRun s w).any accepts = true

theorem acceptFrom_cons {k : ℕ} {s : PopState k} {a : PopLetter} {w : List PopLetter} :
    AcceptFrom s (a :: w) ↔ ∃ t, popStep s a = some t ∧ AcceptFrom t w := by
  cases h : popStep s a with
  | none => simp [AcceptFrom,popRun,h]
  | some t => simp [AcceptFrom,popRun,h]

theorem acceptFrom_step {k : ℕ} {s t : PopState k} {a : PopLetter} {w : List PopLetter}
    (h : popStep s a = some t) : AcceptFrom s (a :: w) ↔ AcceptFrom t w := by
  simp [acceptFrom_cons,h]

theorem scan_down {k : ℕ} (w : List PopLetter) (i : Fin k)
    (h : AcceptFrom (down i) w) :
    ∃ ds rest, w = downLetters ds ++ .first :: rest ∧
      ∃ bound : i.val + markCount ds < k,
        AcceptFrom (upPhase k (decide (i.val + markCount ds ≠ 0)) (i.val + markCount ds) bound) rest := by
  induction w generalizing i with
  | nil => simp [AcceptFrom,popRun,down,accepts] at h
  | cons a w ih =>
    cases a with
    | first =>
      exact ⟨[],w,rfl,i.isLt,by
        simpa [markCount] using (acceptFrom_step (popStep_first i)).mp h⟩
    | d0 =>
      obtain ⟨ds,r,hw,hb,hr⟩ := ih i ((acceptFrom_step rfl).mp h)
      refine ⟨false :: ds,r,?_,by simpa [markCount_cons] using hb,?_⟩
      · simp [downLetters,hw]
      · simpa [markCount_cons] using hr
    | d1 =>
      obtain ⟨j,hj,hW⟩ := acceptFrom_cons.mp h
      by_cases hl : i.val+1 < k
      · simp only [down,popStep,beginDown,dite_eq_left hl,Option.some.injEq] at hj
        subst j
        obtain ⟨ds,r,hw,hb,hr⟩ := ih ⟨i.val+1,hl⟩ hW
        refine ⟨true :: ds,r,?_,by simpa [markCount_cons,Nat.add_assoc] using hb,?_⟩
        · simp [downLetters,hw]
        · simpa [markCount_cons,Nat.add_assoc] using hr
      · simp [down,popStep,beginDown,hl] at hj
    | u0 | u1 | repeatMax => simp [acceptFrom_cons,down,popStep] at h

def IsOrdinaryUp : PopLetter → Prop
  | .u0 | .u1 => True
  | _ => False

theorem scan_up {k : ℕ} (w : List PopLetter) (p : Bool) (n : ℕ) (hn : n < k)
    (hp : n ≠ 0 → p = true)
    (h : AcceptFrom (upPhase k p n hn) w) :
    ∃ bs rest, w = upLetters bs ++ rest ∧ markCount bs = n ∧
      (∀ a xs, rest = a :: xs → ¬ IsOrdinaryUp a) ∧
      AcceptFrom (upPhase k p 0 (by omega)) rest := by
  induction w generalizing n with
  | nil =>
    have h0 : n = 0 := by
      simpa [AcceptFrom,popRun,upPhase_accepts] using h
    subst n
    exact ⟨[],[],rfl,rfl,by simp,h⟩
  | cons a w ih =>
    cases a with
    | u0 =>
      obtain ⟨bs,r,hw,hm,hF,hr⟩ := ih n hn hp ((acceptFrom_step (upPhase_zeroStep p n hn)).mp h)
      exact ⟨false :: bs,r,by simp [upLetters, hw],by simpa [markCount_cons] using hm,hF,hr⟩
    | u1 =>
      have h0 : n ≠ 0 := by
        intro h0
        subst n
        cases p <;> simp [acceptFrom_cons,upPhase,popStep,paidPositive,paidZero] at h
      have ht := hp h0
      subst p
      obtain ⟨bs,r,hw,hm,hF,hr⟩ := ih (n-1) (by omega) (fun _ => rfl)
        ((acceptFrom_step (upPhase_oneStep n hn (by omega))).mp h)
      exact ⟨true :: bs,r,by simp [upLetters,hw],
        by simp only [markCount_cons,ite_true]; omega,hF,hr⟩
    | d0 | d1 | first | repeatMax =>
      have h0 : n = 0 := by
        by_contra hf
        simp [acceptFrom_cons,upPhase,hf,debt,popStep] at h
      subst n
      refine ⟨[],_,rfl,rfl,?_,h⟩
      intro b xs hb
      obtain ⟨rfl,_⟩ := List.cons.inj hb
      exact id

end KiwiLean.Wave13_4

namespace KiwiLean.Wave13_4
open PopState

def DownBoundary : List PopLetter → Prop
  | [] | .d0 :: _ | .d1 :: _ => True
  | _ => False

theorem scan_fold {k : ℕ} (w : List PopLetter) (h : AcceptFrom (foldRun : PopState k) w) :
    ∃ r v, w = List.replicate r .repeatMax ++ v ∧ DownBoundary v ∧
      AcceptFrom (foldRun : PopState k) v := by
  induction w with
  | nil => exact ⟨0,[],rfl,trivial,h⟩
  | cons a w ih =>
    cases a with
    | repeatMax =>
      obtain ⟨r,v,hw,hd,hv⟩ := ih ((acceptFrom_step rfl).mp h)
      exact ⟨r+1,v,by simp [List.replicate_succ,hw],hd,hv⟩
    | d0 | d1 => exact ⟨0,_,rfl,trivial,h⟩
    | u0 | u1 | first => simp [acceptFrom_cons,foldRun,popStep] at h

theorem scan_repeat {k : ℕ} ( w : List PopLetter) (p : Bool) (hk : 0 < k)
    (hu : ∀ a xs, w = a :: xs → ¬ IsOrdinaryUp a)
    (h : AcceptFrom (upPhase k p 0 hk) w) :
    ∃ r v t, w = List.replicate r .repeatMax ++ v ∧ DownBoundary v ∧
      (r ≠ 0 → p = true) ∧ AcceptFrom (.inl t : PopState k) v := by
  cases w with
  | nil => exact ⟨0,[],0,rfl,trivial,by simp, rfl⟩
  | cons a w =>
    cases a with
    | u0 | u1 => exact (hu _ _ rfl trivial).elim
    | d0 | d1 =>
      cases p
      · exact ⟨0,_,1,rfl,trivial,by simp,h⟩
      · exact ⟨0,_,2,rfl,trivial,by simp,h⟩
    | first => cases p <;> simp [acceptFrom_cons,upPhase,paidPositive,paidZero,popStep] at h
    | repeatMax =>
      cases p with
      | false => simp [acceptFrom_cons,upPhase,paidZero,popStep] at h
      | true =>
        have h' : AcceptFrom (foldRun : PopState k) w := (acceptFrom_step rfl).mp h
        obtain ⟨r,v,hw,hd,hv⟩ := scan_fold w h'
        exact ⟨r+1,v,3,by simp [List.replicate_succ,hw],hd,fun _ => rfl,hv⟩

theorem scan_block_fromDown {k : ℕ} {a : Bool} (w : List PopLetter) (i : Fin k)
    (hi : i.val = if a then 1 else 0) (h : AcceptFrom (down i) w) :
    ∃ (b : PopBlock) (v : List PopLetter) (t : Fin 4), b.Valid k ∧ downLetters [a] ++ w = b.word ++ v ∧
      DownBoundary v ∧ AcceptFrom (.inl t : PopState k) v := by
  obtain ⟨ds,t,hw,hb,ht⟩ := scan_down w i h
  let n := i.val + markCount ds
  let p := decide (n ≠ 0)
  obtain ⟨us,v,hu,hN,hU,hV⟩ := scan_up t p n hb (fun h => decide_eq_true h) ht
  obtain ⟨r,z,j,hR,hQ,hP,hF⟩ := scan_repeat v p (by omega) hU hV
  have hn : markCount (a :: ds) = n := by simp only [markCount_cons,n,hi]
  refine ⟨⟨a :: ds,us,r⟩,z,j,⟨by simp,?_,?_,?_⟩,?_,hQ,hF⟩
  · exact hn.trans hN.symm
  · exact hn ▸ hb
  · intro h
    have H := hP h
    have H' : n ≠ 0 := of_decide_eq_true H
    exact Nat.pos_of_ne_zero (hn ▸ H')
  · simp [PopBlock.word,downLetters,hw,hu,hR,List.append_assoc]

theorem scan_block {k : ℕ} (s : Fin 4) (w : List PopLetter)
    (hd : DownBoundary w) (hne : w ≠ []) (h : AcceptFrom (.inl s : PopState k) w) :
    ∃ (b : PopBlock) (v : List PopLetter) (t : Fin 4), b.Valid k ∧ w = b.word ++ v ∧
      DownBoundary v ∧ AcceptFrom (.inl t : PopState k) v := by
  cases w with
  | nil => exact (hne rfl).elim
  | cons a w =>
    cases a with
    | d0 =>
      by_cases hk : 0 < k
      · have ho : popStep (.inl s : PopState k) .d0 = some (down ⟨0,hk⟩) := by
          simp [popStep,beginDown,hk]
        simpa [downLetters] using scan_block_fromDown (a:=false) w ⟨0,hk⟩ rfl
          ((acceptFrom_step ho).mp h)
      · simp [acceptFrom_cons,popStep,beginDown,hk] at h
    | d1 =>
      by_cases hk : 1 < k
      · have ho : popStep (.inl s : PopState k) .d1 = some (down ⟨1,hk⟩) := by
          simp [popStep,beginDown,hk]
        simpa [downLetters] using scan_block_fromDown (a:=true) w ⟨1,hk⟩ rfl
          ((acceptFrom_step ho).mp h)
      · simp [acceptFrom_cons,popStep,beginDown,hk] at h
    | u0 | u1 | first | repeatMax => exact (False.elim hd)

theorem scan_initial {k : ℕ} (w : List PopLetter) (h : AcceptFrom (initial : PopState k) w) :
    ∃ q v, w = List.replicate q .u0 ++ v ∧ DownBoundary v ∧
      AcceptFrom (initial : PopState k) v := by
  induction w with
  | nil => exact ⟨0,[],rfl,trivial,h⟩
  | cons a w ih =>
    cases a with
    | u0 =>
      obtain ⟨q,v,hw,hd,hv⟩ := ih ((acceptFrom_step rfl).mp h)
      exact ⟨q+1,v,by simp [List.replicate_succ,hw],hd,hv⟩
    | d0 | d1 => exact ⟨0,_,rfl,trivial,h⟩
    | u1 | first | repeatMax => simp [acceptFrom_cons,initial,popStep] at h

def blocksWord (bs : List PopBlock) : List PopLetter := (bs.map PopBlock.word).flatten

theorem scan_blocks {k : ℕ} (w : List PopLetter) (s : Fin 4)
    (hd : DownBoundary w) (h : AcceptFrom (.inl s : PopState k) w) :
    ∃ bs, w = blocksWord bs ∧ ∀ b ∈ bs, b.Valid k := by
  classical
  by_cases h0 : w = []
  · exact ⟨[],h0,by simp⟩
  obtain ⟨b,v,t,hb,hw,hd',h'⟩ := scan_block s w hd h0 h
  obtain ⟨bs,hbs,hV⟩ := scan_blocks v t hd' h'
  exact ⟨b :: bs, by simp [blocksWord,hw,hbs],by simpa [hb] using hV⟩
termination_by w.length
decreasing_by
  have hl := congrArg List.length hw
  simp [PopBlock.word] at hl
  omega

theorem automaton_blocks {k : ℕ} (w : List PopLetter) (h : AcceptFrom (initial : PopState k) w) :
    ∃ q bs, w = List.replicate q .u0 ++ blocksWord bs ∧ ∀ b ∈ bs, b.Valid k := by
  obtain ⟨q,v,hw,hd,hv⟩ := scan_initial w h
  obtain ⟨bs,hb,hV⟩ := scan_blocks v 0 hd hv
  exact ⟨q,bs,by rw [hw,hb],hV⟩

end KiwiLean.Wave13_4

namespace KiwiLean.Wave13_4

theorem take_drop_cut {α : Type*} (p : α → Bool) (a b : List α)
    (ha : ∀ x ∈ a, p x = true) (hb : ∀ x xs, b = x :: xs → p x = false) :
    (a++b).takeWhile p = a ∧ (a++b).dropWhile p = b := by
  induction a with
  | nil =>
    cases b with
    | nil => simp
    | cons x xs => simp [hb x xs rfl]
  | cons x xs ih =>
    have h := ih (fun y hy => ha y (List.mem_cons_of_mem _ hy))
    simp [ha x (by simp),h]

theorem downLetters_injective : Function.Injective downLetters := by
  intro u v h
  have H := congrArg (List.map (fun x : PopLetter => decide (x = .d1))) h
  have hf : (fun b : Bool => decide ((if b then PopLetter.d1 else .d0) = .d1)) = id := by
    funext b
    cases b <;> decide
  simpa only [downLetters,List.map_map,Function.comp_def,hf,List.map_id] using H

theorem upLetters_injective : Function.Injective upLetters := by
  intro u v h
  have H := congrArg (List.map (fun x : PopLetter => decide (x = .u1))) h
  have hf : (fun b : Bool => decide ((if b then PopLetter.u1 else .u0) = .u1)) = id := by
    funext b
    cases b <;> decide
  simpa only [upLetters,List.map_map,Function.comp_def,hf,List.map_id] using H

theorem blocksWord_boundary {k : ℕ} (bs : List PopBlock) (h : ∀ b ∈ bs, b.Valid k) :
    DownBoundary (blocksWord bs) := by
  cases bs with
  | nil => trivial
  | cons b bs =>
    have hb := (h b (by simp)).1
    cases hd : b.downs with
    | nil => exact (hb hd).elim
    | cons x xs =>
      cases x <;> simp [blocksWord,PopBlock.word,downLetters,hd,DownBoundary]

def downTag (x : PopLetter) : Bool := !isUp x
def upTag : PopLetter → Bool
  | .u0 | .u1 => true
  | _ => false

theorem block_word_cut (b : PopBlock) (v : List PopLetter) (hv : DownBoundary v) :
    let w := b.word ++ v
    w.takeWhile downTag = downLetters b.downs ∧
    ((w.dropWhile downTag).drop 1).takeWhile upTag = upLetters b.ups ∧
    (((w.dropWhile downTag).drop 1).dropWhile upTag).takeWhile (· == .repeatMax) =
      List.replicate b.repeats .repeatMax ∧
    (((w.dropWhile downTag).drop 1).dropWhile upTag).dropWhile (· == .repeatMax) = v := by
  have H₁ := take_drop_cut downTag (downLetters b.downs)
    (.first :: (upLetters b.ups ++ List.replicate b.repeats .repeatMax ++ v))
    (by intro a ha; obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha; cases x <;> decide)
    (by intro a xs h; obtain ⟨rfl,_⟩ := List.cons.inj h; rfl)
  have Hv : ∀ x xs, v = x :: xs → downTag x = true := by
    intro x xs h
    subst v
    cases x <;> first | rfl | exact False.elim hv
  have H₂ := take_drop_cut upTag (upLetters b.ups) (List.replicate b.repeats .repeatMax ++ v)
    (by intro a ha; obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha; cases x <;> rfl)
    (by
      intro a xs h
      cases hR : b.repeats with
      | zero =>
        simp only [hR,List.replicate_zero,List.nil_append] at h
        have h' := Hv a xs h
        cases a <;> first | rfl | contradiction
      | succ r =>
        rw [hR,List.replicate_succ,List.cons_append] at h
        obtain ⟨rfl,_⟩ := List.cons.inj h
        rfl)
  have H₃ := take_drop_cut (· == .repeatMax) (List.replicate b.repeats .repeatMax) v
    (by intro a ha; obtain ⟨_,rfl⟩ := List.mem_replicate.mp ha; rfl)
    (by intro a xs h; have h' := Hv a xs h; cases a <;> first | rfl | contradiction)
  simp only [List.append_assoc] at H₁
  simp [PopBlock.word,List.append_assoc,H₁.1,H₁.2,H₂.1,H₂.2,H₃.1,H₃.2]

theorem block_word_injective {b c : PopBlock} {v z : List PopLetter}
    (hv : DownBoundary v) (hz : DownBoundary z)
    (h : b.word ++ v = c.word ++ z) : b = c ∧ v = z := by
  have hb := block_word_cut b v hv
  have hc := block_word_cut c z hz
  dsimp only at hb hc
  rw [h] at hb
  have hD := downLetters_injective (hb.1.symm.trans hc.1)
  have hU := upLetters_injective (hb.2.1.symm.trans hc.2.1)
  have hR := congrArg List.length (hb.2.2.1.symm.trans hc.2.2.1)
  simp only [List.length_replicate] at hR
  have hZ := hb.2.2.2.symm.trans hc.2.2.2
  exact ⟨by cases b; cases c; congr, hZ⟩

theorem blocksWord_injective {k : ℕ} (bs cs : List PopBlock)
    (hb : ∀ b ∈ bs, b.Valid k) (hc : ∀ c ∈ cs, c.Valid k)
    (h : blocksWord bs = blocksWord cs) : bs = cs := by
  induction bs generalizing cs with
  | nil =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      have hl := congrArg List.length h
      simp [blocksWord,PopBlock.word] at hl
  | cons b bs ih =>
    cases cs with
    | nil =>
      have hl := congrArg List.length h
      simp [blocksWord,PopBlock.word] at hl
    | cons c cs =>
      have hb' : ∀ b ∈ bs, b.Valid k := fun b h => hb b (List.mem_cons_of_mem _ h)
      have hc' : ∀ c ∈ cs, c.Valid k := fun c h => hc c (List.mem_cons_of_mem _ h)
      obtain ⟨rfl,he⟩ := block_word_injective (blocksWord_boundary bs hb') (blocksWord_boundary cs hc') h
      rw [ih cs hb' hc' he]

end KiwiLean.Wave13_4
