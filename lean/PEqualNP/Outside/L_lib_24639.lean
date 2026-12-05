import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24639.Gate

open PEqualNP.UniformTemplate

lemma maskOf_aux_lt (p : ℕ → Bool) :
    ∀ N : ℕ, (List.range N).foldl (fun acc k => if p k then acc ||| (1 <<< k) else acc) 0 < 2 ^ N
  | 0 => by simp
  | N + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have ih := maskOf_aux_lt p N
    have hpow : 2 ^ N < 2 ^ (N + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    have h1 : 1 <<< N < 2 ^ (N + 1) := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]; exact hpow
    split_ifs
    · exact Nat.or_lt_two_pow (Nat.lt_trans ih hpow) h1
    · exact Nat.lt_trans ih hpow

lemma maskOf_lt (N : ℕ) (p : ℕ → Bool) : maskOf N p < 2 ^ N :=
  maskOf_aux_lt p N

lemma getRel_lt_of_forall {l : List ℕ} {B : ℕ} (hB : 0 < B) (hl : ∀ x ∈ l, x < B) (i : ℕ) :
    getRel l i < B := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i - 1]? with
  | none => simpa using hB
  | some v => exact hl v (List.mem_of_getElem? h)

lemma evalRule_lt (n r m : ℕ) (prv cur : List ℕ) (rl : Rule)
    (hprv : ∀ x ∈ prv, x < 2 ^ (n ^ r)) (hcur : ∀ x ∈ cur, x < 2 ^ (n ^ r)) :
    evalRule n r m prv cur rl < 2 ^ (n ^ r) := by
  have hpos : 0 < 2 ^ (n ^ r) := Nat.two_pow_pos _
  cases rl with
  | E _ _ => exact maskOf_lt (n ^ r) _
  | eq _ _ => exact maskOf_lt (n ^ r) _
  | lt _ _ => exact maskOf_lt (n ^ r) _
  | and _ k => exact Nat.and_lt_two_pow _ (getRel_lt_of_forall hpos hcur k)
  | or i k => exact Nat.or_lt_two_pow (getRel_lt_of_forall hpos hcur i) (getRel_lt_of_forall hpos hcur k)
  | not i => exact Nat.xor_lt_two_pow (by omega) (getRel_lt_of_forall hpos hcur i)
  | ex _ _ => exact maskOf_lt (n ^ r) _
  | prev i => exact getRel_lt_of_forall hpos hprv i

lemma foldl_round_lt (n r m : ℕ) (prv : List ℕ) (hprv : ∀ x ∈ prv, x < 2 ^ (n ^ r)) :
    ∀ (rules : List Rule) (cur : List ℕ),
      (∀ x ∈ cur, x < 2 ^ (n ^ r)) →
      ∀ x ∈ rules.foldl (fun c rl => c ++ [evalRule n r m prv c rl]) cur, x < 2 ^ (n ^ r)
  | [], cur, hcur => hcur
  | rl :: rs, cur, hcur => by
    simp only [List.foldl_cons]
    apply foldl_round_lt n r m prv hprv rs (cur ++ [evalRule n r m prv cur rl])
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hcur x hx
    · exact evalRule_lt n r m prv cur rl hprv hcur

lemma iter_lt (n r m : ℕ) (rules : List Rule) :
    ∀ (k : ℕ) (s : List ℕ),
      (∀ x ∈ s, x < 2 ^ (n ^ r)) →
      ∀ x ∈ iter n r m rules k s, x < 2 ^ (n ^ r)
  | 0, _, hs => hs
  | k + 1, s, hs => iter_lt n r m rules k _ (foldl_round_lt n r m s hs rules [] (by simp))

lemma and_two_pow_sub_one_left {x N : ℕ} (hx : x < 2 ^ N) :
    (2 ^ N - 1) &&& x = x := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases ht : t < N
  · simp [ht]
  · have hle : 2 ^ N ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
    have hfalse : Nat.testBit x t = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hx hle)
    simp [ht, hfalse]

lemma foldl_step_append (n r m : ℕ) (prv : List ℕ) :
    ∀ (B : List Rule) (cur : List ℕ),
      ∃ tail : List ℕ,
        B.foldl (fun c rl => c ++ [evalRule n r m prv c rl]) cur = cur ++ tail ∧
        tail.length = B.length
  | [], cur => ⟨[], by simp, rfl⟩
  | rl :: B, cur => by
    simp only [List.foldl_cons]
    obtain ⟨tail, hfold, hlen⟩ := foldl_step_append n r m prv B (cur ++ [evalRule n r m prv cur rl])
    refine ⟨evalRule n r m prv cur rl :: tail, ?_, by simp [hlen]⟩
    simpa [List.append_assoc] using hfold

lemma round_length (n r m : ℕ) (rules : List Rule) (prv : List ℕ) :
    (UniformTemplate.round n r m rules prv).length = rules.length := by
  unfold UniformTemplate.round
  obtain ⟨tail, hfold, hlen⟩ := foldl_step_append n r m prv rules []
  rw [hfold]; simpa using hlen

lemma iter_length (n r m : ℕ) (rules : List Rule) :
    ∀ (k : ℕ) (s : List ℕ), s.length = rules.length → (iter n r m rules k s).length = rules.length
  | 0, _, hs => hs
  | k + 1, s, _ => iter_length n r m rules k _ (round_length n r m rules s)

lemma iter_succ_eq_round (n r m : ℕ) (rules : List Rule) :
    ∀ (k : ℕ) (s : List ℕ),
      iter n r m rules (k + 1) s = UniformTemplate.round n r m rules (iter n r m rules k s)
  | 0, _ => rfl
  | k + 1, s => iter_succ_eq_round n r m rules k (UniformTemplate.round n r m rules s)

lemma getRel_append_left (l1 l2 : List ℕ) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ l1.length) :
    getRel (l1 ++ l2) i = getRel l1 i := by
  unfold getRel
  have hlt : i - 1 < l1.length := by omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]

lemma getRel_append_right_shift (l1 l2 : List ℕ) (p : ℕ) (hp : 1 ≤ p) :
    getRel (l1 ++ l2) (l1.length + p) = getRel l2 p := by
  unfold getRel
  have hge : l1.length ≤ l1.length + p - 1 := by omega
  have hsub : l1.length + p - 1 - l1.length = p - 1 := by omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, hsub]

lemma getRel_drop (l : List ℕ) (off p : ℕ) (hp : 1 ≤ p) :
    getRel (l.drop off) p = getRel l (off + p) := by
  unfold getRel
  have heq : off + (p - 1) = off + p - 1 := by omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop, heq]

lemma getRel_take (l : List ℕ) (L i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ L) :
    getRel (l.take L) i = getRel l i := by
  unfold getRel
  have hlt : i - 1 < L := by omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hlt]

lemma wfAux_mono_d (r : ℕ) (o : Bool) {d1 d2 : ℕ} (hd : d1 ≤ d2) :
    ∀ (j : ℕ) (rules : List Rule), wfAux r d1 o j rules = true → wfAux r d2 o j rules = true
  | _, [], _ => rfl
  | j, rl :: rs, h => by
    simp only [wfAux, Bool.and_eq_true] at h ⊢
    refine ⟨?_, wfAux_mono_d r o hd (j + 1) rs h.2⟩
    cases rl with
    | prev i => simp only [decide_eq_true_eq] at h ⊢; omega
    | _ => exact h.1

lemma wfAux_append (r d : ℕ) (o : Bool) :
    ∀ (A B : List Rule) (j : ℕ),
      wfAux r d o j (A ++ B) = (wfAux r d o j A && wfAux r d o (j + A.length) B)
  | [], B, j => by simp [wfAux]
  | a :: As, B, j => by
    simp only [List.cons_append, wfAux, List.length_cons]
    rw [wfAux_append r d o As B (j + 1)]
    have heq : j + 1 + As.length = j + (As.length + 1) := by omega
    rw [heq, Bool.and_assoc]

lemma wfAux_prev_bound (r d : ℕ) (o : Bool) :
    ∀ (j : ℕ) (rules : List Rule), wfAux r d o j rules = true →
      ∀ i : ℕ, Rule.prev i ∈ rules → 1 ≤ i ∧ i ≤ d
  | _, [], _, _, hmem => by cases hmem
  | j, rl :: rs, h, i, hmem => by
    simp only [wfAux, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hmem with rfl | htail
    · simp only [decide_eq_true_eq] at h; exact h.1
    · exact wfAux_prev_bound r d o (j + 1) rs h.2 i htail

lemma foldl_round_eq_of_prev (n r m : ℕ) (prv prv' : List ℕ) :
    ∀ (rules : List Rule) (cur : List ℕ),
      (∀ i : ℕ, Rule.prev i ∈ rules → getRel prv i = getRel prv' i) →
      rules.foldl (fun c rl => c ++ [evalRule n r m prv c rl]) cur =
        rules.foldl (fun c rl => c ++ [evalRule n r m prv' c rl]) cur
  | [], cur, _ => rfl
  | rl :: rs, cur, h => by
    simp only [List.foldl_cons]
    have hev : evalRule n r m prv cur rl = evalRule n r m prv' cur rl := by
      cases rl with
      | prev i => exact h i (List.mem_cons_self ..)
      | _ => rfl
    rw [hev]
    exact foldl_round_eq_of_prev n r m prv prv' rs _ (fun i hi => h i (List.mem_cons_of_mem rl hi))

private def shiftRule (newBase memBase : ℕ) : Rule → Rule
  | .E a b => .E a b
  | .eq a b => .eq a b
  | .lt a b => .lt a b
  | .and i k => .and (newBase + i) (newBase + k)
  | .or i k => .or (newBase + i) (newBase + k)
  | .not i => .not (newBase + i)
  | .ex a i => .ex a (newBase + i)
  | .prev i => .prev (memBase + i)

private def blockPrev (memBase L : ℕ) : List Rule :=
  (List.range L).map fun i => Rule.prev (memBase + i + 1)

private def blockAnd (posA baseB L : ℕ) : List Rule :=
  (List.range L).map fun i => Rule.and posA (baseB + i + 1)

private def blockOr (baseA baseB L : ℕ) : List Rule :=
  (List.range L).map fun i => Rule.or (baseA + i + 1) (baseB + i + 1)

lemma wfAux_shift (r dL dC newBase memBase : ℕ) (o : Bool)
    (hd : memBase + dL ≤ dC) :
    ∀ (rules : List Rule) (j : ℕ),
      wfAux r dL o j rules = true →
      wfAux r dC o (newBase + j) (rules.map (shiftRule newBase memBase)) = true
  | [], _, _ => rfl
  | rl :: rs, j, h => by
    simp only [List.map_cons, wfAux, Bool.and_eq_true] at h ⊢
    refine ⟨?_, ?_⟩
    · cases rl with
      | lt a b =>
        simp only [shiftRule, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
        exact h.1
      | _ =>
        simp only [shiftRule, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
        omega
    · have ih := wfAux_shift r dL dC newBase memBase o hd rs (j + 1) h.2
      have heq : newBase + j + 1 = newBase + (j + 1) := by omega
      rwa [heq]

lemma wfAux_blockPrev (r d memBase : ℕ) (o : Bool) :
    ∀ (L j : ℕ), memBase + L ≤ d → wfAux r d o j (blockPrev memBase L) = true
  | 0, _, _ => rfl
  | L + 1, j, h => by
    unfold blockPrev
    rw [List.range_succ, List.map_append, List.map_singleton, wfAux_append]
    have ih := wfAux_blockPrev r d memBase o L j (by omega)
    unfold blockPrev at ih
    simp only [ih, Bool.true_and, wfAux, Bool.and_true, decide_eq_true_eq]
    omega

lemma wfAux_blockAnd (r d posA baseB : ℕ) (o : Bool) :
    ∀ (L j : ℕ), 1 ≤ posA → posA ≤ j → baseB + L ≤ j → wfAux r d o j (blockAnd posA baseB L) = true
  | 0, _, _, _, _ => rfl
  | L + 1, j, h1, h2, h3 => by
    unfold blockAnd
    rw [List.range_succ, List.map_append, List.map_singleton, wfAux_append]
    have ih := wfAux_blockAnd r d posA baseB o L j h1 h2 (by omega)
    unfold blockAnd at ih
    simp only [ih, Bool.true_and, wfAux, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
      List.length_map, List.length_range]
    omega

lemma wfAux_blockOr (r d baseA baseB : ℕ) (o : Bool) :
    ∀ (L j : ℕ), baseA + L ≤ j → baseB + L ≤ j → wfAux r d o j (blockOr baseA baseB L) = true
  | 0, _, _, _ => rfl
  | L + 1, j, h1, h2 => by
    unfold blockOr
    rw [List.range_succ, List.map_append, List.map_singleton, wfAux_append]
    have ih := wfAux_blockOr r d baseA baseB o L j (by omega) (by omega)
    unfold blockOr at ih
    simp only [ih, Bool.true_and, wfAux, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
      List.length_map, List.length_range]
    omega

lemma evalRule_shift (n r m dL memBase : ℕ) (o : Bool)
    (prv pfx inner : List ℕ) (rl : Rule) (j : ℕ)
    (hwf : wfAux r dL o j [rl] = true) :
    evalRule n r m prv (pfx ++ inner) (shiftRule pfx.length memBase rl) =
      evalRule n r m (prv.drop memBase) inner rl := by
  cases rl with
  | E a b => rfl
  | eq a b => rfl
  | lt a b => rfl
  | and i k =>
    simp only [wfAux, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [shiftRule, evalRule]
    rw [getRel_append_right_shift pfx inner i hwf.1.1,
        getRel_append_right_shift pfx inner k hwf.2.1]
  | or i k =>
    simp only [wfAux, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [shiftRule, evalRule]
    rw [getRel_append_right_shift pfx inner i hwf.1.1,
        getRel_append_right_shift pfx inner k hwf.2.1]
  | not i =>
    simp only [wfAux, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [shiftRule, evalRule]
    rw [getRel_append_right_shift pfx inner i hwf.1]
  | ex a i =>
    simp only [wfAux, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [shiftRule, evalRule]
    rw [getRel_append_right_shift pfx inner i hwf.2.1]
  | prev i =>
    simp only [wfAux, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [shiftRule, evalRule]
    rw [getRel_drop prv memBase i hwf.1]

lemma foldl_shift (n r m dL memBase : ℕ) (o : Bool) (prv pfx : List ℕ) :
    ∀ (rules : List Rule) (inner : List ℕ) (j : ℕ),
      wfAux r dL o j rules = true →
      (rules.map (shiftRule pfx.length memBase)).foldl
        (fun c rl => c ++ [evalRule n r m prv c rl]) (pfx ++ inner) =
        pfx ++ rules.foldl (fun c rl => c ++ [evalRule n r m (prv.drop memBase) c rl]) inner
  | [], inner, _, _ => rfl
  | rl :: rs, inner, j, hwf => by
    simp only [List.map_cons, List.foldl_cons]
    simp only [wfAux, Bool.and_eq_true] at hwf
    have h1 : wfAux r dL o j [rl] = true := by simp only [wfAux, Bool.and_true]; exact hwf.1
    rw [evalRule_shift n r m dL memBase o prv pfx inner rl j h1, List.append_assoc]
    exact foldl_shift n r m dL memBase o prv pfx rs _ (j + 1) hwf.2

lemma foldl_blockPrev (n r m memBase : ℕ) (prv : List ℕ) :
    ∀ (L : ℕ) (cur : List ℕ),
      (blockPrev memBase L).foldl (fun c rl => c ++ [evalRule n r m prv c rl]) cur =
        cur ++ (List.range L).map fun i => getRel prv (memBase + i + 1)
  | 0, cur => by simp [blockPrev]
  | L + 1, cur => by
    unfold blockPrev
    rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
    have ih := foldl_blockPrev n r m memBase prv L cur
    unfold blockPrev at ih
    rw [ih, List.map_append, List.map_singleton, List.append_assoc]
    rfl

lemma foldl_blockAnd (n r m posA baseB : ℕ) (prv : List ℕ) :
    ∀ (L : ℕ) (cur : List ℕ),
      1 ≤ posA → posA ≤ cur.length → baseB + L ≤ cur.length →
      (blockAnd posA baseB L).foldl (fun c rl => c ++ [evalRule n r m prv c rl]) cur =
        cur ++ (List.range L).map fun i => getRel cur posA &&& getRel cur (baseB + i + 1)
  | 0, cur, _, _, _ => by simp [blockAnd]
  | L + 1, cur, h1, h2, h3 => by
    unfold blockAnd
    rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
    have ih := foldl_blockAnd n r m posA baseB prv L cur h1 h2 (by omega)
    unfold blockAnd at ih
    rw [ih]
    simp only [evalRule]
    rw [getRel_append_left cur _ posA h1 h2,
        getRel_append_left cur _ (baseB + L + 1) (by omega) (by omega),
        List.map_append, List.map_singleton, List.append_assoc]

lemma foldl_blockOr (n r m baseA baseB : ℕ) (prv : List ℕ) :
    ∀ (L : ℕ) (cur : List ℕ),
      baseA + L ≤ cur.length → baseB + L ≤ cur.length →
      (blockOr baseA baseB L).foldl (fun c rl => c ++ [evalRule n r m prv c rl]) cur =
        cur ++ (List.range L).map fun i => getRel cur (baseA + i + 1) ||| getRel cur (baseB + i + 1)
  | 0, cur, _, _ => by simp [blockOr]
  | L + 1, cur, h1, h2 => by
    unfold blockOr
    rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
    have ih := foldl_blockOr n r m baseA baseB prv L cur (by omega) (by omega)
    unfold blockOr at ih
    rw [ih]
    simp only [evalRule]
    rw [getRel_append_left cur _ (baseA + L + 1) (by omega) (by omega),
        getRel_append_left cur _ (baseB + L + 1) (by omega) (by omega),
        List.map_append, List.map_singleton, List.append_assoc]

lemma map_range_getRel_eq {l : List ℕ} {L : ℕ} (h : l.length = L) :
    (List.range L).map (fun i => getRel l (i + 1)) = l := by
  apply List.ext_getElem
  · simp [h]
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range, getRel, Nat.add_sub_cancel,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]

lemma getRel_map_range (f : ℕ → ℕ) (L i : ℕ) (hi : i < L) :
    getRel ((List.range L).map f) (i + 1) = f i := by
  unfold getRel
  have hlt : i < ((List.range L).map f).length := by simp [hi]
  simp only [Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_map, List.getElem_range]

lemma main_proof :
∀ (r : ℕ) (o : Bool) (K T : List PEqualNP.UniformTemplate.Rule),
  PEqualNP.UniformTemplate.WellFormed r o K = true → PEqualNP.UniformTemplate.WellFormed r o T = true →
  ∃ C : List PEqualNP.UniformTemplate.Rule, PEqualNP.UniformTemplate.WellFormed r o C = true ∧ T.length ≤ C.length ∧ C.length ≤ K.length + 5 * T.length + 2 ∧
    ∀ n m s : ℕ, 1 ≤ n →
      (∀ k : ℕ, PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m K k (K.map fun _ => 0)) K.length = (if k ≤ s then 0 else 2 ^ (n ^ r) - 1)) →
      ∀ k : ℕ, PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m C k (C.map fun _ => 0)) C.length =
        PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m T (min k s) (T.map fun _ => 0)) T.length := by
  intro r o K T hwfK hwfT
  have hwfK_p := hwfK
  have hwfT_p := hwfT
  simp only [WellFormed, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem] at hwfK_p hwfT_p
  have hLK : 1 ≤ K.length := by rcases hwfK_p.1 with ⟨x, hx⟩; exact List.length_pos_of_mem hx
  have hLT : 1 ≤ T.length := by rcases hwfT_p.1 with ⟨x, hx⟩; exact List.length_pos_of_mem hx
  have hprevK : ∀ i : ℕ, Rule.prev i ∈ K → 1 ≤ i ∧ i ≤ K.length :=
    wfAux_prev_bound r K.length o 0 K hwfK_p.2
  let newBase  := K.length + 1
  let prevBase := K.length + 1 + T.length
  let keepBase := K.length + 1 + 2 * T.length
  let updBase  := K.length + 1 + 3 * T.length
  let memBase  := K.length + 1 + 4 * T.length
  let C : List Rule :=
    K ++ [Rule.not K.length] ++ T.map (shiftRule newBase memBase) ++
      blockPrev memBase T.length ++
      blockAnd K.length prevBase T.length ++
      blockAnd (K.length + 1) newBase T.length ++
      blockOr keepBase updBase T.length
  have hClen : C.length = K.length + 1 + 5 * T.length := by
    simp only [C, blockPrev, blockAnd, blockOr, List.length_append, List.length_cons,
      List.length_nil, List.length_map, List.length_range]
    omega
  refine ⟨C, ?_, by omega, by omega, ?_⟩
  · simp only [WellFormed, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem]
    refine ⟨?_, ?_⟩
    · rcases hwfK_p.1 with ⟨x, hx⟩
      exact ⟨x, by simp only [C, List.mem_append]; left; left; left; left; left; left; exact hx⟩
    · change wfAux r C.length o 0 (K ++ [Rule.not K.length] ++ T.map (shiftRule newBase memBase) ++
        blockPrev memBase T.length ++ blockAnd K.length prevBase T.length ++
        blockAnd (K.length + 1) newBase T.length ++ blockOr keepBase updBase T.length) = true
      rw [wfAux_append, wfAux_append, wfAux_append, wfAux_append, wfAux_append, wfAux_append]
      simp only [Bool.and_eq_true, Nat.zero_add, List.length_append, List.length_cons,
        List.length_nil, List.length_map, List.length_range]
      have hK' : wfAux r C.length o 0 K = true := wfAux_mono_d r o (by omega) 0 K hwfK_p.2
      have hnotK : wfAux r C.length o K.length [Rule.not K.length] = true := by
        simp only [wfAux, Bool.and_true, decide_eq_true_eq]; omega
      have hT' : wfAux r C.length o (K.length + 1) (T.map (shiftRule newBase memBase)) = true := by
        simpa [newBase] using wfAux_shift r T.length C.length newBase memBase o (by omega) T 0 hwfT_p.2
      have hPrev' : wfAux r C.length o (K.length + 1 + T.length) (blockPrev memBase T.length) = true :=
        wfAux_blockPrev r C.length memBase o T.length _ (by omega)
      have hKeep' : wfAux r C.length o (K.length + 1 + T.length + T.length) (blockAnd K.length prevBase T.length) = true :=
        wfAux_blockAnd r C.length K.length prevBase o T.length _ hLK (by omega) (by omega)
      have hUpd' : wfAux r C.length o (K.length + 1 + T.length + T.length + T.length) (blockAnd (K.length + 1) newBase T.length) = true :=
        wfAux_blockAnd r C.length (K.length + 1) newBase o T.length _ (by omega) (by omega) (by omega)
      have hMem' : wfAux r C.length o (K.length + 1 + T.length + T.length + T.length + T.length) (blockOr keepBase updBase T.length) = true :=
        wfAux_blockOr r C.length keepBase updBase o T.length _ (by omega) (by omega)
      have hbp : (blockPrev memBase T.length).length = T.length := by simp [blockPrev]
      have hba1 : (blockAnd K.length prevBase T.length).length = T.length := by simp [blockAnd]
      have hba2 : (blockAnd (K.length + 1) newBase T.length).length = T.length := by simp [blockAnd]
      rw [hbp, hba1, hba2]
      exact ⟨⟨⟨⟨⟨⟨hK', hnotK⟩, hT'⟩, hPrev'⟩, hKeep'⟩, hUpd'⟩, hMem'⟩
  · intro n m s hn hKspec
    have hinv : ∀ k : ℕ,
        let st := iter n r m C k (C.map fun _ => 0)
        st.take K.length = iter n r m K k (K.map fun _ => 0) ∧
        st.drop memBase = iter n r m T (min k s) (T.map fun _ => 0) := by
      intro k
      induction k with
      | zero =>
        simp only [iter, Nat.zero_min]
        refine ⟨?_, ?_⟩
        · have hCpref : ∃ tail, C = K ++ tail := by
            refine ⟨[Rule.not K.length] ++ T.map (shiftRule newBase memBase) ++
              blockPrev memBase T.length ++ blockAnd K.length prevBase T.length ++
              blockAnd (K.length + 1) newBase T.length ++ blockOr keepBase updBase T.length, ?_⟩
            simp [C, List.append_assoc]
          rcases hCpref with ⟨tail, hCeq⟩
          rw [hCeq, List.map_append, List.take_left' (by simp)]
        · have hCsuf : ∃ pfx, C = pfx ++ blockOr keepBase updBase T.length ∧ pfx.length = memBase := by
            refine ⟨K ++ [Rule.not K.length] ++ T.map (shiftRule newBase memBase) ++
              blockPrev memBase T.length ++ blockAnd K.length prevBase T.length ++
              blockAnd (K.length + 1) newBase T.length, rfl, ?_⟩
            simp only [blockPrev, blockAnd, List.length_append, List.length_cons,
              List.length_nil, List.length_map, List.length_range, memBase]
            omega
          rcases hCsuf with ⟨pfx, hCeq, hpfxlen⟩
          rw [hCeq, List.map_append, List.drop_left' (by simp [hpfxlen])]
          apply List.ext_getElem
          · simp [blockOr]
          · intro i hi1 hi2; simp [blockOr]
      | succ k ih =>
        obtain ⟨ihK, ihT⟩ := ih
        set prv := iter n r m C k (C.map fun _ => 0)
        have hprv_len : prv.length = C.length := iter_length n r m C k _ (by simp)
        have hst : iter n r m C (k + 1) (C.map fun _ => 0) = UniformTemplate.round n r m C prv :=
          iter_succ_eq_round n r m C k _
        rw [hst]

        have hroundK : UniformTemplate.round n r m K prv = iter n r m K (k + 1) (K.map fun _ => 0) := by
          rw [iter_succ_eq_round, ← ihK]
          exact foldl_round_eq_of_prev n r m prv (prv.take K.length) K [] (fun i hi =>
            (getRel_take prv K.length i (hprevK i hi).1 (hprevK i hi).2).symm)
        set bK := iter n r m K (k + 1) (K.map fun _ => 0)
        have hbK_len : bK.length = K.length := iter_length n r m K (k + 1) _ (by simp)
        set valK := getRel bK K.length
        have hvalK : valK = if k + 1 ≤ s then 0 else 2 ^ (n ^ r) - 1 := hKspec (k + 1)
        set notValK := (2 ^ (n ^ r) - 1) ^^^ valK
        set pfx1 := bK ++ [notValK]
        have hpfx1_len : pfx1.length = newBase := by simp [pfx1, hbK_len, newBase]
        set bNew := UniformTemplate.round n r m T (prv.drop memBase)
        have hbNew_eq : bNew = iter n r m T (min k s + 1) (T.map fun _ => 0) := by
          rw [iter_succ_eq_round, ← ihT]
        have hbNew_len : bNew.length = T.length := round_length n r m T (prv.drop memBase)
        set pfx2 := pfx1 ++ bNew
        have hpfx2_len : pfx2.length = prevBase := by simp [pfx2, hpfx1_len, hbNew_len, newBase, prevBase]
        set bPrev := (List.range T.length).map fun i => getRel prv (memBase + i + 1)
        have hbPrev_eq : bPrev = iter n r m T (min k s) (T.map fun _ => 0) := by
          have h1 : bPrev = (List.range T.length).map fun i => getRel (prv.drop memBase) (i + 1) := by
            apply List.map_congr_left
            intro i _
            rw [getRel_drop prv memBase (i + 1) (by omega), Nat.add_assoc]
          rw [h1, ihT]
          exact map_range_getRel_eq (iter_length n r m T (min k s) _ (by simp))
        have hbPrev_len : bPrev.length = T.length := by simp [bPrev]
        set pfx3 := pfx2 ++ bPrev
        have hpfx3_len : pfx3.length = keepBase := by simp [pfx3, hpfx2_len, hbPrev_len, prevBase, keepBase]; omega
        set bKeep := (List.range T.length).map fun i => getRel pfx3 K.length &&& getRel pfx3 (prevBase + i + 1)
        have hbKeep_len : bKeep.length = T.length := by simp [bKeep]
        set pfx4 := pfx3 ++ bKeep
        have hpfx4_len : pfx4.length = updBase := by simp [pfx4, hpfx3_len, hbKeep_len, keepBase, updBase]; omega
        set bUpd := (List.range T.length).map fun i => getRel pfx4 (K.length + 1) &&& getRel pfx4 (newBase + i + 1)
        have hbUpd_len : bUpd.length = T.length := by simp [bUpd]
        set pfx5 := pfx4 ++ bUpd
        have hpfx5_len : pfx5.length = memBase := by simp [pfx5, hpfx4_len, hbUpd_len, updBase, memBase]; omega
        set bMem := (List.range T.length).map fun i => getRel pfx5 (keepBase + i + 1) ||| getRel pfx5 (updBase + i + 1)
        have hroundC : UniformTemplate.round n r m C prv = pfx5 ++ bMem := by
          unfold UniformTemplate.round
          simp only [C]
          rw [List.foldl_append, List.foldl_append, List.foldl_append,
              List.foldl_append, List.foldl_append, List.foldl_append]
          have hs0 : K.foldl (fun c rl => c ++ [evalRule n r m prv c rl]) [] = bK := hroundK
          rw [hs0]
          have hs1 : [Rule.not K.length].foldl (fun c rl => c ++ [evalRule n r m prv c rl]) bK = pfx1 := rfl
          rw [hs1]
          have hs2 : (T.map (shiftRule newBase memBase)).foldl (fun c rl => c ++ [evalRule n r m prv c rl]) pfx1 = pfx2 := by
            have h := foldl_shift n r m T.length memBase o prv pfx1 T [] 0 hwfT_p.2
            simpa [hpfx1_len, pfx2, bNew, UniformTemplate.round] using h
          rw [hs2]
          have hs3 : (blockPrev memBase T.length).foldl (fun c rl => c ++ [evalRule n r m prv c rl]) pfx2 = pfx3 :=
            foldl_blockPrev n r m memBase prv T.length pfx2
          rw [hs3]
          have hs4 : (blockAnd K.length prevBase T.length).foldl (fun c rl => c ++ [evalRule n r m prv c rl]) pfx3 = pfx4 :=
            foldl_blockAnd n r m K.length prevBase prv T.length pfx3 hLK (by omega) (by omega)
          rw [hs4]
          have hs5 : (blockAnd (K.length + 1) newBase T.length).foldl (fun c rl => c ++ [evalRule n r m prv c rl]) pfx4 = pfx5 :=
            foldl_blockAnd n r m (K.length + 1) newBase prv T.length pfx4 (by omega) (by omega) (by omega)
          rw [hs5]
          exact foldl_blockOr n r m keepBase updBase prv T.length pfx5 (by omega) (by omega)
        rw [hroundC]
        refine ⟨?_, ?_⟩
        · have hp5 : ∃ t, pfx5 ++ bMem = bK ++ t := by
            refine ⟨[notValK] ++ bNew ++ bPrev ++ bKeep ++ bUpd ++ bMem, ?_⟩
            simp [pfx5, pfx4, pfx3, pfx2, pfx1, List.append_assoc]
          rcases hp5 with ⟨t, ht⟩
          rw [ht, List.take_left' hbK_len]
        · rw [List.drop_left' hpfx5_len]

          have hgetK : getRel pfx3 K.length = valK := by
            have : pfx3 = bK ++ ([notValK] ++ bNew ++ bPrev) := by simp [pfx3, pfx2, pfx1, List.append_assoc]
            rw [this, getRel_append_left bK _ K.length hLK (by omega)]
          have hgetNotK : getRel pfx4 (K.length + 1) = notValK := by
            have : pfx4 = pfx1 ++ (bNew ++ bPrev ++ bKeep) := by simp [pfx4, pfx3, pfx2, List.append_assoc]
            rw [this, getRel_append_left pfx1 _ (K.length + 1) (by omega) (by omega)]
            simp only [pfx1, ← hbK_len, getRel, Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          have hgetPrev : ∀ i < T.length, getRel pfx3 (prevBase + i + 1) = getRel bPrev (i + 1) := by
            intro i _
            rw [← hpfx2_len, Nat.add_assoc]
            exact getRel_append_right_shift pfx2 bPrev (i + 1) (by omega)
          have hgetNew : ∀ i < T.length, getRel pfx4 (newBase + i + 1) = getRel bNew (i + 1) := by
            intro i hi
            have : pfx4 = pfx2 ++ (bPrev ++ bKeep) := by simp [pfx4, pfx3, List.append_assoc]
            rw [this, getRel_append_left pfx2 _ (newBase + i + 1) (by omega) (by omega),
                ← hpfx1_len, Nat.add_assoc]
            exact getRel_append_right_shift pfx1 bNew (i + 1) (by omega)
          have hgetKeep : ∀ i < T.length, getRel pfx5 (keepBase + i + 1) = valK &&& getRel bPrev (i + 1) := by
            intro i hi
            have : pfx5 = pfx4 ++ bUpd := rfl
            rw [this, getRel_append_left pfx4 _ (keepBase + i + 1) (by omega) (by omega),
                ← hpfx3_len, Nat.add_assoc, getRel_append_right_shift pfx3 bKeep (i + 1) (by omega)]
            rw [show bKeep = (List.range T.length).map (fun j => getRel pfx3 K.length &&& getRel pfx3 (prevBase + j + 1)) from rfl,
                getRel_map_range _ T.length i hi, hgetK, hgetPrev i hi]
          have hgetUpd : ∀ i < T.length, getRel pfx5 (updBase + i + 1) = notValK &&& getRel bNew (i + 1) := by
            intro i hi
            rw [← hpfx4_len, Nat.add_assoc, getRel_append_right_shift pfx4 bUpd (i + 1) (by omega)]
            rw [show bUpd = (List.range T.length).map (fun j => getRel pfx4 (K.length + 1) &&& getRel pfx4 (newBase + j + 1)) from rfl,
                getRel_map_range _ T.length i hi, hgetNotK, hgetNew i hi]
          have hinitT_lt : ∀ x ∈ (T.map fun _ => 0), x < 2 ^ (n ^ r) := by
            intro x hx; simp at hx; rcases hx with ⟨_, _, rfl⟩; exact Nat.two_pow_pos _
          by_cases hks : k + 1 ≤ s
          · have hmin : min (k + 1) s = min k s + 1 := by omega
            rw [hmin, ← hbNew_eq]
            have hbNew_lt : ∀ i < T.length, getRel bNew (i + 1) < 2 ^ (n ^ r) := by
              intro i _; rw [hbNew_eq]
              exact getRel_lt_of_forall (Nat.two_pow_pos _) (iter_lt n r m T _ _ hinitT_lt) (i + 1)
            have hvk : valK = 0 := by rw [hvalK]; simp [hks]
            have hnvk : notValK = 2 ^ (n ^ r) - 1 := by simp [notValK, hvk]
            have hbm : bMem = (List.range T.length).map (fun i => getRel bNew (i + 1)) := by
              apply List.map_congr_left
              intro i hi
              simp only [List.mem_range] at hi
              rw [hgetKeep i hi, hgetUpd i hi, hvk, hnvk, Nat.zero_and, Nat.zero_or,
                  and_two_pow_sub_one_left (hbNew_lt i hi)]
            rw [hbm]
            exact map_range_getRel_eq hbNew_len
          · have hmin : min (k + 1) s = min k s := by omega
            rw [hmin, ← hbPrev_eq]
            have hbPrev_lt : ∀ i < T.length, getRel bPrev (i + 1) < 2 ^ (n ^ r) := by
              intro i _; rw [hbPrev_eq]
              exact getRel_lt_of_forall (Nat.two_pow_pos _) (iter_lt n r m T _ _ hinitT_lt) (i + 1)
            have hvk : valK = 2 ^ (n ^ r) - 1 := by rw [hvalK]; simp [hks]
            have hnvk : notValK = 0 := by simp [notValK, hvk]
            have hbm : bMem = (List.range T.length).map (fun i => getRel bPrev (i + 1)) := by
              apply List.map_congr_left
              intro i hi
              simp only [List.mem_range] at hi
              rw [hgetKeep i hi, hgetUpd i hi, hvk, hnvk, Nat.zero_and, Nat.or_zero,
                  and_two_pow_sub_one_left (hbPrev_lt i hi)]
            rw [hbm]
            exact map_range_getRel_eq hbPrev_len
    intro k
    have hdrop := (hinv k).2
    have hclen2 : C.length = memBase + T.length := by omega
    rw [hclen2, ← getRel_drop _ memBase T.length hLT, hdrop]

end PEqualNP.Outside.L_lib_24639.Gate

namespace PEqualNP.Outside.L_lib_24639.Wide
open PEqualNP.UniformTemplate

theorem tbMask (N : Nat) (p : Nat → Bool) (t : Nat) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    split
    · rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h1 : t < N
      · have : t < N + 1 := by omega
        have : ¬ N = t := by omega
        simp_all
      · by_cases h2 : N = t
        · subst h2; simp_all
        · have h3 : ¬ t < N + 1 := by omega
          have h4 : ¬ t < N := by omega
          simp [h3, h4, h2]
    · rw [ih]
      by_cases h1 : t < N
      · have : t < N + 1 := by omega
        simp_all
      · by_cases h2 : N = t
        · subst h2; simp_all
        · have h3 : ¬ t < N + 1 := by omega
          have h4 : ¬ t < N := by omega
          simp [h3, h4]

theorem setDig_eq (n t a v : Nat) :
    setDig n t a v = (t / n ^ (a - 1) / n * n + v) * n ^ (a - 1) + t % n ^ (a - 1) := by
  unfold setDig dig
  have h1 := Nat.div_add_mod t (n ^ (a - 1))
  have h2 := Nat.div_add_mod (t / n ^ (a - 1)) n
  generalize t / n ^ (a - 1) = Q at h1 h2 ⊢
  generalize n ^ (a - 1) = p at h1 h2 ⊢
  generalize Q / n = q at h1 h2 ⊢
  generalize Q % n = d at h1 h2 ⊢
  subst h2
  have e1 : p * (n * q + d) = q * n * p + d * p := by ring
  have e2 : (q * n + v) * p = q * n * p + v * p := by ring
  rw [e1] at h1; rw [e2]; omega

theorem dig_setDig {n t a b v : Nat} (hn : 0 < n) (ha : 1 ≤ a) (hb : 1 ≤ b) (hv : v < n) :
    dig n (setDig n t a v) b = if b = a then v else dig n t b := by
  rw [setDig_eq]
  have hp : 0 < n ^ (a - 1) := pow_pos hn _
  have hy : t % n ^ (a - 1) < n ^ (a - 1) := Nat.mod_lt _ hp
  have hdiv : ((t / n ^ (a - 1) / n * n + v) * n ^ (a - 1) + t % n ^ (a - 1)) / n ^ (a - 1)
      = t / n ^ (a - 1) / n * n + v := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hy, Nat.zero_add]
  unfold dig
  rcases lt_trichotomy b a with hba | hba | hba
  · simp only [show ¬ b = a by omega, ↓reduceIte]

    have hpow : n ^ (a - 1) = n ^ (b - 1) * (n * n ^ (a - 1 - b)) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    have hc : 0 < n ^ (b - 1) := pow_pos hn _
    rw [hpow]
    rw [show (t / (n ^ (b - 1) * (n * n ^ (a - 1 - b))) / n * n + v) * (n ^ (b - 1) * (n * n ^ (a - 1 - b)))
        = ((t / (n ^ (b - 1) * (n * n ^ (a - 1 - b))) / n * n + v) * (n * n ^ (a - 1 - b))) * n ^ (b - 1) by ring]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hc, Nat.mod_mul_right_div_self]
    rw [show (t / (n ^ (b - 1) * (n * n ^ (a - 1 - b))) / n * n + v) * (n * n ^ (a - 1 - b))
        = n * ((t / (n ^ (b - 1) * (n * n ^ (a - 1 - b))) / n * n + v) * n ^ (a - 1 - b)) by ring]
    rw [Nat.add_mul_mod_self_left, Nat.mod_mod_of_dvd _ (Dvd.intro _ rfl)]
  · subst hba; simp only [↓reduceIte]; rw [hdiv, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]
  · simp only [show ¬ b = a by omega, ↓reduceIte]
    have hpow : n ^ (b - 1) = n ^ (a - 1) * (n * n ^ (b - 1 - a)) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    rw [hpow, ← Nat.div_div_eq_div_mul, hdiv, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul]
    congr 2
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hv, Nat.zero_add]

theorem setDig_lt {n r t a v : Nat} (hn : 0 < n) (ha : 1 ≤ a) (har : a ≤ r) (hv : v < n)
    (ht : t < n ^ r) : setDig n t a v < n ^ r := by
  rw [setDig_eq]
  have hp : 0 < n ^ (a - 1) := pow_pos hn _
  have hy : t % n ^ (a - 1) < n ^ (a - 1) := Nat.mod_lt _ hp
  have hpow : n ^ r = n ^ (r - a) * (n * n ^ (a - 1)) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  have hq : t / n ^ (a - 1) / n < n ^ (r - a) := by
    rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (Nat.mul_pos hp hn)]
    rw [hpow] at ht; linarith [ht, show n ^ (r - a) * (n * n ^ (a - 1)) = n ^ (r - a) * (n ^ (a - 1) * n) by ring]
  rw [hpow]
  generalize t / n ^ (a - 1) / n = q at hq
  generalize t % n ^ (a - 1) = y at hy
  generalize n ^ (a - 1) = p at hy hp
  generalize n ^ (r - a) = K at hq
  have h1 : (q * n + v) * p + y < (q + 1) * (n * p) := by nlinarith
  have h2 : (q + 1) * (n * p) ≤ K * (n * p) := Nat.mul_le_mul_right _ hq
  omega

def bld (n' : Nat) (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => setDig n' (bld n' g j) (j + 1) (g (j + 1))

theorem bld_spec {n' r : Nat} (hn' : 0 < n') (g : Nat → Nat) (hg : ∀ c, 1 ≤ c → c ≤ r → g c < n') :
    ∀ j, j ≤ r → bld n' g j < n' ^ r ∧ ∀ c, 1 ≤ c → c ≤ j → dig n' (bld n' g j) c = g c := by
  intro j
  induction j with
  | zero => intro _; exact ⟨pow_pos hn' _, fun c h1 h2 => by omega⟩
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hgj := hg (j + 1) (by omega) hj
    refine ⟨setDig_lt hn' (by omega) hj hgj h1, ?_⟩
    intro c hc1 hc2
    simp only [bld]
    rw [dig_setDig hn' (by omega) hc1 hgj]
    split
    · subst_vars; rfl
    · exact h2 c hc1 (by omega)

def SP (r n t u : Nat) : Prop := ∀ a, 1 ≤ a → a ≤ r → dig n t a = dig n u a

def Corr (r n w x y : Nat) : Prop :=
  ∀ t u, t < n^r → u < n^w → SP r n t u → x.testBit t = y.testBit u
def Good (r n x : Nat) : Prop := ∀ t, n^r ≤ t → x.testBit t = false
def Rel (r n w : Nat) (xs ys : List Nat) : Prop :=
  ∀ i, Corr r n w (getRel xs i) (getRel ys i) ∧ Good r n (getRel xs i) ∧ Good w n (getRel ys i)
def Ok (r : Nat) : Rule → Prop
  | .eq a b | .lt a b | .E a b => (1 ≤ a ∧ a ≤ r) ∧ (1 ≤ b ∧ b ≤ r)
  | .ex a _ => 1 ≤ a ∧ a ≤ r
  | _ => True
theorem step {r n w m : Nat} (hn : 1 ≤ n) (hr : r ≤ w)
    {prv prv' cur cur' : List Nat} (hp : Rel r n w prv prv') (hc : Rel r n w cur cur')
    (rl : Rule) (hok : Ok r rl) :
    Corr r n w (evalRule n r m prv cur rl) (evalRule n w m prv' cur' rl) ∧
      Good r n (evalRule n r m prv cur rl) ∧ Good w n (evalRule n w m prv' cur' rl) := by
  cases rl with
  | E a b | eq a b | lt a b =>
    obtain ⟨⟨ha,ha'⟩,hb,hb'⟩ := hok
    refine ⟨?_,?_,?_⟩
    · intro t u ht hu h
      simp only [evalRule,tbMask,ht,hu,decide_true,Bool.true_and,h a ha ha',h b hb hb']
    · intro t ht; simp [evalRule,tbMask,show ¬t<n^r by omega]
    · intro t ht; simp [evalRule,tbMask,show ¬t<n^w by omega]
  | and i k =>
    refine ⟨?_, ?_, ?_⟩
    · intro t t' ht ht' hs
      simp only [evalRule, Nat.testBit_and]
      rw [(hc i).1 t t' ht ht' hs, (hc k).1 t t' ht ht' hs]
    · intro t ht; simp only [evalRule, Nat.testBit_and]; rw [(hc i).2.1 t ht]; rfl
    · intro t ht; simp only [evalRule, Nat.testBit_and]; rw [(hc i).2.2 t ht]; rfl
  | or i k =>
    refine ⟨?_, ?_, ?_⟩
    · intro t t' ht ht' hs
      simp only [evalRule, Nat.testBit_or]
      rw [(hc i).1 t t' ht ht' hs, (hc k).1 t t' ht ht' hs]
    · intro t ht; simp only [evalRule, Nat.testBit_or]; rw [(hc i).2.1 t ht, (hc k).2.1 t ht]; rfl
    · intro t ht; simp only [evalRule, Nat.testBit_or]; rw [(hc i).2.2 t ht, (hc k).2.2 t ht]; rfl
  | not i =>
    refine ⟨?_, ?_, ?_⟩
    · intro t t' ht ht' hs
      simp only [evalRule, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, ht, ht', decide_true]
      rw [(hc i).1 t t' ht ht' hs]
    · intro t ht
      simp only [evalRule, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
      rw [(hc i).2.1 t ht]; simp; omega
    · intro t ht
      simp only [evalRule, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
      rw [(hc i).2.2 t ht]; simp; omega

  | ex a i =>
    obtain ⟨ha,har⟩ := hok
    refine ⟨?_,?_,?_⟩
    · intro t u ht hu h
      simp only [evalRule,tbMask,ht,hu,decide_true,Bool.true_and]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true,List.mem_range]
      have eqv (v : Nat) (hv : v<n) :
          (getRel cur i).testBit (setDig n t a v) = (getRel cur' i).testBit (setDig n u a v) := by
        apply (hc i).1 _ _ (setDig_lt hn ha har hv ht) (setDig_lt hn ha (by omega) hv hu)
        intro b hb hbr
        simp only [dig_setDig hn ha hb hv, h b hb hbr]
      exact ⟨fun ⟨v,hv,hx⟩ => ⟨v,hv,(eqv v hv).symm.trans hx⟩,
             fun ⟨v,hv,hx⟩ => ⟨v,hv,(eqv v hv).trans hx⟩⟩
    · intro t ht; simp [evalRule,tbMask,show ¬t<n^r by omega]
    · intro t ht; simp [evalRule,tbMask,show ¬t<n^w by omega]
  | prev i => exact hp i
theorem zero3 (r n w : Nat) : Corr r n w 0 0 ∧ Good r n 0 ∧ Good w n 0 :=
  ⟨fun _ _ _ _ _ => by simp, fun _ _ => Nat.zero_testBit _, fun _ _ => Nat.zero_testBit _⟩

theorem getRel_snoc (l : List Nat) (x i : Nat) :
    getRel (l ++ [x]) i = if i - 1 < l.length then getRel l i
      else if i - 1 = l.length then x else 0 := by
  unfold getRel
  split
  · rw [List.getD_append _ _ _ _ (by assumption)]
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    split
    · rw [show i - 1 - l.length = 0 by omega]; rfl
    · rw [show i - 1 - l.length = (i - 1 - l.length - 1) + 1 by omega]; simp

theorem Rel_snoc {r n w : Nat} {l l' : List Nat} {x x' : Nat} (hl : l.length = l'.length)
    (h : Rel r n w l l') (hx : Corr r n w x x' ∧ Good r n x ∧ Good w n x') :
    Rel r n w (l ++ [x]) (l' ++ [x']) := by
  intro i
  rw [getRel_snoc, getRel_snoc, ← hl]
  split
  · exact h i
  · split
    · exact hx
    · exact zero3 r n w

theorem round_rel {r n w m : Nat} (hn : 1 ≤ n) (hr : r ≤ w)
    {prv prv' : List Nat} (hp : Rel r n w prv prv') :
    ∀ (L : List Rule) (cur cur' : List Nat), (∀ rl ∈ L, Ok r rl) → cur.length = cur'.length →
      Rel r n w cur cur' →
      Rel r n w (L.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur)
        (L.foldl (fun cur rl => cur ++ [evalRule n w m prv' cur rl]) cur') := by
  intro L
  induction L with
  | nil => intro cur cur' _ _ h; exact h
  | cons rl L ih =>
    intro cur cur' hok hl h
    simp only [List.foldl_cons]
    apply ih
    · intro x hx; exact hok x (List.mem_cons_of_mem _ hx)
    · simp [hl]
    · exact Rel_snoc hl h (step hn hr hp h rl (hok rl List.mem_cons_self))

theorem Rel_nil (r n w : Nat) : Rel r n w [] [] := by
  intro i; unfold getRel; simp only [List.getD_nil]; exact zero3 r n w

theorem iter_rel {r n w m : Nat} (hn : 1 ≤ n) (hr : r ≤ w)
    (T : List Rule) (hok : ∀ rl ∈ T, Ok r rl) :
    ∀ k (s s' : List Nat), Rel r n w s s' → Rel r n w (iter n r m T k s) (iter n w m T k s') := by
  intro k
  induction k with
  | zero => intro s s' h; exact h
  | succ k ih =>
    intro s s' h
    simp only [iter]
    apply ih
    exact round_rel hn hr h T [] [] hok rfl (Rel_nil r n w)

theorem wf_ok (r d : Nat) (o : Bool) : ∀ (T : List Rule) (j : Nat), wfAux r d o j T = true →
    ∀ rl ∈ T, Ok r rl := by
  intro T
  induction T with
  | nil => intro j _ rl h; simp at h
  | cons x T ih =>
    intro j h rl hm
    unfold wfAux at h
    rw [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with he | he
    · subst he
      have h1 := h.1
      cases rl <;> simp_all [Ok] <;> tauto
    · exact ih _ h.2 rl he

theorem map_zero_rel (r n w : Nat) (T : List Rule) :
    Rel r n w (T.map fun _ => 0) (T.map fun _ => 0) := by
  have hz : ∀ i, getRel (T.map fun _ => (0 : Nat)) i = 0 := by
    intro i; unfold getRel
    rw [List.getD_eq_getElem?_getD]; simp
  intro i; rw [hz]; exact zero3 r n w

theorem full_iff {r n w : Nat} (hG : Good r n w) :
    w = 2 ^ (n ^ r) - 1 ↔ ∀ t, t < n ^ r → w.testBit t = true := by
  constructor
  · intro h t ht; subst h; simp [Nat.testBit_two_pow_sub_one, ht]
  · intro h
    apply Nat.eq_of_testBit_eq; intro t
    rw [Nat.testBit_two_pow_sub_one]
    by_cases ht : t < n ^ r
    · simp [ht, h t ht]
    · simp only [ht, decide_false]; exact hG t (by omega)

theorem wf_widen (r w d : Nat) (hr : r ≤ w) (o : Bool) : ∀ j T,
    wfAux r d o j T = true → wfAux w d true j T = true
  | _, [], _ => rfl
  | j, rl::T, h => by
    simp only [wfAux, Bool.and_eq_true] at h ⊢
    refine ⟨?_,wf_widen r w d hr o _ _ h.2⟩
    have hx := h.1
    cases rl <;> simp_all <;> omega
theorem well_widen {r w o T} (hr : r ≤ w) (ht : WellFormed r o T = true) :
    WellFormed w true T = true := by
  simp only [WellFormed,Bool.and_eq_true] at ht ⊢
  exact ⟨ht.1,wf_widen r w _ hr o _ _ ht.2⟩
theorem state_full {r w n m o T} (hr : r ≤ w) (hn : 1 ≤ n) (ht : WellFormed r o T = true) (k i : Nat) :
    (getRel (iter n w m T k (T.map fun _ => 0)) i == 2^(n^w)-1) =
    (getRel (iter n r m T k (T.map fun _ => 0)) i == 2^(n^r)-1) := by
  simp only [WellFormed,Bool.and_eq_true] at ht
  have hw := ht.2
  obtain ⟨hc,hg,hg'⟩ := iter_rel (m:=m) hn hr T (wf_ok r _ o T 0 hw) k _ _ (map_zero_rel r n w T) i
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq]
  rw [full_iff hg',full_iff hg]
  constructor
  · intro h t htr
    exact (hc t t htr (lt_of_lt_of_le htr (Nat.pow_le_pow_right hn hr)) (fun _ _ _ => rfl)).trans
      (h _ (lt_of_lt_of_le htr (Nat.pow_le_pow_right hn hr)))
  · intro h u hu
    let g := dig n u
    have hg0 : ∀ c, 1 ≤ c → c ≤ r → g c < n := fun _ _ _ => Nat.mod_lt _ hn
    obtain ⟨hbr,hbits⟩ := bld_spec hn g hg0 r le_rfl
    exact (hc _ u hbr hu hbits).symm.trans (h _ hbr)
end PEqualNP.Outside.L_lib_24639.Wide

namespace PEqualNP.Outside.L_lib_24639.Clock
open PEqualNP.UniformTemplate
open PEqualNP.Outside.L_lib_24639
def deps : Rule → Nat
  | .and a b | .or a b => max a b
  | .not a | .ex _ a => a
  | _ => 0

theorem rl_len {w : Nat} (n m : Nat) (ls : List Rule) (p : List Nat) : (PEqualNP.UniformTemplate.round n w m ls p).length = ls.length := by
  induction ls using List.reverseRecOn with
  | nil => rfl
  | append_singleton ls r ih => simpa [PEqualNP.UniformTemplate.round,List.foldl_append] using ih

theorem keep {a : List Nat} (b : List Nat) {i : Nat} (hi : i-1 < a.length) :
    getRel (a++b) i = getRel a i := by
  simp [getRel, List.getD_eq_getElem?_getD,List.getElem?_append_left hi]

def positiveReads : Rule → Prop
  | .and a b | .or a b => 0 < a ∧ 0 < b
  | .not a | .ex _ a => 0 < a
  | _ => True
theorem extendEval {n m w} (p a b : List Nat) (r : Rule) (h : deps r ≤ a.length)
    (hp : positiveReads r) : evalRule n w m p (a++b) r = evalRule n w m p a r := by
  cases r <;> simp only [deps,positiveReads,max_le_iff] at h hp <;>
    simp only [evalRule] <;> try rfl
  all_goals simp (disch := omega) only [keep (a:=a) b]

theorem rule_read {n m w : Nat} (ls : List Rule) (p : List Nat) {i : Nat} {r : Rule}
    (atI : ls[i]? = some r) (hd : deps r ≤ i) (hp : positiveReads r) :
    getRel (PEqualNP.UniformTemplate.round n w m ls p) (i+1) = evalRule n w m p (PEqualNP.UniformTemplate.round n w m ls p) r := by
  induction ls using List.reverseRecOn with
  | nil => simp at atI
  | append_singleton ls new ih =>
    let s := PEqualNP.UniformTemplate.round n w m ls p
    change getRel (PEqualNP.UniformTemplate.round n w m (ls++[new]) p) _ = _
    have eqs : PEqualNP.UniformTemplate.round n w m (ls++[new]) p = s ++ [evalRule n w m p s new] := by simp [s,PEqualNP.UniformTemplate.round,List.foldl_append]
    rw [eqs]
    by_cases hi : i < ls.length
    · rw [List.getElem?_append_left hi] at atI
      have hs : i < s.length := by simpa [s,rl_len] using hi
      rw [keep _ (by omega),extendEval _ _ _ _ (by omega) hp]
      exact ih atI
    · rw [List.getElem?_append_right (Nat.le_of_not_gt hi)] at atI
      have hl : i = ls.length := by
        by_contra hn
        have : [new][i-ls.length]? = none := List.getElem?_eq_none (by simp; omega)
        simp_all
      subst i
      simp at atI
      subst r
      have hs : s.length = ls.length := rl_len _ _ _ _
      rw [extendEval _ _ _ _ (by omega) hp]
      simp [getRel,List.getD_eq_getElem?_getD,List.getElem?_append_right (show s.length ≤ ls.length by omega),← hs]

abbrev run (n w m : Nat) (K : List Rule) (k : Nat) := iter n w m K k (K.map fun _ => 0)
theorem run_succ (n w m : Nat) (K : List Rule) (k : Nat) :
    run n w m K (k+1) = PEqualNP.UniformTemplate.round n w m K (run n w m K k) :=
  Gate.iter_succ_eq_round ..
theorem run0 (n w m : Nat) (K : List Rule) (i : Nat) : getRel (run n w m K 0) i = 0 := by
  simp [run,iter,getRel,List.getD_eq_getElem?_getD]
theorem prefix_take {n w m : Nat} {K : List Rule} (B : List Rule) (hk : WellFormed w true K = true) (k : Nat) :
    (run n w m (K++B) k).take K.length = run n w m K k := by
  induction k with
  | zero => simp [run,iter]
  | succ k ih =>
    rw [run_succ, run_succ]
    let p := run n w m (K++B) k
    let c := PEqualNP.UniformTemplate.round n w m K p
    obtain ⟨tail,ht,_⟩ := Gate.foldl_step_append n w m p B c
    have hh : PEqualNP.UniformTemplate.round n w m (K++B) p = c ++ tail := by unfold PEqualNP.UniformTemplate.round; rw [List.foldl_append]; exact ht
    change (PEqualNP.UniformTemplate.round n w m (K++B) p).take K.length = _
    rw [hh,show K.length = c.length from (rl_len n m K p).symm,List.take_left]
    apply Gate.foldl_round_eq_of_prev
    intro i hi
    simp only [WellFormed,Bool.and_eq_true] at hk
    obtain ⟨hp,hl⟩ := Gate.wfAux_prev_bound w K.length true 0 K hk.2 i hi
    rw [← ih,Gate.getRel_take _ _ _ hp hl]
theorem prefix_read {n w m : Nat} {K : List Rule} (B : List Rule) (hk : WellFormed w true K = true)
    (k i : Nat) (hp : 1 ≤ i) (hl : i ≤ K.length) :
    getRel (run n w m (K++B) k) i = getRel (run n w m K k) i := by
  rw [← prefix_take (n:=n) (m:=m) B hk k, Gate.getRel_take _ _ _ hp hl]
theorem wf_extend {w : Nat} {K B : List Rule} (hk : WellFormed w true K = true)
    (hb : wfAux w (K++B).length true K.length B = true) : WellFormed w true (K++B) = true := by
  simp only [WellFormed,Bool.and_eq_true] at hk ⊢
  refine ⟨?_,?_⟩
  · cases K <;> simp_all
  · rw [Gate.wfAux_append]; simp only [Bool.and_eq_true,Nat.zero_add]
    exact ⟨Gate.wfAux_mono_d _ _ (by simp) _ _ hk.2,hb⟩
theorem length_pos {w : Nat} {K : List Rule} (hk : WellFormed w true K = true) : 0<K.length := by
  cases K <;> simp_all [WellFormed]
theorem block_read {n w m k : Nat} (K B : List Rule) (j : Nat) (rl : Rule)
    (atJ : B[j]? = some rl) (hd : deps rl ≤ K.length+j) (hp : positiveReads rl) :
    getRel (run n w m (K++B) (k+1)) (K.length+j+1) =
    evalRule n w m (run n w m (K++B) k) (run n w m (K++B) (k+1)) rl := by
  rw [run_succ]
  apply rule_read _ _ ?_ hd hp
  rw [List.getElem?_append_right (by omega)]; simpa using atJ

noncomputable def mask (n w : Nat) (P : Nat → Nat → Prop) : Nat := by
  classical
  exact maskOf (n^w) (fun t => decide (P (dig n t 1) (dig n t 2)))
abbrev Val (n w : Nat) (z : Nat) (P : Nat → Nat → Prop) := z = mask n w P

theorem bit_mask (n w t : Nat) (P : Nat → Nat → Prop) :
    (mask n w P).testBit t = true ↔ t < n^w ∧ P (dig n t 1) (dig n t 2) := by
  classical
  simp [mask,Wide.tbMask]
theorem val_iff {n w z : Nat} {P : Nat → Nat → Prop} :
    Val n w z P ↔ ∀ t, z.testBit t = true ↔ t < n^w ∧ P (dig n t 1) (dig n t 2) := by
  constructor
  · rintro rfl t; exact bit_mask ..
  · intro h; apply Nat.eq_of_testBit_eq; intro t; apply Bool.eq_iff_iff.mpr
    exact (h _).trans (bit_mask ..).symm
theorem Val.congr {n w z : Nat} {P Q : Nat → Nat → Prop} (h : Val n w z P) (hn : 0<n)
    (e : ∀ x y, x<n → y<n → (P x y ↔ Q x y)) : Val n w z Q := by
  apply val_iff.mpr; intro t
  rw [val_iff.mp h t,e (dig n t 1) (dig n t 2) (Nat.mod_lt _ hn) (Nat.mod_lt _ hn)]
theorem val_zero (n w : Nat) : Val n w 0 (fun _ _ => False) := by
  apply val_iff.mpr; simp
theorem val_uniform {n w z : Nat} {p : Prop} [Decidable p] (h : Val n w z (fun _ _ => p)) :
    z = if p then 2^(n^w)-1 else 0 := by
  apply Nat.eq_of_testBit_eq; intro t; apply Bool.eq_iff_iff.mpr
  rw [val_iff.mp h]; by_cases hp : p <;> simp [hp,Nat.testBit_two_pow_sub_one]
theorem val_and {n w a b : Nat} {P Q : Nat → Nat → Prop} (h : Val n w a P) (j : Val n w b Q) :
    Val n w (a &&& b) (fun x y => P x y ∧ Q x y) := by
  apply val_iff.mpr; intro t; simp only [Nat.testBit_and,Bool.and_eq_true,val_iff.mp h,val_iff.mp j]; tauto
theorem val_or {n w a b : Nat} {P Q : Nat → Nat → Prop} (h : Val n w a P) (j : Val n w b Q) :
    Val n w (a ||| b) (fun x y => P x y ∨ Q x y) := by
  apply val_iff.mpr; intro t; simp only [Nat.testBit_or,Bool.or_eq_true,val_iff.mp h,val_iff.mp j]; tauto
theorem val_not {n w a : Nat} {P : Nat → Nat → Prop} (h : Val n w a P) :
    Val n w ((2^(n^w)-1) ^^^ a) (fun x y => ¬ P x y) := by
  apply val_iff.mpr; intro t
  have H := val_iff.mp h t
  by_cases ht : t<n^w <;> cases ha : a.testBit t <;> simp_all [Nat.testBit_xor,Nat.testBit_two_pow_sub_one]
theorem val_eq (n w : Nat) : Val n w (maskOf (n^w) (fun t => dig n t 1 == dig n t 2)) (fun x y => x=y) := by
  apply val_iff.mpr; simp [Wide.tbMask]
theorem val_tt (n w : Nat) : Val n w (maskOf (n^w) (fun t => dig n t 1 == dig n t 1)) (fun _ _ => True) := by
  apply val_iff.mpr; simp [Wide.tbMask]
theorem val_lt (n w : Nat) : Val n w (maskOf (n^w) (fun t => decide (dig n t 1 < dig n t 2))) (fun x y => x<y) := by
  apply val_iff.mpr; simp [Wide.tbMask]
theorem val_ex {n w z i : Nat} {P : Nat → Nat → Prop} (hn : 0<n) (hw : 2≤w)
    (hi : i=1 ∨ i=2) (h : Val n w z P) :
    Val n w (maskOf (n^w) (fun t => (List.range n).any fun v => z.testBit (setDig n t i v)))
      (fun x y => ∃ v, v<n ∧ P (if i=1 then v else x) (if i=2 then v else y)) := by
  apply val_iff.mpr; intro t
  simp only [Wide.tbMask,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,List.mem_range]
  apply and_congr_right; intro ht
  apply exists_congr; intro v; apply and_congr_right; intro hv
  rw [val_iff.mp h, and_iff_right (Wide.setDig_lt hn (by omega) (by omega) hv ht)]
  rcases hi with rfl|rfl <;> simp [Wide.dig_setDig hn _ _ hv]
end PEqualNP.Outside.L_lib_24639.Clock

namespace PEqualNP.Outside.L_lib_24639.Clock
open PEqualNP.UniformTemplate

def digitBlock (b : Nat) : List Rule := [
  Rule.prev (b+16),
  Rule.not (b+1),
  Rule.lt 1 2,
  Rule.and (b+2) (b+3),
  Rule.ex 1 (b+4),
  Rule.not (b+5),
  Rule.ex 2 (b+5),
  Rule.not (b+7),
  Rule.and b (b+7),
  Rule.and (b+9) (b+6),
  Rule.eq 1 2,
  Rule.and (b+10) (b+11),
  Rule.ex 2 (b+12),
  Rule.not b,
  Rule.and (b+14) (b+1),
  Rule.or (b+15) (b+13),
  Rule.and b (b+8)]

theorem digit_len (b : Nat) : (digitBlock b).length = 17 := rfl
theorem digit_wf {w : Nat} {K : List Rule} (hw : 2≤w) (hk : WellFormed w true K = true) :
    WellFormed w true (K++digitBlock K.length) = true := by
  apply wf_extend hk
  have hb := length_pos hk
  rw [List.length_append,digit_len]
  simp only [digitBlock,wfAux,Bool.and_eq_true,
    decide_eq_true_eq,Bool.true_and,Bool.and_true]
  omega
theorem digit_step {n w m k d : Nat} {K : List Rule} (hn : 0<n) (hw : 2≤w) (hk : WellFormed w true K = true)
    (hd : d<n) (p : Prop)
    (hp : Val n w (getRel (run n w m (K++digitBlock K.length) k) (K.length+16)) (fun x _ => x<d))
    (hc : Val n w (getRel (run n w m K (k+1)) K.length) (fun _ _ => p)) :
    Val n w (getRel (run n w m (K++digitBlock K.length) (k+1)) (K.length+16))
      (fun x _ => (¬p ∧ x<d) ∨ ((p ∧ d+1<n) ∧ x≤d)) ∧
    Val n w (getRel (run n w m (K++digitBlock K.length) (k+1)) (K.length+17))
      (fun _ _ => p ∧ n≤d+1) := by
  have hb := length_pos hk
  let c := run n w m (K++digitBlock K.length) (k+1)
  have hc' : Val n w (getRel c K.length) (fun _ _ => p) := by
    dsimp only [c]; rw [prefix_read _ hk _ _ hb le_rfl]; exact hc
  have h1 : Val n w (getRel c (K.length+1)) (fun x y => x<d) := by
    dsimp only [c]
    rw [block_read K (digitBlock K.length) 0 (Rule.prev (K.length+16)) rfl (by simp [deps] <;> omega) (by simp [positiveReads] <;> omega)]
    exact hp
  have h2 : Val n w (getRel c (K.length+2)) (fun x y => ¬x<d) := by
    dsimp only [c]
    rw [block_read K (digitBlock K.length) 1 (Rule.not (K.length+1)) rfl (by simp [deps] <;> omega) (by simp [positiveReads] <;> omega)]
    exact val_not h1
  have h3 : Val n w (getRel c (K.length+3)) (fun x y => x<y) := by
    dsimp only [c]
    rw [block_read K (digitBlock K.length) 2 (Rule.lt 1 2) rfl (by simp [deps] <;> omega) (by simp [positiveReads] <;> omega)]
    exact val_lt n w
  have h4 : Val n w (getRel c (K.length+4)) (fun x y => ¬x<d ∧ x<y) := by
    dsimp only [c]
    rw [block_read K (digitBlock K.length) 3 (Rule.and (K.length+2) (K.length+3)) rfl (by simp [deps] <;> omega) (by simp [positiveReads] <;> omega)]
    exact val_and h2 h3
  have h5 : Val n w (getRel c (K.length+5)) (fun x y => d<y) := by
    dsimp only [c]
    rw [block_read K (digitBlock K.length) 4 (Rule.ex 1 (K.length+4)) rfl (by simp [deps] <;> omega) (by simp [positiveReads] <;> omega)]
    apply Val.congr (val_ex hn hw (Or.inl rfl) h4) hn
    intro x y hx hy
    simp only [ite_true,show ¬(1:Nat)=2 by decide,ite_false]
    constructor
    · rintro ⟨v,hv,hv1,hv2⟩; omega
    · intro h; exact ⟨d,hd,by omega,h⟩
  have h6 : Val n w (getRel c (K.length+6)) (fun x y => y≤d) := by
    dsimp only [c]
    rw [block_read K (digitBlock K.length) 5 (Rule.not (K.length+5)) rfl (by simp [deps] <;> omega) (by simp [positiveReads] <;> omega)]
    apply Val.congr (val_not h5) hn
    intro x y hx hy
    omega
  have h7 : Val n w (getRel c (K.length+7)) (fun x y => d+1<n) := by
    dsimp only [c]
    rw [block_read K (digitBlock K.length) 6 (Rule.ex 2 (K.length+5)) rfl (by simp [deps] <;> omega) (by simp [positiveReads] <;> omega)]
    apply Val.congr (val_ex hn hw (Or.inr rfl) h5) hn
    intro x y hx hy
    simp only [ite_true,show ¬(2:Nat)=1 by decide,ite_false]
    constructor
    · rintro ⟨v,hv,hv1⟩; omega
    · intro h; exact ⟨d+1,h,by omega⟩
  have h8 : Val n w (getRel c (K.length+8)) (fun x y => n≤d+1) := by
    dsimp only [c]
    rw [block_read K (digitBlock K.length) 7 (Rule.not (K.length+7)) rfl (by simp [deps] <;> omega) (by simp [positiveReads] <;> omega)]
    apply Val.congr (val_not h7) hn
    intro x y hx hy
    omega
  have h9 : Val n w (getRel c (K.length+9)) (fun x y => p ∧ d+1<n) := by
    dsimp only [c]
    rw [block_read K (digitBlock K.length) 8 (Rule.and K.length (K.length+7)) rfl (by simp [deps] <;> omega) (by simp [positiveReads] <;> omega)]
    exact val_and hc' h7
  have h10 : Val n w (getRel c (K.length+10)) (fun x y => (p ∧ d+1<n) ∧ y≤d) := by
    dsimp only [c]
    rw [block_read K (digitBlock K.length) 9 (Rule.and (K.length+9) (K.length+6)) rfl (by simp [deps] <;> omega) (by simp [positiveReads] <;> omega)]
    exact val_and h9 h6
  have h11 : Val n w (getRel c (K.length+11)) (fun x y => x=y) := by
    dsimp only [c]
    rw [block_read K (digitBlock K.length) 10 (Rule.eq 1 2) rfl (by simp [deps] <;> omega) (by simp [positiveReads] <;> omega)]
    exact val_eq n w
  have h12 : Val n w (getRel c (K.length+12)) (fun x y => ((p ∧ d+1<n) ∧ y≤d) ∧ x=y) := by
    dsimp only [c]
    rw [block_read K (digitBlock K.length) 11 (Rule.and (K.length+10) (K.length+11)) rfl (by simp [deps] <;> omega) (by simp [positiveReads] <;> omega)]
    exact val_and h10 h11
  have h13 : Val n w (getRel c (K.length+13)) (fun x y => (p ∧ d+1<n) ∧ x≤d) := by
    dsimp only [c]
    rw [block_read K (digitBlock K.length) 12 (Rule.ex 2 (K.length+12)) rfl (by simp [deps] <;> omega) (by simp [positiveReads] <;> omega)]
    apply Val.congr (val_ex hn hw (Or.inr rfl) h12) hn
    intro x y hx hy
    simp only [ite_true,show ¬(2:Nat)=1 by decide,ite_false]
    constructor
    · rintro ⟨v,hv,⟨hh,hv'⟩,rfl⟩; exact ⟨hh,hv'⟩
    · intro h; exact ⟨x,hx,h,rfl⟩
  have h14 : Val n w (getRel c (K.length+14)) (fun x y => ¬p) := by
    dsimp only [c]
    rw [block_read K (digitBlock K.length) 13 (Rule.not K.length) rfl (by simp [deps] <;> omega) (by simp [positiveReads] <;> omega)]
    exact val_not hc'
  have h15 : Val n w (getRel c (K.length+15)) (fun x y => ¬p ∧ x<d) := by
    dsimp only [c]
    rw [block_read K (digitBlock K.length) 14 (Rule.and (K.length+14) (K.length+1)) rfl (by simp [deps] <;> omega) (by simp [positiveReads] <;> omega)]
    exact val_and h14 h1
  have h16 : Val n w (getRel c (K.length+16)) (fun x y => (¬p ∧ x<d) ∨ ((p ∧ d+1<n) ∧ x≤d)) := by
    dsimp only [c]
    rw [block_read K (digitBlock K.length) 15 (Rule.or (K.length+15) (K.length+13)) rfl (by simp [deps] <;> omega) (by simp [positiveReads] <;> omega)]
    exact val_or h15 h13
  have h17 : Val n w (getRel c (K.length+17)) (fun x y => p ∧ n≤d+1) := by
    dsimp only [c]
    rw [block_read K (digitBlock K.length) 16 (Rule.and K.length (K.length+8)) rfl (by simp [deps] <;> omega) (by simp [positiveReads] <;> omega)]
    exact val_and hc' h8
  exact ⟨h16,h17⟩

theorem digit_count (n B k : Nat) (hn : 0<n) (x : Nat) :
    ((¬(B ∣ k+1) ∧ x<(k/B)%n) ∨ ((B ∣ k+1 ∧ (k/B)%n+1<n) ∧ x≤(k/B)%n)) ↔
     x<((k+1)/B)%n := by
  have hd := Nat.mod_lt (k/B) hn
  rw [Nat.succ_div]
  by_cases hp : B ∣ k+1
  · simp only [hp,ite_true,not_true_eq_false, false_and, false_or,true_and]
    rw [← Nat.mod_add_mod]
    by_cases h : k/B%n+1<n
    · rw [Nat.mod_eq_of_lt h]; omega
    · have he : k/B%n+1=n := by omega
      rw [he,Nat.mod_self]; omega
  · simp [hp]
theorem digit_tick (n B k : Nat) (hn : 0<n) :
    (B ∣ k+1 ∧ n≤(k/B)%n+1) ↔ B*n ∣ k+1 := by
  by_cases hp : B ∣ k+1
  · simp only [hp,true_and,← Nat.dvd_div_iff_mul_dvd hp, Nat.succ_div_of_dvd hp]
    rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_mod]
    have hd := Nat.mod_lt (k/B) hn
    by_cases h : k/B%n+1<n
    · rw [Nat.mod_eq_of_lt h]; omega
    · have he : k/B%n+1=n := by omega
      rw [he,Nat.mod_self]; omega
  · simp only [hp,false_and,false_iff]
    exact fun h => hp (dvd_trans (dvd_mul_right _ _) h)
end PEqualNP.Outside.L_lib_24639.Clock

namespace PEqualNP.Outside.L_lib_24639.Clock
open PEqualNP.UniformTemplate

def wheel : Nat → List Rule
  | 0 => [.eq 1 1]
  | j+1 => wheel j ++ digitBlock (wheel j).length
theorem wheel_len (j : Nat) : (wheel j).length = 1+17*j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [wheel,List.length_append,digit_len,ih]; omega
theorem wheel_wf {w} (hw : 2≤w) (j : Nat) : WellFormed w true (wheel j) = true := by
  induction j with
  | zero => simp [wheel,WellFormed,wfAux]; omega
  | succ j ih => exact digit_wf hw ih

theorem wheel_spec {w n m : Nat} (hw : 2≤w) (hn : 0<n) (j : Nat) :
    ∀ k, 0<k → Val n w (getRel (run n w m (wheel j) k) (wheel j).length) (fun _ _ => n^j ∣ k) := by
  induction j with
  | zero =>
    intro k hk; obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [run_succ]
    change Val n w (maskOf (n^w) (fun t => dig n t 1 == dig n t 1)) _
    simpa using val_tt n w
  | succ j ih =>
    let K := wheel j
    have hk : WellFormed w true K = true := wheel_wf hw j
    have inv (k : Nat) :
        Val n w (getRel (run n w m (K++digitBlock K.length) k) (K.length+16)) (fun x _ => x < (k/n^j)%n) ∧
        (0<k → Val n w (getRel (run n w m (K++digitBlock K.length) k) (K.length+17)) (fun _ _ => n^(j+1) ∣ k)) := by
      induction k with
      | zero => rw [run0]; exact ⟨by simpa using val_zero n w, by omega⟩
      | succ k prev =>
        obtain ⟨hd,hc⟩ := digit_step hn hw hk (Nat.mod_lt (k/n^j) hn) (n^j ∣ k+1) prev.1 (ih (k+1) (by omega))
        exact ⟨Val.congr hd hn (fun x _ _ _ => digit_count n (n^j) k hn x),
          fun _ => Val.congr hc hn (fun _ _ _ _ => by simpa [pow_succ] using digit_tick n (n^j) k hn)⟩
    intro k hk'
    simpa only [wheel,List.length_append,digit_len,K] using (inv k).2 hk'
end PEqualNP.Outside.L_lib_24639.Clock

namespace PEqualNP.Outside.L_lib_24639.Clock
open PEqualNP.UniformTemplate

def latch (z b j : Nat) : List Rule :=
  [if j=0 then .eq 1 1 else .prev b, .prev (b+4), .and z (b+1), .or (b+2) (b+3)]
theorem latch_len (z b j : Nat) : (latch z b j).length = 4 := rfl
def stages (P : List Rule) : Nat → List Rule
  | 0 => P
  | j+1 => stages P j ++ latch P.length (stages P j).length j
theorem stages_len (P : List Rule) (j : Nat) : (stages P j).length = P.length+4*j := by
  induction j with
  | zero => simp [stages]
  | succ j ih => rw [stages,List.length_append,ih,latch_len]; omega
theorem stages_ext (P : List Rule) (j : Nat) : ∃ tail, stages P j = P++tail := by
  induction j with
  | zero => exact ⟨[],by simp [stages]⟩
  | succ j ih =>
    obtain ⟨tail,ht⟩ := ih
    exact ⟨tail++latch P.length (stages P j).length j,by simp only [stages,ht,List.append_assoc]⟩
theorem stages_wf {P w} (hw : 2≤w) (hp : WellFormed w true P = true) (j : Nat) :
    WellFormed w true (stages P j) = true := by
  induction j with
  | zero => exact hp
  | succ j ih =>
    apply wf_extend ih
    have hh := length_pos hp
    have hlen := stages_len P j
    rw [List.length_append,latch_len]
    by_cases hj : j=0 <;> simp only [latch,hj,ite_true,ite_false,wfAux,Bool.and_eq_true,
      decide_eq_true_eq,Bool.true_and,Bool.and_true,stages_len] <;> omega

theorem stage_spec {n w m B : Nat} (hn : 0<n) (hw : 2≤w) (hB : 0<B)
    (P : List Rule) (hp : WellFormed w true P = true)
    (ht : ∀ k, 0<k → Val n w (getRel (run n w m P k) P.length) (fun _ _ => B ∣ k)) :
    ∀ j, 0<j → ∀ k, Val n w (getRel (run n w m (stages P j) k) (stages P j).length) (fun _ _ => j ≤ k/B) := by
  intro j
  induction j with
  | zero => intro hj; omega
  | succ j prev =>
    intro _ k
    let K := stages P j
    let X := latch P.length K.length j
    have hk : WellFormed w true K = true := stages_wf hw hp j
    have hz := length_pos hp
    have hb := length_pos hk
    have hz' : P.length ≤ K.length := by simp [K,stages_len]
    change Val n w (getRel (run n w m (K++X) k) (K++X).length) _
    rw [List.length_append,latch_len]
    induction k with
    | zero => rw [run0]; simpa using val_zero n w
    | succ k ih =>
      let c := run n w m (K++X) (k+1)
      have tick : Val n w (getRel c P.length) (fun _ _ => B ∣ k+1) := by
        dsimp only [c]; rw [prefix_read X hk _ _ hz hz']
        obtain ⟨tail,he⟩ := stages_ext P j
        dsimp only [K]; rw [he,prefix_read tail hp _ _ hz le_rfl]
        exact ht _ (by omega)
      have a : Val n w (getRel c (K.length+1)) (fun _ _ => j≤k/B) := by
        by_cases hj : j=0
        · dsimp only [c]
          rw [block_read K X 0 (.eq 1 1) (by simp [X,latch,hj]) (by simp [deps]) (by simp [positiveReads])]
          simpa [hj,evalRule] using val_tt n w
        · dsimp only [c]
          rw [block_read K X 0 (.prev K.length) (by simp [X,latch,hj]) (by simp [deps]) (by simp [positiveReads])]
          change Val n w (getRel (run n w m (K++X) k) K.length) _
          rw [prefix_read X hk _ _ hb le_rfl]; exact prev (by omega) k
      have b : Val n w (getRel c (K.length+2)) (fun _ _ => j+1≤k/B) := by
        dsimp only [c]
        rw [block_read K X 1 (.prev (K.length+4)) rfl (by simp [deps]) (by simp [positiveReads])]
        exact ih
      have d : Val n w (getRel c (K.length+3)) (fun _ _ => B ∣ k+1 ∧ j≤k/B) := by
        dsimp only [c]
        rw [block_read K X 2 (.and P.length (K.length+1)) rfl
          (by simp [deps]; omega) (by simp [positiveReads]; omega)]
        exact val_and tick a
      change Val n w (getRel (run n w m (K++X) (k+1)) (K.length+4)) _
      rw [block_read K X 3 (.or (K.length+2) (K.length+3)) rfl (by simp [deps]) (by simp [positiveReads])]
      apply Val.congr (val_or b d) hn
      intro x y hx hy
      rw [Nat.succ_div]
      by_cases hh : B ∣ k+1 <;> simp [hh] <;> omega

def clock (r L : Nat) : List Rule :=
  let K := stages (wheel r) L
  K ++ [.prev K.length]
theorem clock_len (r L : Nat) : (clock r L).length = 2+17*r+4*L := by
  simp [clock,stages_len,wheel_len]; omega
theorem clock_wf {w : Nat} (hw : 2≤w) (r L : Nat) : WellFormed w true (clock r L) = true := by
  unfold clock
  have h := stages_wf hw (wheel_wf hw r) L
  apply wf_extend h
  have hl := length_pos h
  simp [wfAux]; omega
theorem clock_spec {w n : Nat} (hw : 2≤w) (hn : 0<n) (r L m k : Nat) (hl : 0<L) :
    getRel (run n w m (clock r L) k) (clock r L).length =
      if k≤L*n^r then 0 else 2^(n^w)-1 := by
  cases k with
  | zero => rw [run0]; simp
  | succ k =>
    let K := stages (wheel r) L
    have hk : WellFormed w true K = true := stages_wf hw (wheel_wf hw r) L
    have hk' := length_pos hk
    have hB : 0<n^r := pow_pos hn _
    have h := stage_spec (m:=m) hn hw hB (wheel r) (wheel_wf hw r) (wheel_spec hw hn r) L hl k
    change getRel (run n w m (K++[.prev K.length]) (k+1)) (K++[Rule.prev K.length]).length = _
    rw [List.length_append]; change getRel _ (K.length+1) = _
    rw [block_read K [.prev K.length] 0 (.prev K.length) rfl (by simp [deps]) (by simp [positiveReads])]
    change getRel (run n w m (K++[.prev K.length]) k) K.length = _
    rw [prefix_read _ hk _ _ hk' le_rfl, val_uniform h]
    simp only [Nat.le_div_iff_mul_le hB]
    split <;> split <;> omega
end PEqualNP.Outside.L_lib_24639.Clock

open PEqualNP.Outside.L_lib_24639

theorem PEqualNP.Outside.L_lib_24639 : (∀ (r : ℕ) (o : Bool) (T : List PEqualNP.UniformTemplate.Rule), PEqualNP.UniformTemplate.WellFormed r o T = true →
  ∃ S : List PEqualNP.UniformTemplate.Rule, PEqualNP.UniformTemplate.WellFormed (max r 2) true S = true ∧ T.length ≤ S.length ∧ S.length ≤ 9 * T.length + 18 * r + 8 ∧
    ∀ n m : ℕ, 1 ≤ n →
      PEqualNP.UniformTemplate.answer n (max r 2) m S = PEqualNP.UniformTemplate.answer n r m T ∧
      ∀ k : ℕ, T.length * n ^ r ≤ k →
        (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n (max r 2) m S k (S.map fun _ => 0)) S.length == 2 ^ (n ^ (max r 2)) - 1) = PEqualNP.UniformTemplate.answer n r m T) := by
  intro r o T hT
  let w := max r 2
  have hwr : r ≤ w := Nat.le_max_left ..
  have hw : 2 ≤ w := Nat.le_max_right ..
  have hwT := Wide.well_widen hwr hT
  have hL := Clock.length_pos hwT
  let K := Clock.clock r T.length
  obtain ⟨S,hs,hlo,hhi,hfreeze⟩ := Gate.main_proof w true K T (Clock.clock_wf hw r T.length) hwT
  refine ⟨S,hs,hlo,?_,?_⟩
  · have hc : K.length = 2+17*r+4*T.length := Clock.clock_len ..
    omega
  · intro n m hn
    let s := T.length*n^r
    have settle (k : Nat) (hk : s≤k) :
        (PEqualNP.UniformTemplate.getRel (Clock.run n w m S k) S.length == 2^(n^w)-1) =
          PEqualNP.UniformTemplate.answer n r m T := by
      have eqk := hfreeze n m s hn (fun j => Clock.clock_spec hw hn r T.length m j hL) k
      rw [Nat.min_eq_right hk] at eqk
      unfold PEqualNP.UniformTemplate.answer
      change (PEqualNP.UniformTemplate.getRel _ S.length == _) = _
      rw [eqk]
      exact Wide.state_full hwr hn hT s T.length
    exact ⟨settle _ (Nat.mul_le_mul hlo (Nat.pow_le_pow_right hn hwr)),settle⟩
