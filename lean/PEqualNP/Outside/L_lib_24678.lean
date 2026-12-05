import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Logic.Function.Basic
import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_24678
open PEqualNP.UniformTemplate

theorem tb_maskOf (N : Nat) (p : Nat → Bool) (t : Nat) :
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

def enc (n x y z : Nat) : Nat := x + n * (y + n * z)

theorem dig_enc1 {n x y z : Nat} (hx : x < n) : dig n (enc n x y z) 1 = x := by
  simp [dig, enc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

theorem div_enc {n x y z : Nat} (hx : x < n) : enc n x y z / n = y + n * z := by
  unfold enc
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hx, Nat.zero_add]

theorem dig_enc2 {n x y z : Nat} (hx : x < n) (hy : y < n) : dig n (enc n x y z) 2 = y := by
  have : dig n (enc n x y z) 2 = (enc n x y z / n) % n := by simp [dig]
  rw [this, div_enc hx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]

theorem dig_enc3 {n x y z : Nat} (hx : x < n) (hy : y < n) (hz : z < n) :
    dig n (enc n x y z) 3 = z := by
  have : dig n (enc n x y z) 3 = (enc n x y z / n / n) % n := by
    simp [dig, Nat.div_div_eq_div_mul, pow_two]
  rw [this, div_enc hx, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hy,
    Nat.zero_add, Nat.mod_eq_of_lt hz]

theorem setDig_enc2 {n x y z : Nat} (v : Nat) (hx : x < n) (hy : y < n) :
    setDig n (enc n x y z) 2 v = enc n x v z := by
  unfold setDig
  rw [dig_enc2 hx hy]
  simp only [enc, show 2 - 1 = 1 from rfl, pow_one]
  have h1 : x + n * (y + n * z) = (x + n * n * z) + y * n := by ring
  have h2 : x + n * (v + n * z) = (x + n * n * z) + v * n := by ring
  rw [h1, h2, Nat.add_sub_cancel]

theorem setDig_enc3 {n x y z : Nat} (v : Nat) (hx : x < n) (hy : y < n) (hz : z < n) :
    setDig n (enc n x y z) 3 v = enc n x y v := by
  unfold setDig
  rw [dig_enc3 hx hy hz]
  simp only [enc, show 3 - 1 = 2 from rfl]
  have h1 : x + n * (y + n * z) = (x + n * y) + z * n ^ 2 := by ring
  have h2 : x + n * (y + n * v) = (x + n * y) + v * n ^ 2 := by ring
  rw [h1, h2, Nat.add_sub_cancel]

theorem enc_lt {n x y z : Nat} (hx : x < n) (hy : y < n) (hz : z < n) : enc n x y z < n ^ 3 := by
  unfold enc
  have h1 : y + n * z ≤ n - 1 + n * (n - 1) := by
    have := Nat.mul_le_mul_left n (show z ≤ n - 1 by omega); omega
  have h2 : x + n * (y + n * z) ≤ n - 1 + n * (n - 1 + n * (n - 1)) := by
    have := Nat.mul_le_mul_left n h1; omega
  have h3 : n - 1 + n * (n - 1 + n * (n - 1)) + 1 = n ^ 3 := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  omega

theorem enc_of_lt {n t : Nat} (ht : t < n ^ 3) :
    ∃ x y z, x < n ∧ y < n ∧ z < n ∧ t = enc n x y z := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at ht
    · exact h
  refine ⟨t % n, t / n % n, t / n / n, Nat.mod_lt _ hn, Nat.mod_lt _ hn, ?_, ?_⟩
  · rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]
    calc t < n ^ 3 := ht
      _ = _ := by ring
  · unfold enc
    have e1 := Nat.mod_add_div t n
    have e2 := Nat.mod_add_div (t / n) n
    rw [e2]; exact e1.symm

abbrev Env (n : Nat) := Nat → Fin n
def pack {n} (e : Env n) := enc n (e 1) (e 2) (e 3)
theorem pack_lt {n} (e : Env n) : pack e < n^3 := enc_lt (e 1).isLt (e 2).isLt (e 3).isLt
theorem digit {n i} (e : Env n) (hi : 1 ≤ i ∧ i ≤ 3) : dig n (pack e) i = (e i).val := by
  obtain ⟨h,h'⟩ := hi
  interval_cases i
  · exact dig_enc1 (e 1).isLt
  · exact dig_enc2 (e 1).isLt (e 2).isLt
  · exact dig_enc3 (e 1).isLt (e 2).isLt (e 3).isLt
theorem repack {n i} (e : Env n) (v : Fin n) (hi : 1 ≤ i ∧ i ≤ 3) :
    setDig n (pack e) i v = pack (Function.update e i v) := by
  obtain ⟨h,h'⟩ := hi
  interval_cases i
  · unfold setDig
    rw [digit e (by decide : 1 ≤ 1 ∧ 1 ≤ 3)]
    simp [pack, enc, Function.update, Nat.add_comm]
  · simpa [pack, Function.update] using setDig_enc2 (z := (e 3).val) v.val (e 1).isLt (e 2).isLt
  · simpa [pack, Function.update] using setDig_enc3 v.val (e 1).isLt (e 2).isLt (e 3).isLt

def deps : Rule → Nat
  | .and a b | .or a b => max a b
  | .not a | .ex _ a => a
  | _ => 0

theorem rl_len (n m : Nat) (ls : List Rule) (p : List Nat) : (round n 3 m ls p).length = ls.length := by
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
theorem extendEval {n m} (p a b : List Nat) (r : Rule) (h : deps r ≤ a.length)
    (hp : positiveReads r) : evalRule n 3 m p (a++b) r = evalRule n 3 m p a r := by
  cases r <;> simp only [deps,positiveReads,max_le_iff] at h hp <;>
    simp only [evalRule] <;> try rfl
  all_goals simp (disch := omega) only [keep (a:=a) b]

theorem rule_read {n m : Nat} (ls : List Rule) (p : List Nat) {i : Nat} {r : Rule}
    (atI : ls[i]? = some r) (hd : deps r ≤ i) (hp : positiveReads r) :
    getRel (round n 3 m ls p) (i+1) = evalRule n 3 m p (round n 3 m ls p) r := by
  induction ls using List.reverseRecOn with
  | nil => simp at atI
  | append_singleton ls new ih =>
    let s := round n 3 m ls p
    change getRel (round n 3 m (ls++[new]) p) _ = _
    have eqs : round n 3 m (ls++[new]) p = s ++ [evalRule n 3 m p s new] := by simp [s,PEqualNP.UniformTemplate.round,List.foldl_append]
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

def Holds {n : Nat} (s : List Nat) (i : Nat) (e : Env n) : Prop :=
  (getRel s i).testBit (pack e) = true

def Sem {n} (m : Nat) (p s : List Nat) (e : Env n) : Rule → Prop
  | .E x y => adj m (e x) (e y) = true
  | .eq x y => e x = e y
  | .lt x y => e x < e y
  | .and i j => Holds s i e ∧ Holds s j e
  | .or i j => Holds s i e ∨ Holds s j e
  | .not i => ¬ Holds s i e
  | .prev i => Holds p i e
  | .ex x i => ∃ v : Fin n, Holds s i (Function.update e x v)
def varsOK : Rule → Prop
  | .E x y | .eq x y | .lt x y => (1 ≤ x ∧ x ≤ 3) ∧ (1 ≤ y ∧ y ≤ 3)
  | .ex x _ => 1 ≤ x ∧ x ≤ 3
  | _ => True

theorem ruleSem {n m : Nat} {rules : List Rule} {p : List Nat} {i : Nat} {r : Rule}
    (atI : rules[i]? = some r) (hd : deps r ≤ i) (hp : positiveReads r) (hv : varsOK r) (e : Env n) :
    Holds (round n 3 m rules p) (i+1) e ↔ Sem m p (round n 3 m rules p) e r := by
  unfold Holds
  rw [rule_read _ _ atI hd hp]
  cases r with
  | E x y => simp [evalRule,Sem,tb_maskOf,pack_lt,digit e hv.1,digit e hv.2]
  | eq x y => simp [evalRule,Sem,tb_maskOf,pack_lt,digit e hv.1,digit e hv.2,Fin.ext_iff]
  | lt x y => simp [evalRule,Sem,tb_maskOf,pack_lt,digit e hv.1,digit e hv.2]
  | and i j => simp [evalRule,Sem,Holds,Nat.testBit_and]
  | or i j => simp [evalRule,Sem,Holds,Nat.testBit_or]
  | not i => simp [evalRule,Sem,Holds,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,pack_lt]
  | prev i => rfl
  | ex x i =>
    simp only [evalRule,Sem,tb_maskOf,pack_lt,decide_true,Bool.true_and,List.any_eq_true,List.mem_range,Holds]
    constructor
    · rintro ⟨v,hv',h⟩
      exact ⟨⟨v,hv'⟩,by simpa only [← repack e (⟨v,hv'⟩ : Fin n) hv] using h⟩
    · rintro ⟨v,h⟩
      exact ⟨v,v.isLt,by rwa [repack e v hv]⟩


def Covers {n} (m : Nat) (a b : Fin n) : Prop :=
  ∀ v : Fin n, adj m v a = true ∨ adj m v b = true ∨ v = a ∨ v = b

def PairP {n} (m : Nat) (a b : Fin n) := Covers m a b ∧ adj m a b = true
def Eligible {n} (m : Nat) (a : Fin n) := ∃ b : Fin n, PairP m a b
def First {n} (P : Fin n → Prop) (a : Fin n) := P a ∧ ¬ ∃ u : Fin n, u < a ∧ P u
def Partner {n} (m : Nat) (b : Fin n) := ∃ a : Fin n, PairP m a b ∧ First (Eligible m) a

def Dom (n m a b : Nat) : Prop :=
  adj m a b = true ∧ ∀ v : Nat, v < n → v ≠ a → v ≠ b → (adj m v a = true ∨ adj m v b = true)
def HasDom (n m a : Nat) := ∃ b : Nat, b < n ∧ Dom n m a b
def PartnerNat (n m b : Nat) := b < n ∧ ∃ a : Nat, a < n ∧ HasDom n m a ∧
  (∀ u : Nat, u < a → ¬ HasDom n m u) ∧ Dom n m a b

theorem pair_iff {n m} (a b : Fin n) : PairP m a b ↔ Dom n m a b := by
  constructor
  · rintro ⟨cover,edge⟩
    refine ⟨edge,?_⟩
    intro v hv hva hvb
    rcases cover ⟨v,hv⟩ with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (hva (congrArg Fin.val h))
    · exact False.elim (hvb (congrArg Fin.val h))
  · rintro ⟨edge,h⟩
    refine ⟨?_,edge⟩
    intro v
    by_cases ha : v = a
    · exact Or.inr (Or.inr (Or.inl ha))
    by_cases hb : v = b
    · exact Or.inr (Or.inr (Or.inr hb))
    rcases h v v.isLt (fun e => ha (Fin.ext e)) (fun e => hb (Fin.ext e)) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

theorem eligible_iff {n m} (a : Fin n) : Eligible m a ↔ HasDom n m a := by
  constructor
  · rintro ⟨b,h⟩
    exact ⟨b,b.isLt,(pair_iff a b).mp h⟩
  · rintro ⟨b,hb,h⟩
    exact ⟨⟨b,hb⟩,(pair_iff a ⟨b,hb⟩).mpr h⟩

theorem first_iff {n} {P : Fin n → Prop} {Q : Nat → Prop}
    (h : ∀ v : Fin n, P v ↔ Q v) (a : Fin n) :
    First P a ↔ Q a ∧ ∀ u : Nat, u < a → ¬ Q u := by
  constructor
  · rintro ⟨ha,hn⟩
    refine ⟨(h a).mp ha,?_⟩
    intro u hu hq
    let b : Fin n := ⟨u,lt_trans hu a.isLt⟩
    exact hn ⟨b,hu,(h b).mpr hq⟩
  · rintro ⟨ha,hn⟩
    refine ⟨(h a).mpr ha,?_⟩
    rintro ⟨b,hb,hp⟩
    exact hn b hb ((h b).mp hp)

theorem partner_iff {n m} (b : Fin n) : Partner m b ↔ PartnerNat n m b := by
  constructor
  · rintro ⟨a,pair,first⟩
    obtain ⟨ha,least⟩ := (first_iff (eligible_iff (m:=m)) a).mp first
    exact ⟨b.isLt,a,a.isLt,ha,least,(pair_iff a b).mp pair⟩
  · rintro ⟨_,a,ha,good,least,pair⟩
    let v : Fin n := ⟨a,ha⟩
    exact ⟨v,(pair_iff v b).mpr pair,(first_iff (eligible_iff (m:=m)) v).mpr ⟨good,least⟩⟩

def program : List Rule := [
  .eq 3 2,
  .eq 3 1,
  .E 3 2,
  .E 3 1,
  .or 1 2,
  .or 3 5,
  .or 4 6,
  .not 7,
  .ex 3 8,
  .not 9,
  .E 2 1,
  .and 10 11,
  .ex 1 12,
  .lt 1 2,
  .or 4 5,
  .or 3 15,
  .not 16,
  .ex 3 17,
  .not 18,
  .E 1 2,
  .and 19 20,
  .ex 2 21,
  .and 14 22,
  .ex 1 23,
  .not 24,
  .and 13 25,
  .and 12 26,
  .ex 2 27,
  .lt 2 1,
  .and 13 29,
  .ex 2 30,
  .not 31,
  .and 22 32,
  .and 21 33,
  .ex 1 34,
  .and 29 35,
  .ex 2 36,
  .not 37,
  .and 28 38
]

theorem round_spec {n} (m : Nat) (p : List Nat) (env : Env n) :
    Holds (round n 3 m program p) 39 env ↔ First (Partner m) (env 1) := by
  classical
  have h1 (e : Env n) : Holds (round n 3 m program p) 1 e ↔ e 3 = e 2 := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 0) (r := .eq 3 2) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem]
  have h2 (e : Env n) : Holds (round n 3 m program p) 2 e ↔ e 3 = e 1 := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 1) (r := .eq 3 1) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem]
  have h3 (e : Env n) : Holds (round n 3 m program p) 3 e ↔ adj m (e 3) (e 2) = true := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 2) (r := .E 3 2) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem]
  have h4 (e : Env n) : Holds (round n 3 m program p) 4 e ↔ adj m (e 3) (e 1) = true := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 3) (r := .E 3 1) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem]
  have h5 (e : Env n) : Holds (round n 3 m program p) 5 e ↔ (e 3 = e 2) ∨ (e 3 = e 1) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 4) (r := .or 1 2) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h1, h2]
  have h6 (e : Env n) : Holds (round n 3 m program p) 6 e ↔ (adj m (e 3) (e 2) = true) ∨ ((e 3 = e 2) ∨ (e 3 = e 1)) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 5) (r := .or 3 5) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h3, h5]
  have h7 (e : Env n) : Holds (round n 3 m program p) 7 e ↔ (adj m (e 3) (e 1) = true) ∨ ((adj m (e 3) (e 2) = true) ∨ ((e 3 = e 2) ∨ (e 3 = e 1))) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 6) (r := .or 4 6) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h4, h6]
  have h8 (e : Env n) : Holds (round n 3 m program p) 8 e ↔ ¬ ((adj m (e 3) (e 1) = true) ∨ ((adj m (e 3) (e 2) = true) ∨ ((e 3 = e 2) ∨ (e 3 = e 1)))) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 7) (r := .not 7) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h7]
  have h9 (e : Env n) : Holds (round n 3 m program p) 9 e ↔ ∃ v9 : Fin n, ¬ ((adj m (v9) (e 1) = true) ∨ ((adj m (v9) (e 2) = true) ∨ ((v9 = e 2) ∨ (v9 = e 1)))) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 8) (r := .ex 3 8) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h8, Function.update]
  have h10 (e : Env n) : Holds (round n 3 m program p) 10 e ↔ Covers m (e 2) (e 1) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 9) (r := .not 9) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp only [Sem, h9, Covers, or_assoc, or_comm, or_left_comm, not_exists, Classical.not_not]
  have h11 (e : Env n) : Holds (round n 3 m program p) 11 e ↔ adj m (e 2) (e 1) = true := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 10) (r := .E 2 1) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem]
  have h12 (e : Env n) : Holds (round n 3 m program p) 12 e ↔ PairP m (e 2) (e 1) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 11) (r := .and 10 11) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h10, h11, PairP]
  have h13 (e : Env n) : Holds (round n 3 m program p) 13 e ↔ Eligible m (e 2) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 12) (r := .ex 1 12) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h12, Function.update, Eligible]
  have h14 (e : Env n) : Holds (round n 3 m program p) 14 e ↔ e 1 < e 2 := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 13) (r := .lt 1 2) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem]
  have h15 (e : Env n) : Holds (round n 3 m program p) 15 e ↔ (adj m (e 3) (e 1) = true) ∨ ((e 3 = e 2) ∨ (e 3 = e 1)) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 14) (r := .or 4 5) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h4, h5]
  have h16 (e : Env n) : Holds (round n 3 m program p) 16 e ↔ (adj m (e 3) (e 2) = true) ∨ ((adj m (e 3) (e 1) = true) ∨ ((e 3 = e 2) ∨ (e 3 = e 1))) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 15) (r := .or 3 15) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h3, h15]
  have h17 (e : Env n) : Holds (round n 3 m program p) 17 e ↔ ¬ ((adj m (e 3) (e 2) = true) ∨ ((adj m (e 3) (e 1) = true) ∨ ((e 3 = e 2) ∨ (e 3 = e 1)))) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 16) (r := .not 16) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h16]
  have h18 (e : Env n) : Holds (round n 3 m program p) 18 e ↔ ∃ v18 : Fin n, ¬ ((adj m (v18) (e 2) = true) ∨ ((adj m (v18) (e 1) = true) ∨ ((v18 = e 2) ∨ (v18 = e 1)))) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 17) (r := .ex 3 17) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h17, Function.update]
  have h19 (e : Env n) : Holds (round n 3 m program p) 19 e ↔ Covers m (e 1) (e 2) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 18) (r := .not 18) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp only [Sem, h18, Covers, or_assoc, or_comm, or_left_comm, not_exists, Classical.not_not]
  have h20 (e : Env n) : Holds (round n 3 m program p) 20 e ↔ adj m (e 1) (e 2) = true := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 19) (r := .E 1 2) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem]
  have h21 (e : Env n) : Holds (round n 3 m program p) 21 e ↔ PairP m (e 1) (e 2) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 20) (r := .and 19 20) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h19, h20, PairP]
  have h22 (e : Env n) : Holds (round n 3 m program p) 22 e ↔ Eligible m (e 1) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 21) (r := .ex 2 21) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h21, Function.update, Eligible]
  have h23 (e : Env n) : Holds (round n 3 m program p) 23 e ↔ (e 1 < e 2) ∧ (Eligible m (e 1)) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 22) (r := .and 14 22) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h14, h22]
  have h24 (e : Env n) : Holds (round n 3 m program p) 24 e ↔ ∃ v24 : Fin n, (v24 < e 2) ∧ (Eligible m (v24)) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 23) (r := .ex 1 23) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h23, Function.update]
  have h25 (e : Env n) : Holds (round n 3 m program p) 25 e ↔ ¬ (∃ v24 : Fin n, (v24 < e 2) ∧ (Eligible m (v24))) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 24) (r := .not 24) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h24]
  have h26 (e : Env n) : Holds (round n 3 m program p) 26 e ↔ First (Eligible m) (e 2) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 25) (r := .and 13 25) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h13, h25, First]
  have h27 (e : Env n) : Holds (round n 3 m program p) 27 e ↔ (PairP m (e 2) (e 1)) ∧ (First (Eligible m) (e 2)) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 26) (r := .and 12 26) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h12, h26]
  have h28 (e : Env n) : Holds (round n 3 m program p) 28 e ↔ Partner m (e 1) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 27) (r := .ex 2 27) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h27, Function.update, Partner]
  have h29 (e : Env n) : Holds (round n 3 m program p) 29 e ↔ e 2 < e 1 := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 28) (r := .lt 2 1) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem]
  have h30 (e : Env n) : Holds (round n 3 m program p) 30 e ↔ (Eligible m (e 2)) ∧ (e 2 < e 1) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 29) (r := .and 13 29) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h13, h29]
  have h31 (e : Env n) : Holds (round n 3 m program p) 31 e ↔ ∃ v31 : Fin n, (Eligible m (v31)) ∧ (v31 < e 1) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 30) (r := .ex 2 30) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h30, Function.update]
  have h32 (e : Env n) : Holds (round n 3 m program p) 32 e ↔ ¬ (∃ v31 : Fin n, (Eligible m (v31)) ∧ (v31 < e 1)) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 31) (r := .not 31) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h31]
  have h33 (e : Env n) : Holds (round n 3 m program p) 33 e ↔ First (Eligible m) (e 1) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 32) (r := .and 22 32) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp only [Sem, h22, h32, First, and_comm]
  have h34 (e : Env n) : Holds (round n 3 m program p) 34 e ↔ (PairP m (e 1) (e 2)) ∧ (First (Eligible m) (e 1)) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 33) (r := .and 21 33) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h21, h33]
  have h35 (e : Env n) : Holds (round n 3 m program p) 35 e ↔ Partner m (e 2) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 34) (r := .ex 1 34) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h34, Function.update, Partner]
  have h36 (e : Env n) : Holds (round n 3 m program p) 36 e ↔ (e 2 < e 1) ∧ (Partner m (e 2)) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 35) (r := .and 29 35) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h29, h35]
  have h37 (e : Env n) : Holds (round n 3 m program p) 37 e ↔ ∃ v37 : Fin n, (v37 < e 1) ∧ (Partner m (v37)) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 36) (r := .ex 2 36) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h36, Function.update]
  have h38 (e : Env n) : Holds (round n 3 m program p) 38 e ↔ ¬ (∃ v37 : Fin n, (v37 < e 1) ∧ (Partner m (v37))) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 37) (r := .not 37) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h37]
  have h39 (e : Env n) : Holds (round n 3 m program p) 39 e ↔ First (Partner m) (e 1) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 38) (r := .and 28 38) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h28, h38, First]
  exact h39 env

theorem iterEnd (n m : Nat) : ∀ k (s : List Nat),
    iter n 3 m program (k+1) s = round n 3 m program (iter n 3 m program k s) := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih => intro s; exact ih (round n 3 m program s)

end PEqualNP.Outside.L_lib_24678

open PEqualNP.UniformTemplate PEqualNP.Outside.L_lib_24678 in
theorem PEqualNP.Outside.L_lib_24678 : (∀ n m k : ℕ, 1 ≤ n → 1 ≤ k →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.eq 3 2, PEqualNP.UniformTemplate.Rule.eq 3 1, PEqualNP.UniformTemplate.Rule.E 3 2, PEqualNP.UniformTemplate.Rule.E 3 1, PEqualNP.UniformTemplate.Rule.or 1 2, PEqualNP.UniformTemplate.Rule.or 3 5, PEqualNP.UniformTemplate.Rule.or 4 6, PEqualNP.UniformTemplate.Rule.not 7, PEqualNP.UniformTemplate.Rule.ex 3 8, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.E 2 1, PEqualNP.UniformTemplate.Rule.and 10 11, PEqualNP.UniformTemplate.Rule.ex 1 12, PEqualNP.UniformTemplate.Rule.lt 1 2, PEqualNP.UniformTemplate.Rule.or 4 5, PEqualNP.UniformTemplate.Rule.or 3 15, PEqualNP.UniformTemplate.Rule.not 16, PEqualNP.UniformTemplate.Rule.ex 3 17, PEqualNP.UniformTemplate.Rule.not 18, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.and 19 20, PEqualNP.UniformTemplate.Rule.ex 2 21, PEqualNP.UniformTemplate.Rule.and 14 22, PEqualNP.UniformTemplate.Rule.ex 1 23, PEqualNP.UniformTemplate.Rule.not 24, PEqualNP.UniformTemplate.Rule.and 13 25, PEqualNP.UniformTemplate.Rule.and 12 26, PEqualNP.UniformTemplate.Rule.ex 2 27, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.and 13 29, PEqualNP.UniformTemplate.Rule.ex 2 30, PEqualNP.UniformTemplate.Rule.not 31, PEqualNP.UniformTemplate.Rule.and 22 32, PEqualNP.UniformTemplate.Rule.and 21 33, PEqualNP.UniformTemplate.Rule.ex 1 34, PEqualNP.UniformTemplate.Rule.and 29 35, PEqualNP.UniformTemplate.Rule.ex 2 36, PEqualNP.UniformTemplate.Rule.not 37, PEqualNP.UniformTemplate.Rule.and 28 38]
  let s : List ℕ := PEqualNP.UniformTemplate.iter n 3 m T k (T.map fun _ => 0)
  let dom : ℕ → ℕ → Prop := fun a b => PEqualNP.UniformTemplate.adj m a b = true ∧
    ∀ v : ℕ, v < n → v ≠ a → v ≠ b → (PEqualNP.UniformTemplate.adj m v a = true ∨ PEqualNP.UniformTemplate.adj m v b = true)
  let hd : ℕ → Prop := fun a => ∃ b : ℕ, b < n ∧ dom a b
  let partner : ℕ → Prop := fun b => b < n ∧ ∃ a : ℕ, a < n ∧ hd a ∧ (∀ u : ℕ, u < a → ¬ hd u) ∧ dom a b
  ∀ t : ℕ, t < n ^ 3 →
    (Nat.testBit (PEqualNP.UniformTemplate.getRel s 39) t = true ↔
      partner (PEqualNP.UniformTemplate.dig n t 1) ∧ ∀ u : ℕ, u < (PEqualNP.UniformTemplate.dig n t 1) → ¬ partner u)) := by
  intro n m k _ hk T s dom hd partner t ht
  change (getRel (iter n 3 m program k (program.map fun _ => 0)) 39).testBit t = true ↔
    PartnerNat n m (dig n t 1) ∧ ∀ u : Nat, u < dig n t 1 → ¬ PartnerNat n m u
  obtain ⟨x,y,z,hx,hy,hz,rfl⟩ := enc_of_lt ht
  let e : Env n := fun i => if i = 1 then ⟨x,hx⟩ else if i = 2 then ⟨y,hy⟩ else ⟨z,hz⟩
  have hp : pack e = enc n x y z := by simp [pack,e]
  obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
  rw [iterEnd,dig_enc1 hx,← hp]
  exact (round_spec m _ e).trans (first_iff (partner_iff (m:=m)) (e 1))
