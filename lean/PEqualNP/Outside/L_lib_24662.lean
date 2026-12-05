import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Logic.Function.Basic
import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_24662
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

def Broken {n} (m : Nat) (x : Fin n) : Prop :=
  ∃ u v : Fin n, adj m u v = true ∧
    ((x ≠ u ∧ ¬ adj m x u = true) ∧ (x ≠ v ∧ ¬ adj m x v = true))

def Good (n m x : Nat) : Prop :=
  ∀ u v : Nat, u < n → v < n → u ≠ x → v ≠ x →
    adj m x u = false → adj m x v = false → adj m u v = false

theorem good_iff {n m} (x : Fin n) : (¬ Broken m x) ↔ Good n m x := by
  constructor
  · intro h u v hu hv hux hvx hxu hxv
    cases he : adj m u v with
    | false => rfl
    | true =>
      exact False.elim (h ⟨⟨u,hu⟩,⟨v,hv⟩,he,
        ⟨fun e => hux (congrArg Fin.val e).symm, by simp [hxu]⟩,
        ⟨fun e => hvx (congrArg Fin.val e).symm, by simp [hxv]⟩⟩)
  · rintro h ⟨u,v,he,⟨hux,hxu⟩,⟨hvx,hxv⟩⟩
    have hh := h u v u.isLt v.isLt
      (fun e => hux (Fin.ext e.symm)) (fun e => hvx (Fin.ext e.symm))
      (by simpa using hxu) (by simpa using hxv)
    simp [he] at hh

def Neighbors (n m x : Nat) : Prop :=
  ∃ a : Nat, a < n ∧ Good n m a ∧ (∀ u : Nat, u < a → ¬ Good n m u) ∧ adj m a x = true

theorem neighbors_iff {n m} (x : Fin n) :
    (∃ a : Fin n, adj m a x = true ∧
      ((¬ Broken m a) ∧ ¬ ∃ b : Fin n, b < a ∧ ¬ Broken m b)) ↔ Neighbors n m x := by
  constructor
  · rintro ⟨a,he,ha,least⟩
    refine ⟨a,a.isLt,(good_iff a).mp ha,?_,he⟩
    intro u hu hgood
    let b : Fin n := ⟨u,lt_trans hu a.isLt⟩
    exact least ⟨b,hu,(good_iff b).mpr hgood⟩
  · rintro ⟨a,ha,good,least,he⟩
    let v : Fin n := ⟨a,ha⟩
    refine ⟨v,he,(good_iff v).mpr good,?_⟩
    rintro ⟨b,hb,goodb⟩
    exact least b hb ((good_iff b).mp goodb)

def program : List Rule := [
  .eq 2 1,
  .not 1,
  .E 2 1,
  .not 3,
  .and 2 4,
  .eq 2 3,
  .not 6,
  .E 2 3,
  .not 8,
  .and 7 9,
  .E 1 3,
  .and 5 10,
  .and 11 12,
  .ex 3 13,
  .ex 1 14,
  .not 15,
  .lt 1 2,
  .eq 1 2,
  .not 18,
  .E 1 2,
  .not 20,
  .and 19 21,
  .eq 1 3,
  .not 23,
  .not 11,
  .and 24 25,
  .and 22 26,
  .and 8 27,
  .ex 3 28,
  .ex 2 29,
  .not 30,
  .and 17 31,
  .ex 1 32,
  .not 33,
  .and 16 34,
  .and 3 35,
  .ex 2 36
]

theorem round_spec {n} (m : Nat) (p : List Nat) (env : Env n) :
    Holds (round n 3 m program p) 37 env ↔ Neighbors n m (env 1) := by
  classical
  have h1 (e : Env n) : Holds (round n 3 m program p) 1 e ↔ e 2 = e 1 := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 0) (r := .eq 2 1) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem]
  have h2 (e : Env n) : Holds (round n 3 m program p) 2 e ↔ ¬ (e 2 = e 1) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 1) (r := .not 1) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h1]
  have h3 (e : Env n) : Holds (round n 3 m program p) 3 e ↔ adj m (e 2) (e 1) = true := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 2) (r := .E 2 1) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem]
  have h4 (e : Env n) : Holds (round n 3 m program p) 4 e ↔ ¬ (adj m (e 2) (e 1) = true) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 3) (r := .not 3) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h3]
  have h5 (e : Env n) : Holds (round n 3 m program p) 5 e ↔ (¬ (e 2 = e 1)) ∧ (¬ (adj m (e 2) (e 1) = true)) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 4) (r := .and 2 4) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h2, h4]
  have h6 (e : Env n) : Holds (round n 3 m program p) 6 e ↔ e 2 = e 3 := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 5) (r := .eq 2 3) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem]
  have h7 (e : Env n) : Holds (round n 3 m program p) 7 e ↔ ¬ (e 2 = e 3) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 6) (r := .not 6) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h6]
  have h8 (e : Env n) : Holds (round n 3 m program p) 8 e ↔ adj m (e 2) (e 3) = true := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 7) (r := .E 2 3) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem]
  have h9 (e : Env n) : Holds (round n 3 m program p) 9 e ↔ ¬ (adj m (e 2) (e 3) = true) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 8) (r := .not 8) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h8]
  have h10 (e : Env n) : Holds (round n 3 m program p) 10 e ↔ (¬ (e 2 = e 3)) ∧ (¬ (adj m (e 2) (e 3) = true)) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 9) (r := .and 7 9) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h7, h9]
  have h11 (e : Env n) : Holds (round n 3 m program p) 11 e ↔ adj m (e 1) (e 3) = true := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 10) (r := .E 1 3) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem]
  have h12 (e : Env n) : Holds (round n 3 m program p) 12 e ↔ ((¬ (e 2 = e 1)) ∧ (¬ (adj m (e 2) (e 1) = true))) ∧ ((¬ (e 2 = e 3)) ∧ (¬ (adj m (e 2) (e 3) = true))) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 11) (r := .and 5 10) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h5, h10]
  have h13 (e : Env n) : Holds (round n 3 m program p) 13 e ↔ (adj m (e 1) (e 3) = true) ∧ (((¬ (e 2 = e 1)) ∧ (¬ (adj m (e 2) (e 1) = true))) ∧ ((¬ (e 2 = e 3)) ∧ (¬ (adj m (e 2) (e 3) = true)))) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 12) (r := .and 11 12) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h11, h12]
  have h14 (e : Env n) : Holds (round n 3 m program p) 14 e ↔ ∃ v14 : Fin n, (adj m (e 1) (v14) = true) ∧ (((¬ (e 2 = e 1)) ∧ (¬ (adj m (e 2) (e 1) = true))) ∧ ((¬ (e 2 = v14)) ∧ (¬ (adj m (e 2) (v14) = true)))) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 13) (r := .ex 3 13) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h13, Function.update]
  have h15 (e : Env n) : Holds (round n 3 m program p) 15 e ↔ Broken m (e 2) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 14) (r := .ex 1 14) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h14, Function.update, Broken]
  have h16 (e : Env n) : Holds (round n 3 m program p) 16 e ↔ ¬ (Broken m (e 2)) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 15) (r := .not 15) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h15]
  have h17 (e : Env n) : Holds (round n 3 m program p) 17 e ↔ e 1 < e 2 := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 16) (r := .lt 1 2) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem]
  have h18 (e : Env n) : Holds (round n 3 m program p) 18 e ↔ e 1 = e 2 := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 17) (r := .eq 1 2) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem]
  have h19 (e : Env n) : Holds (round n 3 m program p) 19 e ↔ ¬ (e 1 = e 2) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 18) (r := .not 18) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h18]
  have h20 (e : Env n) : Holds (round n 3 m program p) 20 e ↔ adj m (e 1) (e 2) = true := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 19) (r := .E 1 2) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem]
  have h21 (e : Env n) : Holds (round n 3 m program p) 21 e ↔ ¬ (adj m (e 1) (e 2) = true) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 20) (r := .not 20) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h20]
  have h22 (e : Env n) : Holds (round n 3 m program p) 22 e ↔ (¬ (e 1 = e 2)) ∧ (¬ (adj m (e 1) (e 2) = true)) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 21) (r := .and 19 21) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h19, h21]
  have h23 (e : Env n) : Holds (round n 3 m program p) 23 e ↔ e 1 = e 3 := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 22) (r := .eq 1 3) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem]
  have h24 (e : Env n) : Holds (round n 3 m program p) 24 e ↔ ¬ (e 1 = e 3) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 23) (r := .not 23) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h23]
  have h25 (e : Env n) : Holds (round n 3 m program p) 25 e ↔ ¬ (adj m (e 1) (e 3) = true) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 24) (r := .not 11) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h11]
  have h26 (e : Env n) : Holds (round n 3 m program p) 26 e ↔ (¬ (e 1 = e 3)) ∧ (¬ (adj m (e 1) (e 3) = true)) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 25) (r := .and 24 25) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h24, h25]
  have h27 (e : Env n) : Holds (round n 3 m program p) 27 e ↔ ((¬ (e 1 = e 2)) ∧ (¬ (adj m (e 1) (e 2) = true))) ∧ ((¬ (e 1 = e 3)) ∧ (¬ (adj m (e 1) (e 3) = true))) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 26) (r := .and 22 26) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h22, h26]
  have h28 (e : Env n) : Holds (round n 3 m program p) 28 e ↔ (adj m (e 2) (e 3) = true) ∧ (((¬ (e 1 = e 2)) ∧ (¬ (adj m (e 1) (e 2) = true))) ∧ ((¬ (e 1 = e 3)) ∧ (¬ (adj m (e 1) (e 3) = true)))) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 27) (r := .and 8 27) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h8, h27]
  have h29 (e : Env n) : Holds (round n 3 m program p) 29 e ↔ ∃ v29 : Fin n, (adj m (e 2) (v29) = true) ∧ (((¬ (e 1 = e 2)) ∧ (¬ (adj m (e 1) (e 2) = true))) ∧ ((¬ (e 1 = v29)) ∧ (¬ (adj m (e 1) (v29) = true)))) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 28) (r := .ex 3 28) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h28, Function.update]
  have h30 (e : Env n) : Holds (round n 3 m program p) 30 e ↔ Broken m (e 1) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 29) (r := .ex 2 29) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h29, Function.update, Broken]
  have h31 (e : Env n) : Holds (round n 3 m program p) 31 e ↔ ¬ (Broken m (e 1)) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 30) (r := .not 30) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h30]
  have h32 (e : Env n) : Holds (round n 3 m program p) 32 e ↔ (e 1 < e 2) ∧ (¬ (Broken m (e 1))) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 31) (r := .and 17 31) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h17, h31]
  have h33 (e : Env n) : Holds (round n 3 m program p) 33 e ↔ ∃ v33 : Fin n, (v33 < e 2) ∧ (¬ (Broken m (v33))) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 32) (r := .ex 1 32) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h32, Function.update]
  have h34 (e : Env n) : Holds (round n 3 m program p) 34 e ↔ ¬ (∃ v33 : Fin n, (v33 < e 2) ∧ (¬ (Broken m (v33)))) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 33) (r := .not 33) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h33]
  have h35 (e : Env n) : Holds (round n 3 m program p) 35 e ↔ (¬ (Broken m (e 2))) ∧ (¬ (∃ v33 : Fin n, (v33 < e 2) ∧ (¬ (Broken m (v33))))) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 34) (r := .and 16 34) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h16, h34]
  have h36 (e : Env n) : Holds (round n 3 m program p) 36 e ↔ (adj m (e 2) (e 1) = true) ∧ ((¬ (Broken m (e 2))) ∧ (¬ (∃ v33 : Fin n, (v33 < e 2) ∧ (¬ (Broken m (v33)))))) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 35) (r := .and 3 35) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h3, h35]
  have h37 (e : Env n) : Holds (round n 3 m program p) 37 e ↔ ∃ v37 : Fin n, (adj m (v37) (e 1) = true) ∧ ((¬ (Broken m (v37))) ∧ (¬ (∃ v33 : Fin n, (v33 < v37) ∧ (¬ (Broken m (v33)))))) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 36) (r := .ex 2 36) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h36, Function.update]
  exact (h37 env).trans (neighbors_iff (env 1))

theorem iterEnd (n m : Nat) : ∀ k (s : List Nat),
    iter n 3 m program (k+1) s = round n 3 m program (iter n 3 m program k s) := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih => intro s; exact ih (round n 3 m program s)

end PEqualNP.Outside.L_lib_24662

open PEqualNP.UniformTemplate PEqualNP.Outside.L_lib_24662 in
theorem PEqualNP.Outside.L_lib_24662 : (∀ n m k : ℕ, 1 ≤ n → 1 ≤ k →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.eq 2 1, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.E 2 1, PEqualNP.UniformTemplate.Rule.not 3, PEqualNP.UniformTemplate.Rule.and 2 4, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.not 6, PEqualNP.UniformTemplate.Rule.E 2 3, PEqualNP.UniformTemplate.Rule.not 8, PEqualNP.UniformTemplate.Rule.and 7 9, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.and 5 10, PEqualNP.UniformTemplate.Rule.and 11 12, PEqualNP.UniformTemplate.Rule.ex 3 13, PEqualNP.UniformTemplate.Rule.ex 1 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.lt 1 2, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.not 18, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 20, PEqualNP.UniformTemplate.Rule.and 19 21, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.not 23, PEqualNP.UniformTemplate.Rule.not 11, PEqualNP.UniformTemplate.Rule.and 24 25, PEqualNP.UniformTemplate.Rule.and 22 26, PEqualNP.UniformTemplate.Rule.and 8 27, PEqualNP.UniformTemplate.Rule.ex 3 28, PEqualNP.UniformTemplate.Rule.ex 2 29, PEqualNP.UniformTemplate.Rule.not 30, PEqualNP.UniformTemplate.Rule.and 17 31, PEqualNP.UniformTemplate.Rule.ex 1 32, PEqualNP.UniformTemplate.Rule.not 33, PEqualNP.UniformTemplate.Rule.and 16 34, PEqualNP.UniformTemplate.Rule.and 3 35, PEqualNP.UniformTemplate.Rule.ex 2 36]
  let s : List ℕ := PEqualNP.UniformTemplate.iter n 3 m T k (T.map fun _ => 0)
  let P : ℕ → Prop := fun x => ∀ u v : ℕ, u < n → v < n → u ≠ x → v ≠ x →
    PEqualNP.UniformTemplate.adj m x u = false → PEqualNP.UniformTemplate.adj m x v = false → PEqualNP.UniformTemplate.adj m u v = false
  let N : ℕ → Prop := fun x => ∃ a : ℕ, a < n ∧ P a ∧ (∀ u : ℕ, u < a → ¬ P u) ∧ PEqualNP.UniformTemplate.adj m a x = true
  ∀ t : ℕ, t < n ^ 3 →
    (Nat.testBit (PEqualNP.UniformTemplate.getRel s 37) t = true ↔
      N (PEqualNP.UniformTemplate.dig n t 1))) := by
  intro n m k _ hk T s P N t ht
  change (getRel (iter n 3 m program k (program.map fun _ => 0)) 37).testBit t = true ↔
    Neighbors n m (dig n t 1)
  obtain ⟨x,y,z,hx,hy,hz,rfl⟩ := enc_of_lt ht
  let e : Env n := fun i => if i = 1 then ⟨x,hx⟩ else if i = 2 then ⟨y,hy⟩ else ⟨z,hz⟩
  have hp : pack e = enc n x y z := by simp [pack,e]
  obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
  rw [iterEnd,dig_enc1 hx,← hp]
  exact round_spec m _ e
