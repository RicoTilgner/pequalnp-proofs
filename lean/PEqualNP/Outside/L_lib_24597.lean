import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Order.Extension.Linear
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Logic.Function.Basic
import PEqualNP.Defs
import Mathlib.Data.Finset.Max

namespace PEqualNP.Outside.L_lib_24597

namespace Pair

private theorem assignment {α : Type} (E : α × Bool → α × Bool → Prop)
    (rev : ∀ x y i j, E (x,i) (y,j) → E (y,!j) (x,!i))
    (ok : ¬ ∃ v, Relation.TransGen E (v,true) (v,false) ∧
      Relation.TransGen E (v,false) (v,true)) :
    ∃ s : α → Bool, ∀ x y i j, E (x,i) (y,j) → s x = i → s y = j := by
  classical
  let pred (p : α × Bool) : Set (α × Bool) := {q | Relation.ReflTransGen E q p}
  let rank (p : α × Bool) := toLinearExtension (pred p)
  have mono {p q} (h : E p q) : rank p ≤ rank q :=
    toLinearExtension.monotone (show pred p ⊆ pred q from fun _ hx => hx.tail h)
  have distinct (x : α) : rank (x,true) ≠ rank (x,false) := by
    intro he
    change pred (x,true) = pred (x,false) at he
    have h₁ : (x,true) ∈ pred (x,false) := he ▸ (show (x,true) ∈ pred (x,true) from .refl)
    have h₂ : (x,false) ∈ pred (x,true) := he.symm ▸ (show (x,false) ∈ pred (x,false) from .refl)
    apply ok ⟨x, ?_, ?_⟩
    · exact (Relation.reflTransGen_iff_eq_or_transGen.mp h₁).resolve_left (by simp)
    · exact (Relation.reflTransGen_iff_eq_or_transGen.mp h₂).resolve_left (by simp)
  let s (x : α) := decide (rank (x,false) < rank (x,true))
  have chosen (x : α) (i : Bool) : s x = i ↔ rank (x,!i) < rank (x,i) := by
    cases i
    · simp [s, lt_iff_le_and_ne, distinct x, (distinct x).symm, not_le]
    · simp [s]
  exact ⟨s, fun x y i j h hs => (chosen y j).2
    (lt_of_lt_of_le (lt_of_le_of_lt (mono (rev x y i j h)) ((chosen x i).1 hs)) (mono h))⟩

private theorem along {α : Type} {E : α → α → Prop} {P : α → Prop}
    (h : ∀ x y, E x y → P x → P y) {x y} (path : Relation.TransGen E x y) :
    P x → P y := by
  induction path with
  | single e => exact h _ _ e
  | tail _ e ih => exact fun hx => h _ _ e (ih hx)

end Pair

open Pair

theorem Pair : (∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (a b : Fin n),
  (∀ u, adj u u = false) → (∀ u v, adj u v = adj v u) → adj a b = true →
  (∀ v, v ≠ a → v ≠ b → (adj a v = true ∨ adj b v = true)) →
  let rest : Fin n → Prop := fun v => v ≠ a ∧ v ≠ b
  let same : Fin n → Fin n → Prop := fun u v =>
    adj a u = adj a v ∧ adj b u = adj b v ∧ ¬ (adj a u = true ∧ adj b u = true)
  let step : Fin n × Bool → Fin n × Bool → Prop := fun p q =>
    rest p.1 ∧ rest q.1 ∧
    ((p.2 = true ∧ q.2 = false ∧ adj p.1 q.1 = true) ∨
     (p.2 = false ∧ q.2 = true ∧
       ((adj p.1 q.1 = true ∧ same p.1 q.1) ∨ (p.1 = q.1 ∧ adj a q.1 = true ∧ adj b q.1 = true))))
  ((∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) ↔
    ¬ ∃ v : Fin n, Relation.TransGen step (v, true) (v, false) ∧ Relation.TransGen step (v, false) (v, true))) := by
  classical
  intro n adj a b loop sym ab seen rest same step
  constructor
  · rintro ⟨c, hc⟩
    let fresh (v : Fin n) := c v ≠ c a ∧ c v ≠ c b
    have cab := hc a b ab
    have unique {u v} (hu : fresh u) (hv : fresh v) : c u = c v := by
      obtain ⟨h₁,h₂⟩ := hu
      obtain ⟨h₃,h₄⟩ := hv
      omega
    let holds (p : Fin n × Bool) := decide (fresh p.1) = p.2
    have sound : ∀ p q, step p q → holds p → holds q := by
      rintro ⟨u,i⟩ ⟨v,j⟩ ⟨ru, _, h⟩
      change decide (fresh u) = i → decide (fresh v) = j
      rcases h with ⟨rfl,rfl,he⟩ | ⟨rfl,rfl,h⟩
      · simp only [decide_eq_true_eq, decide_eq_false_iff_not]
        exact fun hu hv => hc u v he (unique hu hv)
      · simp only [decide_eq_true_eq, decide_eq_false_iff_not]
        rcases h with ⟨he, ha, hb, _⟩ | ⟨huv,ha,hb⟩
        · have huv := hc u v he
          rcases seen u ru.1 ru.2 with hau | hbu
          · have h₁ := hc a u hau
            have h₂ := hc a v (ha ▸ hau)
            unfold fresh
            grind
          · have h₁ := hc b u hbu
            have h₂ := hc b v (hb ▸ hbu)
            unfold fresh
            grind
        · exact fun _ => ⟨(hc a v ha).symm, (hc b v hb).symm⟩
    rintro ⟨v,h₁,h₂⟩
    have hf := along sound h₁
    have ht := along sound h₂
    change decide (fresh v) = true → decide (fresh v) = false at hf
    change decide (fresh v) = false → decide (fresh v) = true at ht
    cases decide (fresh v) <;> simp_all
  · intro ok
    have rev : ∀ x y i j, step (x,i) (y,j) → step (y,!j) (x,!i) := by
      rintro x y i j ⟨rx,ry,h⟩
      refine ⟨ry,rx,?_⟩
      rcases h with ⟨rfl,rfl,he⟩ | ⟨rfl,rfl,h⟩
      · exact Or.inl ⟨rfl,rfl,(sym y x).trans he⟩
      · refine Or.inr ⟨rfl,rfl,?_⟩
        rcases h with ⟨he,ha,hb,hn⟩ | ⟨hxy,ha,hb⟩
        · exact Or.inl ⟨(sym y x).trans he,ha.symm,hb.symm,by rwa [← ha, ← hb]⟩
        · exact Or.inr ⟨hxy.symm,hxy ▸ ha,hxy ▸ hb⟩
    obtain ⟨s,hs⟩ := assignment step rev ok
    have force {x} (rx : rest x) (ha : adj a x = true) (hb : adj b x = true) : s x = true := by
      cases hx : s x with
      | true => rfl
      | false => exact hx.symm.trans (hs x x false true
          ⟨rx,rx,Or.inr ⟨rfl,rfl,Or.inr ⟨rfl,ha,hb⟩⟩⟩ hx)
    let c (v : Fin n) : Fin 3 :=
      if rest v ∧ s v = true then 2 else if adj a v then 1 else 0
    refine ⟨c, ?_⟩
    have ca : c a = 0 := by simp [c, rest, loop]
    have cb : c b = 1 := by simp [c, rest, ab]
    have fromA {v} (he : adj a v = true) : c a ≠ c v := by
      rw [ca]; simp [c, he]; split <;> decide
    have fromB {v} (he : adj b v = true) : c b ≠ c v := by
      by_cases ha : adj a v = true
      · have rx : rest v := ⟨fun e => by simp [e,loop] at ha,
            fun e => by simp [e,loop] at he⟩
        simp [cb,c,rx,force rx ha he]
      · rw [cb]; simp [c,ha]; split <;> decide
    intro u v he
    by_cases ua : u = a
    · subst u; exact fromA he
    by_cases ub : u = b
    · subst u; exact fromB he
    by_cases va : v = a
    · subst v; exact (fromA ((sym a u).trans he)).symm
    by_cases vb : v = b
    · subst v; exact (fromB ((sym b u).trans he)).symm
    have ru : rest u := ⟨ua,ub⟩
    have rv : rest v := ⟨va,vb⟩
    have neg := hs u v true false ⟨ru,rv,Or.inl ⟨rfl,rfl,he⟩⟩
    have pos (h : same u v) := hs u v false true ⟨ru,rv,Or.inr ⟨rfl,rfl,Or.inl ⟨he,h⟩⟩⟩
    have fu := @force u ru
    have fv := @force v rv
    have du := seen u ua ub
    have dv := seen v va vb
    unfold same at pos
    simp only [c,ru,rv,true_and]
    grind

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
def Tag {n : Nat} (s : List Nat) (i : Nat) (P : Env n → Prop) : Prop :=
  ∀ e, Holds s i e ↔ P e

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

open PEqualNP.UniformTemplate
def Dom {n} (m : Nat) (a b : Fin n) : Prop :=
  adj m a b = true ∧ ∀ v : Fin n, adj m a v = true ∨ adj m b v = true
def Least {n} (P : Fin n → Prop) (x : Fin n) : Prop :=
  P x ∧ ¬ ∃ y, y < x ∧ P y
theorem select {n} {P : Fin n → Prop} (h : ∃ x, P x) : ∃ x, Least P x := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter P
  have hs : s.Nonempty := by simpa [s,Finset.Nonempty] using h
  refine ⟨s.min' hs, (Finset.mem_filter.mp (s.min'_mem hs)).2, ?_⟩
  rintro ⟨y,lt,hy⟩
  exact (not_lt_of_ge (s.min'_le y (by simpa [s] using hy))) lt
theorem least_iff {n} {P : Fin n → Prop} {a : Fin n} (ha : Least P a) (x : Fin n) :
    Least P x ↔ x = a := by
  constructor
  · intro hx
    exact le_antisymm (le_of_not_gt (fun h => hx.2 ⟨a,h,ha.1⟩))
      (le_of_not_gt (fun h => ha.2 ⟨x,h,hx.1⟩))
  · rintro rfl; exact ha

def rest {n} (a b x : Fin n) := x ≠ a ∧ x ≠ b
def same {n} (m : Nat) (a b x y : Fin n) :=
  adj m a x = adj m a y ∧ adj m b x = adj m b y ∧ ¬ (adj m a x = true ∧ adj m b x = true)
def tf {n} (m : Nat) (a b x y : Fin n) :=
  rest a b x ∧ rest a b y ∧ adj m x y = true
def ft {n} (m : Nat) (a b x y : Fin n) :=
  rest a b x ∧ rest a b y ∧ ((adj m x y = true ∧ same m a b x y) ∨
    (x = y ∧ adj m a y = true ∧ adj m b y = true))
def edge {n} (m : Nat) (a b : Fin n) (p q : Fin n × Bool) : Prop :=
  rest a b p.1 ∧ rest a b q.1 ∧
  ((p.2 = true ∧ q.2 = false ∧ adj m p.1 q.1 = true) ∨
   (p.2 = false ∧ q.2 = true ∧ ((adj m p.1 q.1 = true ∧ same m a b p.1 q.1) ∨
     (p.1 = q.1 ∧ adj m a q.1 = true ∧ adj m b q.1 = true))))
def reach {V : Type} (D : V → V → Prop) : Nat → V → V → Prop
  | 0, _, _ => False
  | k+1, p, q => reach D k p q ∨ D p q ∨ ∃ z, reach D k p z ∧ D z q
theorem grow {V} {D : V → V → Prop} {j k p q} (h : j ≤ k) (hr : reach D j p q) :
    reach D k p q := by
  induction h with
  | refl => exact hr
  | step _ ih => exact Or.inl ih

theorem complete {V : Type} [Fintype V] (D : V → V → Prop) {K : Nat}
    (hk : Fintype.card (V × V) < K) (p q : V) :
    reach D K p q ↔ Relation.TransGen D p q := by
  classical
  constructor
  · intro h
    clear hk
    induction K generalizing p q with
    | zero => exact False.elim h
    | succ k ih =>
      rcases h with h | h | ⟨z,hz,h⟩
      · exact ih _ _ h
      · exact .single h
      · exact (ih _ _ hz).tail h
  · let S (k : Nat) := Finset.univ.filter (fun z : V × V => reach D k z.1 z.2)
    have sub (k : Nat) : S k ⊆ S (k+1) := by
      intro z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl (Finset.mem_filter.mp hz).2⟩
    obtain ⟨j,hj,fix⟩ : ∃ j, j < K ∧ S j = S (j+1) := by
      by_contra! h
      have hc : ∀ i, i ≤ K → i ≤ (S i).card := by
        intro i
        induction i with
        | zero => simp
        | succ i ih =>
          intro hle
          have sz := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub i,h i (by omega)⟩)
          have := ih (by omega)
          omega
      have := hc K (by omega)
      have := Finset.card_le_univ (S K)
      omega
    have back {x y : V} (h : reach D (j+1) x y) : reach D j x y := by
      have hm : (x,y) ∈ S (j+1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
      rw [← fix] at hm
      exact (Finset.mem_filter.mp hm).2
    intro path
    apply grow (Nat.le_of_lt hj) (D:=D)
    induction path with
    | single h => exact back (Or.inr (Or.inl h))
    | tail _ h ih => exact back (Or.inr (Or.inr ⟨_,ih,h⟩))

private def ternary (color : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => color 0 + 3 * ternary (fun i => color (i + 1)) k

private lemma ternary_lt (color : Nat → Nat) (bound : ∀ i, color i < 3) (k : Nat) :
    ternary color k < 3 ^ k := by
  induction k generalizing color with
  | zero => simp only [ternary, Nat.pow_zero, Nat.zero_lt_one]
  | succ k ih =>
    rw [ternary, Nat.pow_succ]
    have htail := ih (fun i => color (i + 1)) (fun i => bound (i + 1))
    have hfirst := bound 0
    omega

private lemma ternary_digit (color : Nat → Nat) (bound : ∀ i, color i < 3)
    (k u : Nat) (hu : u < k) : dig 3 (ternary color k) (u + 1) = color u := by
  induction k generalizing color u with
  | zero => omega
  | succ k ih =>
    cases u with
    | zero =>
      change (color 0 + 3 * ternary (fun i => color (i + 1)) k) / 1 % 3 = color 0
      rw [Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (bound 0)]
    | succ u =>
      have hdiv : ternary color (k + 1) / 3 = ternary (fun i => color (i + 1)) k := by
        rw [ternary, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (bound 0),
          Nat.zero_add]
      have heq := ih (fun i => color (i + 1)) (fun i => bound (i + 1)) u (by omega)
      unfold dig at heq ⊢
      simp only [Nat.add_sub_cancel] at heq ⊢
      rw [show 3 ^ (u + 1) = 3 * 3 ^ u by rw [Nat.pow_succ, Nat.mul_comm],
        ← Nat.div_div_eq_div_mul, hdiv]
      exact heq

private lemma color_sound (n m : Nat) (color : Nat → Nat) (bound : ∀ i, color i < 3)
    (proper : ∀ x y, x < n → y < n → adj m x y = true → color x ≠ color y) :
    threeCol n m = true := by
  rw [threeCol, List.any_eq_true]
  refine ⟨ternary color n, List.mem_range.mpr (ternary_lt color bound n), ?_⟩
  apply List.all_eq_true.mpr
  intro x hx
  apply List.all_eq_true.mpr
  intro y hy
  have hx' := List.mem_range.mp hx
  have hy' := List.mem_range.mp hy
  rw [ternary_digit color bound n x hx', ternary_digit color bound n y hy']
  cases h : adj m x y with
  | false => rfl
  | true =>
    simp only [Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne]
    exact proper x y hx' hy' h
theorem graphColor (n m : Nat) : threeCol n m = true ↔
    ∃ c : Fin n → Fin 3, ∀ x y : Fin n, adj m x y = true → c x ≠ c y := by
  constructor
  · intro h
    simp only [threeCol,List.any_eq_true,List.all_eq_true,List.mem_range] at h
    obtain ⟨c,_,hc⟩ := h
    refine ⟨fun x => ⟨dig 3 c (x.val+1),Nat.mod_lt _ (by decide)⟩,?_⟩
    intro x y he eq
    have heq := congrArg Fin.val eq
    have hxy := hc x x.isLt y y.isLt
    change dig 3 c (x.val+1) = dig 3 c (y.val+1) at heq
    simp [he,heq] at hxy
  · rintro ⟨c,hc⟩
    let color (i : Nat) := if h : i<n then (c ⟨i,h⟩).val else 0
    apply color_sound n m color
    · intro i; dsimp [color]; split <;> first | exact Fin.isLt _ | decide
    · intro x y hx hy he
      simpa [color,hx,hy,Fin.ext_iff] using hc ⟨x,hx⟩ ⟨y,hy⟩ he

theorem adjS (m u v : Nat) : adj m u v = adj m v u := by
  unfold adj pairIdx
  rw [min_comm,max_comm,bne_comm]
theorem colorPath {n} {m} {a b : Fin n} (h : Dom m a b) :
    threeCol n m = true ↔ ¬ ∃ x, Relation.TransGen (edge m a b) (x,true) (x,false) ∧
      Relation.TransGen (edge m a b) (x,false) (x,true) := by
  rw [graphColor]
  exact PEqualNP.Outside.L_lib_24597.Pair n (fun u v => adj m u v) a b
    (by intro u; simp [adj]) (fun u v => adjS m u v) h.1 (fun v _ _ => h.2 v)

open PEqualNP.UniformTemplate
def program : List Rule := [
  .prev 76,
  .prev 142,
  .prev 150,
  .prev 155,
  .eq 2 3,
  .and 2 5,
  .ex 2 6,
  .E 3 1,
  .E 3 2,
  .E 1 2,
  .or 9 10,
  .not 11,
  .ex 2 12,
  .not 13,
  .and 8 14,
  .ex 1 15,
  .lt 1 3,
  .E 1 3,
  .E 2 3,
  .or 18 19,
  .not 20,
  .ex 3 21,
  .not 22,
  .and 10 23,
  .ex 2 24,
  .and 17 25,
  .ex 1 26,
  .not 27,
  .and 16 28,
  .not 29,
  .lt 2 1,
  .E 2 1,
  .or 19 18,
  .not 33,
  .ex 3 34,
  .not 35,
  .and 32 36,
  .ex 1 37,
  .and 31 38,
  .ex 2 39,
  .not 40,
  .and 25 41,
  .or 10 9,
  .not 43,
  .ex 2 44,
  .not 45,
  .and 18 46,
  .and 42 47,
  .ex 1 48,
  .lt 1 2,
  .and 50 25,
  .ex 1 51,
  .not 52,
  .and 38 53,
  .and 54 37,
  .ex 2 55,
  .and 17 56,
  .ex 1 57,
  .not 58,
  .and 49 59,
  .not 60,
  .and 30 61,
  .not 54,
  .and 42 24,
  .ex 1 64,
  .and 50 56,
  .ex 1 66,
  .not 67,
  .and 65 68,
  .not 69,
  .and 63 70,
  .and 71 9,
  .and 62 72,
  .and 7 73,
  .ex 3 74,
  .or 1 75,
  .and 1 5,
  .ex 2 77,
  .and 42 18,
  .ex 1 79,
  .and 42 10,
  .ex 1 81,
  .and 80 82,
  .not 80,
  .not 82,
  .and 84 85,
  .or 83 86,
  .and 31 65,
  .ex 2 88,
  .not 89,
  .and 56 90,
  .and 91 18,
  .ex 1 92,
  .and 91 10,
  .ex 1 94,
  .and 93 95,
  .not 93,
  .not 95,
  .and 97 98,
  .or 96 99,
  .and 80 93,
  .not 101,
  .and 100 102,
  .and 87 103,
  .and 9 104,
  .eq 3 2,
  .and 82 95,
  .and 106 107,
  .or 105 108,
  .and 71 109,
  .and 62 110,
  .and 78 111,
  .ex 3 112,
  .and 54 32,
  .ex 2 114,
  .and 115 82,
  .not 115,
  .not 82,
  .and 117 118,
  .or 116 119,
  .and 69 32,
  .ex 2 121,
  .and 122 95,
  .not 122,
  .not 95,
  .and 124 125,
  .or 123 126,
  .and 115 122,
  .not 128,
  .and 127 129,
  .and 120 130,
  .not 42,
  .not 91,
  .and 132 133,
  .and 10 131,
  .eq 1 2,
  .and 136 107,
  .or 135 137,
  .and 71 138,
  .and 134 139,
  .or 140 113,
  .or 2 141,
  .and 4 5,
  .ex 2 143,
  .and 144 73,
  .ex 3 145,
  .and 71 10,
  .and 134 147,
  .or 148 146,
  .or 3 149,
  .and 3 5,
  .ex 2 151,
  .and 152 111,
  .ex 3 153,
  .or 4 154,
  .and 150 142,
  .and 136 156,
  .ex 2 157,
  .ex 1 158,
  .not 159,
  .ex 1 160
]
theorem eqBooleans (x y : Bool) : ((x = true ∧ y = true) ∨ (¬ x = true) ∧ (¬ y = true)) ↔ x = y := by cases x <;> cases y <;> decide
theorem next_false_false {n} (m : Nat) (a b x y : Fin n) (k : Nat) :
    reach (edge m a b) (k+1) (x,false) (y,false) ↔ reach (edge m a b) k (x,false) (y,false) ∨
      (∃ z : Fin n, reach (edge m a b) k (x,false) (z,true) ∧ tf m a b z y) := by
  simp [reach, Prod.exists, Bool.exists_bool, edge, tf, ft]

theorem next_false_true {n} (m : Nat) (a b x y : Fin n) (k : Nat) :
    reach (edge m a b) (k+1) (x,false) (y,true) ↔ reach (edge m a b) k (x,false) (y,true) ∨
      ft m a b x y ∨ (∃ z : Fin n, reach (edge m a b) k (x,false) (z,false) ∧ ft m a b z y) := by
  simp [reach, Prod.exists, Bool.exists_bool, edge, tf, ft]

theorem next_true_false {n} (m : Nat) (a b x y : Fin n) (k : Nat) :
    reach (edge m a b) (k+1) (x,true) (y,false) ↔ reach (edge m a b) k (x,true) (y,false) ∨
      tf m a b x y ∨ (∃ z : Fin n, reach (edge m a b) k (x,true) (z,true) ∧ tf m a b z y) := by
  simp [reach, Prod.exists, Bool.exists_bool, edge, tf, ft]

theorem next_true_true {n} (m : Nat) (a b x y : Fin n) (k : Nat) :
    reach (edge m a b) (k+1) (x,true) (y,true) ↔ reach (edge m a b) k (x,true) (y,true) ∨
      (∃ z : Fin n, reach (edge m a b) k (x,true) (z,false) ∧ ft m a b z y) := by
  simp [reach, Prod.exists, Bool.exists_bool, edge, tf, ft]

def Inv {n} (m : Nat) (a b : Fin n) (k : Nat) (p : List Nat) : Prop :=
  Tag p 76 (fun e => reach (edge m a b) k (e 1,false) (e 2,false)) ∧
  Tag p 142 (fun e => reach (edge m a b) k (e 1,false) (e 2,true)) ∧
  Tag p 150 (fun e => reach (edge m a b) k (e 1,true) (e 2,false)) ∧
  Tag p 155 (fun e => reach (edge m a b) k (e 1,true) (e 2,true))
def GoodAnswer {n} (m : Nat) (a b : Fin n) (k : Nat) (p : List Nat) : Prop :=
  Tag (n:=n) p 161 (fun _ => ¬ ∃ x : Fin n, reach (edge m a b) k (x,true) (x,false) ∧ reach (edge m a b) k (x,false) (x,true))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem roundSpec {n} (m : Nat) (a b : Fin n)
    (ha : Least (fun x => ∃ y, Dom m x y) a) (hb : Least (Dom m a) b) (k : Nat) (p : List Nat)
    (hp : Inv m a b k p) : Inv m a b (k+1) (round n 3 m program p) ∧ GoodAnswer m a b (k+1) (round n 3 m program p) := by
  classical
  letI : Nonempty (Fin n) := ⟨a⟩
  obtain ⟨pff,pft,ptf,ptt⟩ := hp
  have h1 (e : Env n) : Holds (round n 3 m program p) 1 e ↔ reach (edge m a b) k (e 1,false) (e 2,false) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=0) (r:=.prev 76) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    exact pff e
  have h2 (e : Env n) : Holds (round n 3 m program p) 2 e ↔ reach (edge m a b) k (e 1,false) (e 2,true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=1) (r:=.prev 142) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    exact pft e
  have h3 (e : Env n) : Holds (round n 3 m program p) 3 e ↔ reach (edge m a b) k (e 1,true) (e 2,false) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=2) (r:=.prev 150) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    exact ptf e
  have h4 (e : Env n) : Holds (round n 3 m program p) 4 e ↔ reach (edge m a b) k (e 1,true) (e 2,true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=3) (r:=.prev 155) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    exact ptt e
  have h5 (e : Env n) : Holds (round n 3 m program p) 5 e ↔ e 2 = e 3 := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=4) (r:=.eq 2 3) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update]
  have h6 (e : Env n) : Holds (round n 3 m program p) 6 e ↔ (reach (edge m a b) k (e 1,false) (e 2,true)) ∧ (e 2 = e 3) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=5) (r:=.and 2 5) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h2,h5,Function.update]
  have h7 (e : Env n) : Holds (round n 3 m program p) 7 e ↔ reach (edge m a b) k (e 1,false) (e 3,true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=6) (r:=.ex 2 6) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h6,Function.update]
  have h8 (e : Env n) : Holds (round n 3 m program p) 8 e ↔ adj m (e 3) (e 1) = true := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=7) (r:=.E 3 1) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update]
  have h9 (e : Env n) : Holds (round n 3 m program p) 9 e ↔ adj m (e 3) (e 2) = true := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=8) (r:=.E 3 2) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update]
  have h10 (e : Env n) : Holds (round n 3 m program p) 10 e ↔ adj m (e 1) (e 2) = true := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=9) (r:=.E 1 2) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update]
  have h11 (e : Env n) : Holds (round n 3 m program p) 11 e ↔ (adj m (e 3) (e 2) = true) ∨ (adj m (e 1) (e 2) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=10) (r:=.or 9 10) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h9,h10,Function.update]
  have h12 (e : Env n) : Holds (round n 3 m program p) 12 e ↔ ¬ ((adj m (e 3) (e 2) = true) ∨ (adj m (e 1) (e 2) = true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=11) (r:=.not 11) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h11,Function.update]
  have h13 (e : Env n) : Holds (round n 3 m program p) 13 e ↔ ∃ v13 : Fin n, ¬ ((adj m (e 3) (v13) = true) ∨ (adj m (e 1) (v13) = true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=12) (r:=.ex 2 12) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h12,Function.update]
  have h14 (e : Env n) : Holds (round n 3 m program p) 14 e ↔ ¬ (∃ v13 : Fin n, ¬ ((adj m (e 3) (v13) = true) ∨ (adj m (e 1) (v13) = true))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=13) (r:=.not 13) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h13,Function.update]
  have h15 (e : Env n) : Holds (round n 3 m program p) 15 e ↔ Dom m (e 3) (e 1) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=14) (r:=.and 8 14) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp only [Sem,h8,h14,Dom,not_exists,Classical.not_not]
  have h16 (e : Env n) : Holds (round n 3 m program p) 16 e ↔ ∃ y : Fin n, Dom m (e 3) y := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=15) (r:=.ex 1 15) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h15,Function.update]
  have h17 (e : Env n) : Holds (round n 3 m program p) 17 e ↔ e 1 < e 3 := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=16) (r:=.lt 1 3) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update]
  have h18 (e : Env n) : Holds (round n 3 m program p) 18 e ↔ adj m (e 1) (e 3) = true := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=17) (r:=.E 1 3) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update]
  have h19 (e : Env n) : Holds (round n 3 m program p) 19 e ↔ adj m (e 2) (e 3) = true := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=18) (r:=.E 2 3) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update]
  have h20 (e : Env n) : Holds (round n 3 m program p) 20 e ↔ (adj m (e 1) (e 3) = true) ∨ (adj m (e 2) (e 3) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=19) (r:=.or 18 19) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h18,h19,Function.update]
  have h21 (e : Env n) : Holds (round n 3 m program p) 21 e ↔ ¬ ((adj m (e 1) (e 3) = true) ∨ (adj m (e 2) (e 3) = true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=20) (r:=.not 20) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h20,Function.update]
  have h22 (e : Env n) : Holds (round n 3 m program p) 22 e ↔ ∃ v22 : Fin n, ¬ ((adj m (e 1) (v22) = true) ∨ (adj m (e 2) (v22) = true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=21) (r:=.ex 3 21) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h21,Function.update]
  have h23 (e : Env n) : Holds (round n 3 m program p) 23 e ↔ ¬ (∃ v22 : Fin n, ¬ ((adj m (e 1) (v22) = true) ∨ (adj m (e 2) (v22) = true))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=22) (r:=.not 22) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h22,Function.update]
  have h24 (e : Env n) : Holds (round n 3 m program p) 24 e ↔ Dom m (e 1) (e 2) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=23) (r:=.and 10 23) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp only [Sem,h10,h23,Dom,not_exists,Classical.not_not]
  have h25 (e : Env n) : Holds (round n 3 m program p) 25 e ↔ ∃ y : Fin n, Dom m (e 1) y := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=24) (r:=.ex 2 24) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h24,Function.update]
  have h26 (e : Env n) : Holds (round n 3 m program p) 26 e ↔ (e 1 < e 3) ∧ (∃ y : Fin n, Dom m (e 1) y) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=25) (r:=.and 17 25) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h17,h25,Function.update]
  have h27 (e : Env n) : Holds (round n 3 m program p) 27 e ↔ ∃ v27 : Fin n, (v27 < e 3) ∧ (∃ y : Fin n, Dom m (v27) y) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=26) (r:=.ex 1 26) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h26,Function.update]
  have h28 (e : Env n) : Holds (round n 3 m program p) 28 e ↔ ¬ (∃ v27 : Fin n, (v27 < e 3) ∧ (∃ y : Fin n, Dom m (v27) y)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=27) (r:=.not 27) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h27,Function.update]
  have h29 (e : Env n) : Holds (round n 3 m program p) 29 e ↔ e 3 = a := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=28) (r:=.and 16 28) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    apply Iff.trans _ (least_iff ha _)
    simp [Sem,h16,h28,Function.update,Least]
  have h30 (e : Env n) : Holds (round n 3 m program p) 30 e ↔ ¬ (e 3 = a) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=29) (r:=.not 29) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h29,Function.update]
  have h31 (e : Env n) : Holds (round n 3 m program p) 31 e ↔ e 2 < e 1 := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=30) (r:=.lt 2 1) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update]
  have h32 (e : Env n) : Holds (round n 3 m program p) 32 e ↔ adj m (e 2) (e 1) = true := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=31) (r:=.E 2 1) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update]
  have h33 (e : Env n) : Holds (round n 3 m program p) 33 e ↔ (adj m (e 2) (e 3) = true) ∨ (adj m (e 1) (e 3) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=32) (r:=.or 19 18) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h19,h18,Function.update]
  have h34 (e : Env n) : Holds (round n 3 m program p) 34 e ↔ ¬ ((adj m (e 2) (e 3) = true) ∨ (adj m (e 1) (e 3) = true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=33) (r:=.not 33) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h33,Function.update]
  have h35 (e : Env n) : Holds (round n 3 m program p) 35 e ↔ ∃ v35 : Fin n, ¬ ((adj m (e 2) (v35) = true) ∨ (adj m (e 1) (v35) = true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=34) (r:=.ex 3 34) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h34,Function.update]
  have h36 (e : Env n) : Holds (round n 3 m program p) 36 e ↔ ¬ (∃ v35 : Fin n, ¬ ((adj m (e 2) (v35) = true) ∨ (adj m (e 1) (v35) = true))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=35) (r:=.not 35) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h35,Function.update]
  have h37 (e : Env n) : Holds (round n 3 m program p) 37 e ↔ Dom m (e 2) (e 1) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=36) (r:=.and 32 36) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp only [Sem,h32,h36,Dom,not_exists,Classical.not_not]
  have h38 (e : Env n) : Holds (round n 3 m program p) 38 e ↔ ∃ y : Fin n, Dom m (e 2) y := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=37) (r:=.ex 1 37) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h37,Function.update]
  have h39 (e : Env n) : Holds (round n 3 m program p) 39 e ↔ (e 2 < e 1) ∧ (∃ y : Fin n, Dom m (e 2) y) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=38) (r:=.and 31 38) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h31,h38,Function.update]
  have h40 (e : Env n) : Holds (round n 3 m program p) 40 e ↔ ∃ v40 : Fin n, (v40 < e 1) ∧ (∃ y : Fin n, Dom m (v40) y) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=39) (r:=.ex 2 39) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h39,Function.update]
  have h41 (e : Env n) : Holds (round n 3 m program p) 41 e ↔ ¬ (∃ v40 : Fin n, (v40 < e 1) ∧ (∃ y : Fin n, Dom m (v40) y)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=40) (r:=.not 40) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h40,Function.update]
  have h42 (e : Env n) : Holds (round n 3 m program p) 42 e ↔ e 1 = a := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=41) (r:=.and 25 41) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    apply Iff.trans _ (least_iff ha _)
    simp [Sem,h25,h41,Function.update,Least]
  have h43 (e : Env n) : Holds (round n 3 m program p) 43 e ↔ (adj m (e 1) (e 2) = true) ∨ (adj m (e 3) (e 2) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=42) (r:=.or 10 9) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h10,h9,Function.update]
  have h44 (e : Env n) : Holds (round n 3 m program p) 44 e ↔ ¬ ((adj m (e 1) (e 2) = true) ∨ (adj m (e 3) (e 2) = true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=43) (r:=.not 43) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h43,Function.update]
  have h45 (e : Env n) : Holds (round n 3 m program p) 45 e ↔ ∃ v45 : Fin n, ¬ ((adj m (e 1) (v45) = true) ∨ (adj m (e 3) (v45) = true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=44) (r:=.ex 2 44) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h44,Function.update]
  have h46 (e : Env n) : Holds (round n 3 m program p) 46 e ↔ ¬ (∃ v45 : Fin n, ¬ ((adj m (e 1) (v45) = true) ∨ (adj m (e 3) (v45) = true))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=45) (r:=.not 45) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h45,Function.update]
  have h47 (e : Env n) : Holds (round n 3 m program p) 47 e ↔ Dom m (e 1) (e 3) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=46) (r:=.and 18 46) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp only [Sem,h18,h46,Dom,not_exists,Classical.not_not]
  have h48 (e : Env n) : Holds (round n 3 m program p) 48 e ↔ (e 1 = a) ∧ (Dom m (e 1) (e 3)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=47) (r:=.and 42 47) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h42,h47,Function.update]
  have h49 (e : Env n) : Holds (round n 3 m program p) 49 e ↔ Dom m a (e 3) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=48) (r:=.ex 1 48) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h48,Function.update]
  have h50 (e : Env n) : Holds (round n 3 m program p) 50 e ↔ e 1 < e 2 := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=49) (r:=.lt 1 2) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update]
  have h51 (e : Env n) : Holds (round n 3 m program p) 51 e ↔ (e 1 < e 2) ∧ (∃ y : Fin n, Dom m (e 1) y) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=50) (r:=.and 50 25) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h50,h25,Function.update]
  have h52 (e : Env n) : Holds (round n 3 m program p) 52 e ↔ ∃ v52 : Fin n, (v52 < e 2) ∧ (∃ y : Fin n, Dom m (v52) y) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=51) (r:=.ex 1 51) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h51,Function.update]
  have h53 (e : Env n) : Holds (round n 3 m program p) 53 e ↔ ¬ (∃ v52 : Fin n, (v52 < e 2) ∧ (∃ y : Fin n, Dom m (v52) y)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=52) (r:=.not 52) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h52,Function.update]
  have h54 (e : Env n) : Holds (round n 3 m program p) 54 e ↔ e 2 = a := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=53) (r:=.and 38 53) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    apply Iff.trans _ (least_iff ha _)
    simp [Sem,h38,h53,Function.update,Least]
  have h55 (e : Env n) : Holds (round n 3 m program p) 55 e ↔ (e 2 = a) ∧ (Dom m (e 2) (e 1)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=54) (r:=.and 54 37) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h54,h37,Function.update]
  have h56 (e : Env n) : Holds (round n 3 m program p) 56 e ↔ Dom m a (e 1) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=55) (r:=.ex 2 55) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h55,Function.update]
  have h57 (e : Env n) : Holds (round n 3 m program p) 57 e ↔ (e 1 < e 3) ∧ (Dom m a (e 1)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=56) (r:=.and 17 56) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h17,h56,Function.update]
  have h58 (e : Env n) : Holds (round n 3 m program p) 58 e ↔ ∃ v58 : Fin n, (v58 < e 3) ∧ (Dom m a (v58)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=57) (r:=.ex 1 57) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h57,Function.update]
  have h59 (e : Env n) : Holds (round n 3 m program p) 59 e ↔ ¬ (∃ v58 : Fin n, (v58 < e 3) ∧ (Dom m a (v58))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=58) (r:=.not 58) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h58,Function.update]
  have h60 (e : Env n) : Holds (round n 3 m program p) 60 e ↔ e 3 = b := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=59) (r:=.and 49 59) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    apply Iff.trans _ (least_iff hb _)
    simp [Sem,h49,h59,Function.update,Least]
  have h61 (e : Env n) : Holds (round n 3 m program p) 61 e ↔ ¬ (e 3 = b) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=60) (r:=.not 60) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h60,Function.update]
  have h62 (e : Env n) : Holds (round n 3 m program p) 62 e ↔ rest a b (e 3) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=61) (r:=.and 30 61) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h30,h61,Function.update,rest]
  have h63 (e : Env n) : Holds (round n 3 m program p) 63 e ↔ ¬ (e 2 = a) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=62) (r:=.not 54) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h54,Function.update]
  have h64 (e : Env n) : Holds (round n 3 m program p) 64 e ↔ (e 1 = a) ∧ (Dom m (e 1) (e 2)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=63) (r:=.and 42 24) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h42,h24,Function.update]
  have h65 (e : Env n) : Holds (round n 3 m program p) 65 e ↔ Dom m a (e 2) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=64) (r:=.ex 1 64) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h64,Function.update]
  have h66 (e : Env n) : Holds (round n 3 m program p) 66 e ↔ (e 1 < e 2) ∧ (Dom m a (e 1)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=65) (r:=.and 50 56) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h50,h56,Function.update]
  have h67 (e : Env n) : Holds (round n 3 m program p) 67 e ↔ ∃ v67 : Fin n, (v67 < e 2) ∧ (Dom m a (v67)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=66) (r:=.ex 1 66) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h66,Function.update]
  have h68 (e : Env n) : Holds (round n 3 m program p) 68 e ↔ ¬ (∃ v67 : Fin n, (v67 < e 2) ∧ (Dom m a (v67))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=67) (r:=.not 67) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h67,Function.update]
  have h69 (e : Env n) : Holds (round n 3 m program p) 69 e ↔ e 2 = b := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=68) (r:=.and 65 68) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    apply Iff.trans _ (least_iff hb _)
    simp [Sem,h65,h68,Function.update,Least]
  have h70 (e : Env n) : Holds (round n 3 m program p) 70 e ↔ ¬ (e 2 = b) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=69) (r:=.not 69) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h69,Function.update]
  have h71 (e : Env n) : Holds (round n 3 m program p) 71 e ↔ rest a b (e 2) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=70) (r:=.and 63 70) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h63,h70,Function.update,rest]
  have h72 (e : Env n) : Holds (round n 3 m program p) 72 e ↔ (rest a b (e 2)) ∧ (adj m (e 3) (e 2) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=71) (r:=.and 71 9) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h71,h9,Function.update]
  have h73 (e : Env n) : Holds (round n 3 m program p) 73 e ↔ tf m a b (e 3) (e 2) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=72) (r:=.and 62 72) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h62,h72,Function.update,tf]
  have h74 (e : Env n) : Holds (round n 3 m program p) 74 e ↔ (reach (edge m a b) k (e 1,false) (e 3,true)) ∧ (tf m a b (e 3) (e 2)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=73) (r:=.and 7 73) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h7,h73,Function.update]
  have h75 (e : Env n) : Holds (round n 3 m program p) 75 e ↔ ∃ v75 : Fin n, (reach (edge m a b) k (e 1,false) (v75,true)) ∧ (tf m a b (v75) (e 2)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=74) (r:=.ex 3 74) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h74,Function.update]
  have h76 (e : Env n) : Holds (round n 3 m program p) 76 e ↔ reach (edge m a b) (k+1) (e 1,false) (e 2,false) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=75) (r:=.or 1 75) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    rw [next_false_false]
    simp [Sem,h1,h75,Function.update]
  have h77 (e : Env n) : Holds (round n 3 m program p) 77 e ↔ (reach (edge m a b) k (e 1,false) (e 2,false)) ∧ (e 2 = e 3) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=76) (r:=.and 1 5) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h1,h5,Function.update]
  have h78 (e : Env n) : Holds (round n 3 m program p) 78 e ↔ reach (edge m a b) k (e 1,false) (e 3,false) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=77) (r:=.ex 2 77) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h77,Function.update]
  have h79 (e : Env n) : Holds (round n 3 m program p) 79 e ↔ (e 1 = a) ∧ (adj m (e 1) (e 3) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=78) (r:=.and 42 18) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h42,h18,Function.update]
  have h80 (e : Env n) : Holds (round n 3 m program p) 80 e ↔ adj m a (e 3) = true := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=79) (r:=.ex 1 79) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h79,Function.update]
  have h81 (e : Env n) : Holds (round n 3 m program p) 81 e ↔ (e 1 = a) ∧ (adj m (e 1) (e 2) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=80) (r:=.and 42 10) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h42,h10,Function.update]
  have h82 (e : Env n) : Holds (round n 3 m program p) 82 e ↔ adj m a (e 2) = true := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=81) (r:=.ex 1 81) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h81,Function.update]
  have h83 (e : Env n) : Holds (round n 3 m program p) 83 e ↔ (adj m a (e 3) = true) ∧ (adj m a (e 2) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=82) (r:=.and 80 82) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h80,h82,Function.update]
  have h84 (e : Env n) : Holds (round n 3 m program p) 84 e ↔ ¬ (adj m a (e 3) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=83) (r:=.not 80) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h80,Function.update]
  have h85 (e : Env n) : Holds (round n 3 m program p) 85 e ↔ ¬ (adj m a (e 2) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=84) (r:=.not 82) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h82,Function.update]
  have h86 (e : Env n) : Holds (round n 3 m program p) 86 e ↔ (¬ (adj m a (e 3) = true)) ∧ (¬ (adj m a (e 2) = true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=85) (r:=.and 84 85) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h84,h85,Function.update]
  have h87 (e : Env n) : Holds (round n 3 m program p) 87 e ↔ adj m a (e 3) = adj m a (e 2) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=86) (r:=.or 83 86) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp only [Sem,h83,h86,eqBooleans]
  have h88 (e : Env n) : Holds (round n 3 m program p) 88 e ↔ (e 2 < e 1) ∧ (Dom m a (e 2)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=87) (r:=.and 31 65) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h31,h65,Function.update]
  have h89 (e : Env n) : Holds (round n 3 m program p) 89 e ↔ ∃ v89 : Fin n, (v89 < e 1) ∧ (Dom m a (v89)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=88) (r:=.ex 2 88) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h88,Function.update]
  have h90 (e : Env n) : Holds (round n 3 m program p) 90 e ↔ ¬ (∃ v89 : Fin n, (v89 < e 1) ∧ (Dom m a (v89))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=89) (r:=.not 89) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h89,Function.update]
  have h91 (e : Env n) : Holds (round n 3 m program p) 91 e ↔ e 1 = b := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=90) (r:=.and 56 90) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    apply Iff.trans _ (least_iff hb _)
    simp [Sem,h56,h90,Function.update,Least]
  have h92 (e : Env n) : Holds (round n 3 m program p) 92 e ↔ (e 1 = b) ∧ (adj m (e 1) (e 3) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=91) (r:=.and 91 18) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h91,h18,Function.update]
  have h93 (e : Env n) : Holds (round n 3 m program p) 93 e ↔ adj m b (e 3) = true := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=92) (r:=.ex 1 92) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h92,Function.update]
  have h94 (e : Env n) : Holds (round n 3 m program p) 94 e ↔ (e 1 = b) ∧ (adj m (e 1) (e 2) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=93) (r:=.and 91 10) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h91,h10,Function.update]
  have h95 (e : Env n) : Holds (round n 3 m program p) 95 e ↔ adj m b (e 2) = true := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=94) (r:=.ex 1 94) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h94,Function.update]
  have h96 (e : Env n) : Holds (round n 3 m program p) 96 e ↔ (adj m b (e 3) = true) ∧ (adj m b (e 2) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=95) (r:=.and 93 95) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h93,h95,Function.update]
  have h97 (e : Env n) : Holds (round n 3 m program p) 97 e ↔ ¬ (adj m b (e 3) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=96) (r:=.not 93) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h93,Function.update]
  have h98 (e : Env n) : Holds (round n 3 m program p) 98 e ↔ ¬ (adj m b (e 2) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=97) (r:=.not 95) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h95,Function.update]
  have h99 (e : Env n) : Holds (round n 3 m program p) 99 e ↔ (¬ (adj m b (e 3) = true)) ∧ (¬ (adj m b (e 2) = true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=98) (r:=.and 97 98) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h97,h98,Function.update]
  have h100 (e : Env n) : Holds (round n 3 m program p) 100 e ↔ adj m b (e 3) = adj m b (e 2) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=99) (r:=.or 96 99) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp only [Sem,h96,h99,eqBooleans]
  have h101 (e : Env n) : Holds (round n 3 m program p) 101 e ↔ (adj m a (e 3) = true) ∧ (adj m b (e 3) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=100) (r:=.and 80 93) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h80,h93,Function.update]
  have h102 (e : Env n) : Holds (round n 3 m program p) 102 e ↔ ¬ ((adj m a (e 3) = true) ∧ (adj m b (e 3) = true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=101) (r:=.not 101) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h101,Function.update]
  have h103 (e : Env n) : Holds (round n 3 m program p) 103 e ↔ (adj m b (e 3) = adj m b (e 2)) ∧ (¬ ((adj m a (e 3) = true) ∧ (adj m b (e 3) = true))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=102) (r:=.and 100 102) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h100,h102,Function.update]
  have h104 (e : Env n) : Holds (round n 3 m program p) 104 e ↔ same m a b (e 3) (e 2) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=103) (r:=.and 87 103) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h87,h103,Function.update,same]
  have h105 (e : Env n) : Holds (round n 3 m program p) 105 e ↔ (adj m (e 3) (e 2) = true) ∧ (same m a b (e 3) (e 2)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=104) (r:=.and 9 104) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h9,h104,Function.update]
  have h106 (e : Env n) : Holds (round n 3 m program p) 106 e ↔ e 3 = e 2 := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=105) (r:=.eq 3 2) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update]
  have h107 (e : Env n) : Holds (round n 3 m program p) 107 e ↔ (adj m a (e 2) = true) ∧ (adj m b (e 2) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=106) (r:=.and 82 95) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h82,h95,Function.update]
  have h108 (e : Env n) : Holds (round n 3 m program p) 108 e ↔ (e 3 = e 2) ∧ ((adj m a (e 2) = true) ∧ (adj m b (e 2) = true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=107) (r:=.and 106 107) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h106,h107,Function.update]
  have h109 (e : Env n) : Holds (round n 3 m program p) 109 e ↔ ((adj m (e 3) (e 2) = true) ∧ (same m a b (e 3) (e 2))) ∨ ((e 3 = e 2) ∧ ((adj m a (e 2) = true) ∧ (adj m b (e 2) = true))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=108) (r:=.or 105 108) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h105,h108,Function.update]
  have h110 (e : Env n) : Holds (round n 3 m program p) 110 e ↔ (rest a b (e 2)) ∧ (((adj m (e 3) (e 2) = true) ∧ (same m a b (e 3) (e 2))) ∨ ((e 3 = e 2) ∧ ((adj m a (e 2) = true) ∧ (adj m b (e 2) = true)))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=109) (r:=.and 71 109) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h71,h109,Function.update]
  have h111 (e : Env n) : Holds (round n 3 m program p) 111 e ↔ ft m a b (e 3) (e 2) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=110) (r:=.and 62 110) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h62,h110,Function.update,ft]
  have h112 (e : Env n) : Holds (round n 3 m program p) 112 e ↔ (reach (edge m a b) k (e 1,false) (e 3,false)) ∧ (ft m a b (e 3) (e 2)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=111) (r:=.and 78 111) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h78,h111,Function.update]
  have h113 (e : Env n) : Holds (round n 3 m program p) 113 e ↔ ∃ v113 : Fin n, (reach (edge m a b) k (e 1,false) (v113,false)) ∧ (ft m a b (v113) (e 2)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=112) (r:=.ex 3 112) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h112,Function.update]
  have h114 (e : Env n) : Holds (round n 3 m program p) 114 e ↔ (e 2 = a) ∧ (adj m (e 2) (e 1) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=113) (r:=.and 54 32) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h54,h32,Function.update]
  have h115 (e : Env n) : Holds (round n 3 m program p) 115 e ↔ adj m a (e 1) = true := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=114) (r:=.ex 2 114) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h114,Function.update]
  have h116 (e : Env n) : Holds (round n 3 m program p) 116 e ↔ (adj m a (e 1) = true) ∧ (adj m a (e 2) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=115) (r:=.and 115 82) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h115,h82,Function.update]
  have h117 (e : Env n) : Holds (round n 3 m program p) 117 e ↔ ¬ (adj m a (e 1) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=116) (r:=.not 115) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h115,Function.update]
  have h118 (e : Env n) : Holds (round n 3 m program p) 118 e ↔ ¬ (adj m a (e 2) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=117) (r:=.not 82) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h82,Function.update]
  have h119 (e : Env n) : Holds (round n 3 m program p) 119 e ↔ (¬ (adj m a (e 1) = true)) ∧ (¬ (adj m a (e 2) = true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=118) (r:=.and 117 118) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h117,h118,Function.update]
  have h120 (e : Env n) : Holds (round n 3 m program p) 120 e ↔ adj m a (e 1) = adj m a (e 2) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=119) (r:=.or 116 119) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp only [Sem,h116,h119,eqBooleans]
  have h121 (e : Env n) : Holds (round n 3 m program p) 121 e ↔ (e 2 = b) ∧ (adj m (e 2) (e 1) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=120) (r:=.and 69 32) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h69,h32,Function.update]
  have h122 (e : Env n) : Holds (round n 3 m program p) 122 e ↔ adj m b (e 1) = true := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=121) (r:=.ex 2 121) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h121,Function.update]
  have h123 (e : Env n) : Holds (round n 3 m program p) 123 e ↔ (adj m b (e 1) = true) ∧ (adj m b (e 2) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=122) (r:=.and 122 95) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h122,h95,Function.update]
  have h124 (e : Env n) : Holds (round n 3 m program p) 124 e ↔ ¬ (adj m b (e 1) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=123) (r:=.not 122) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h122,Function.update]
  have h125 (e : Env n) : Holds (round n 3 m program p) 125 e ↔ ¬ (adj m b (e 2) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=124) (r:=.not 95) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h95,Function.update]
  have h126 (e : Env n) : Holds (round n 3 m program p) 126 e ↔ (¬ (adj m b (e 1) = true)) ∧ (¬ (adj m b (e 2) = true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=125) (r:=.and 124 125) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h124,h125,Function.update]
  have h127 (e : Env n) : Holds (round n 3 m program p) 127 e ↔ adj m b (e 1) = adj m b (e 2) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=126) (r:=.or 123 126) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp only [Sem,h123,h126,eqBooleans]
  have h128 (e : Env n) : Holds (round n 3 m program p) 128 e ↔ (adj m a (e 1) = true) ∧ (adj m b (e 1) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=127) (r:=.and 115 122) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h115,h122,Function.update]
  have h129 (e : Env n) : Holds (round n 3 m program p) 129 e ↔ ¬ ((adj m a (e 1) = true) ∧ (adj m b (e 1) = true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=128) (r:=.not 128) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h128,Function.update]
  have h130 (e : Env n) : Holds (round n 3 m program p) 130 e ↔ (adj m b (e 1) = adj m b (e 2)) ∧ (¬ ((adj m a (e 1) = true) ∧ (adj m b (e 1) = true))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=129) (r:=.and 127 129) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h127,h129,Function.update]
  have h131 (e : Env n) : Holds (round n 3 m program p) 131 e ↔ same m a b (e 1) (e 2) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=130) (r:=.and 120 130) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h120,h130,Function.update,same]
  have h132 (e : Env n) : Holds (round n 3 m program p) 132 e ↔ ¬ (e 1 = a) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=131) (r:=.not 42) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h42,Function.update]
  have h133 (e : Env n) : Holds (round n 3 m program p) 133 e ↔ ¬ (e 1 = b) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=132) (r:=.not 91) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h91,Function.update]
  have h134 (e : Env n) : Holds (round n 3 m program p) 134 e ↔ rest a b (e 1) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=133) (r:=.and 132 133) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h132,h133,Function.update,rest]
  have h135 (e : Env n) : Holds (round n 3 m program p) 135 e ↔ (adj m (e 1) (e 2) = true) ∧ (same m a b (e 1) (e 2)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=134) (r:=.and 10 131) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h10,h131,Function.update]
  have h136 (e : Env n) : Holds (round n 3 m program p) 136 e ↔ e 1 = e 2 := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=135) (r:=.eq 1 2) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update]
  have h137 (e : Env n) : Holds (round n 3 m program p) 137 e ↔ (e 1 = e 2) ∧ ((adj m a (e 2) = true) ∧ (adj m b (e 2) = true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=136) (r:=.and 136 107) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h136,h107,Function.update]
  have h138 (e : Env n) : Holds (round n 3 m program p) 138 e ↔ ((adj m (e 1) (e 2) = true) ∧ (same m a b (e 1) (e 2))) ∨ ((e 1 = e 2) ∧ ((adj m a (e 2) = true) ∧ (adj m b (e 2) = true))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=137) (r:=.or 135 137) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h135,h137,Function.update]
  have h139 (e : Env n) : Holds (round n 3 m program p) 139 e ↔ (rest a b (e 2)) ∧ (((adj m (e 1) (e 2) = true) ∧ (same m a b (e 1) (e 2))) ∨ ((e 1 = e 2) ∧ ((adj m a (e 2) = true) ∧ (adj m b (e 2) = true)))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=138) (r:=.and 71 138) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h71,h138,Function.update]
  have h140 (e : Env n) : Holds (round n 3 m program p) 140 e ↔ ft m a b (e 1) (e 2) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=139) (r:=.and 134 139) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h134,h139,Function.update,ft]
  have h141 (e : Env n) : Holds (round n 3 m program p) 141 e ↔ (ft m a b (e 1) (e 2)) ∨ (∃ v113 : Fin n, (reach (edge m a b) k (e 1,false) (v113,false)) ∧ (ft m a b (v113) (e 2))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=140) (r:=.or 140 113) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h140,h113,Function.update]
  have h142 (e : Env n) : Holds (round n 3 m program p) 142 e ↔ reach (edge m a b) (k+1) (e 1,false) (e 2,true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=141) (r:=.or 2 141) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    rw [next_false_true]
    simp [Sem,h2,h141,Function.update]
  have h143 (e : Env n) : Holds (round n 3 m program p) 143 e ↔ (reach (edge m a b) k (e 1,true) (e 2,true)) ∧ (e 2 = e 3) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=142) (r:=.and 4 5) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h4,h5,Function.update]
  have h144 (e : Env n) : Holds (round n 3 m program p) 144 e ↔ reach (edge m a b) k (e 1,true) (e 3,true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=143) (r:=.ex 2 143) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h143,Function.update]
  have h145 (e : Env n) : Holds (round n 3 m program p) 145 e ↔ (reach (edge m a b) k (e 1,true) (e 3,true)) ∧ (tf m a b (e 3) (e 2)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=144) (r:=.and 144 73) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h144,h73,Function.update]
  have h146 (e : Env n) : Holds (round n 3 m program p) 146 e ↔ ∃ v146 : Fin n, (reach (edge m a b) k (e 1,true) (v146,true)) ∧ (tf m a b (v146) (e 2)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=145) (r:=.ex 3 145) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h145,Function.update]
  have h147 (e : Env n) : Holds (round n 3 m program p) 147 e ↔ (rest a b (e 2)) ∧ (adj m (e 1) (e 2) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=146) (r:=.and 71 10) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h71,h10,Function.update]
  have h148 (e : Env n) : Holds (round n 3 m program p) 148 e ↔ tf m a b (e 1) (e 2) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=147) (r:=.and 134 147) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h134,h147,Function.update,tf]
  have h149 (e : Env n) : Holds (round n 3 m program p) 149 e ↔ (tf m a b (e 1) (e 2)) ∨ (∃ v146 : Fin n, (reach (edge m a b) k (e 1,true) (v146,true)) ∧ (tf m a b (v146) (e 2))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=148) (r:=.or 148 146) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h148,h146,Function.update]
  have h150 (e : Env n) : Holds (round n 3 m program p) 150 e ↔ reach (edge m a b) (k+1) (e 1,true) (e 2,false) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=149) (r:=.or 3 149) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    rw [next_true_false]
    simp [Sem,h3,h149,Function.update]
  have h151 (e : Env n) : Holds (round n 3 m program p) 151 e ↔ (reach (edge m a b) k (e 1,true) (e 2,false)) ∧ (e 2 = e 3) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=150) (r:=.and 3 5) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h3,h5,Function.update]
  have h152 (e : Env n) : Holds (round n 3 m program p) 152 e ↔ reach (edge m a b) k (e 1,true) (e 3,false) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=151) (r:=.ex 2 151) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h151,Function.update]
  have h153 (e : Env n) : Holds (round n 3 m program p) 153 e ↔ (reach (edge m a b) k (e 1,true) (e 3,false)) ∧ (ft m a b (e 3) (e 2)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=152) (r:=.and 152 111) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h152,h111,Function.update]
  have h154 (e : Env n) : Holds (round n 3 m program p) 154 e ↔ ∃ v154 : Fin n, (reach (edge m a b) k (e 1,true) (v154,false)) ∧ (ft m a b (v154) (e 2)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=153) (r:=.ex 3 153) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h153,Function.update]
  have h155 (e : Env n) : Holds (round n 3 m program p) 155 e ↔ reach (edge m a b) (k+1) (e 1,true) (e 2,true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=154) (r:=.or 4 154) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    rw [next_true_true]
    simp [Sem,h4,h154,Function.update]
  have h156 (e : Env n) : Holds (round n 3 m program p) 156 e ↔ (reach (edge m a b) (k+1) (e 1,true) (e 2,false)) ∧ (reach (edge m a b) (k+1) (e 1,false) (e 2,true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=155) (r:=.and 150 142) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h150,h142,Function.update]
  have h157 (e : Env n) : Holds (round n 3 m program p) 157 e ↔ (e 1 = e 2) ∧ ((reach (edge m a b) (k+1) (e 1,true) (e 2,false)) ∧ (reach (edge m a b) (k+1) (e 1,false) (e 2,true))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=156) (r:=.and 136 156) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h136,h156,Function.update]
  have h158 (e : Env n) : Holds (round n 3 m program p) 158 e ↔ ∃ v158 : Fin n, (e 1 = v158) ∧ ((reach (edge m a b) (k+1) (e 1,true) (v158,false)) ∧ (reach (edge m a b) (k+1) (e 1,false) (v158,true))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=157) (r:=.ex 2 157) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h157,Function.update]
  have h159 (e : Env n) : Holds (round n 3 m program p) 159 e ↔ ∃ x : Fin n, reach (edge m a b) (k+1) (x,true) (x,false) ∧ reach (edge m a b) (k+1) (x,false) (x,true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=158) (r:=.ex 1 158) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h158,Function.update]
  have h160 (e : Env n) : Holds (round n 3 m program p) 160 e ↔ ¬ (∃ x : Fin n, reach (edge m a b) (k+1) (x,true) (x,false) ∧ reach (edge m a b) (k+1) (x,false) (x,true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=159) (r:=.not 159) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h159,Function.update]
  have h161 (e : Env n) : Holds (round n 3 m program p) 161 e ↔ ¬ (∃ x : Fin n, reach (edge m a b) (k+1) (x,true) (x,false) ∧ reach (edge m a b) (k+1) (x,false) (x,true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=160) (r:=.ex 1 160) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h160,Function.update]
  exact ⟨⟨h76,h142,h150,h155⟩,h161⟩

open PEqualNP.UniformTemplate

theorem initial {n} (m : Nat) (a b : Fin n) : Inv m a b 0 (program.map fun _ => 0) := by
  have hz (i : Nat) : getRel (program.map fun _ => 0) i = 0 := by
    simp [getRel,List.getD_eq_getElem?_getD,List.getElem?_map]
  unfold Inv Tag Holds
  simp only [hz,reach]
  simp

theorem iterEnd (n m : Nat) : ∀ k (s : List Nat),
    iter n 3 m program (k+1) s = round n 3 m program (iter n 3 m program k s) := by
  intro k; induction k with
  | zero => intro s; rfl
  | succ k ih => intro s; exact ih (round n 3 m program s)

theorem everyRound {n} (m : Nat) (a b : Fin n)
    (ha : Least (fun x => ∃ y, Dom m x y) a) (hb : Least (Dom m a) b) (k : Nat) :
    Inv m a b k (iter n 3 m program k (program.map fun _ => 0)) := by
  induction k with
  | zero => exact initial m a b
  | succ k ih =>
    rw [iterEnd]
    exact (roundSpec m a b ha hb k _ ih).1

theorem allBits {n m} (a : Fin n) (p : List Nat) {Q : Prop}
    (h : Tag (n:=n) (round n 3 m program p) 161 (fun _ => Q)) :
    getRel (round n 3 m program p) 161 = 2 ^ (n^3) - 1 ↔ Q := by
  constructor
  · intro eq
    apply (h (fun _ => a)).1
    unfold Holds
    rw [eq,Nat.testBit_two_pow_sub_one]
    simpa using pack_lt (fun _ => a)
  · intro hq
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_two_pow_sub_one]
    by_cases ht : t < n^3
    · obtain ⟨x,y,z,hx,hy,hz,he⟩ := enc_of_lt ht
      let e : Env n := fun i => if i=1 then ⟨x,hx⟩ else if i=2 then ⟨y,hy⟩ else ⟨z,hz⟩
      have hp : pack e = t := by simpa [pack,e] using he.symm
      have ok := (h e).2 hq
      simpa only [Holds,hp,ht,decide_true] using ok
    · rw [rule_read (i:=160) (r:=.ex 1 160) program p (by rfl) (by decide) (by unfold positiveReads; decide)]
      simp [evalRule,tb_maskOf,ht]

set_option maxRecDepth 8000 in
theorem solve {n m : Nat} (hn : 1 ≤ n) (a b : Fin n)
    (ha : Least (fun x => ∃ y, Dom m x y) a) (hb : Least (Dom m a) b) :
    answer n 3 m program = threeCol n m := by
  have len : program.length = 161 := by decide
  let K := program.length * n ^ 3
  have bound : Fintype.card ((Fin n × Bool) × (Fin n × Bool)) < K := by
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,K,len]
    have hle : n^2 ≤ n^3 := Nat.pow_le_pow_right hn (by decide)
    have hpos : 0 < n^2 := by positivity
    rw [show n * 2 * (n * 2) = 4 * n^2 by ring]
    omega
  obtain ⟨j,hj⟩ : ∃ j, K = j+1 := ⟨K-1,by omega⟩
  let start := program.map (fun _ => 0)
  let p := iter n 3 m program j start
  have good := (roundSpec m a b ha hb j p (everyRound m a b ha hb j)).2
  apply Bool.eq_iff_iff.mpr
  change (getRel (iter n 3 m program K start) program.length == 2^(n^3)-1) = true ↔ _
  rw [hj,iterEnd,len,beq_iff_eq]
  rw [allBits a p good, colorPath hb.1]
  simp only [← hj,complete _ bound]

end PEqualNP.Outside.L_lib_24597
open PEqualNP.UniformTemplate PEqualNP.Outside.L_lib_24597 in
set_option maxRecDepth 8000 in
theorem PEqualNP.Outside.L_lib_24597 : (∃ rules : List PEqualNP.UniformTemplate.Rule,
  PEqualNP.UniformTemplate.WellFormed 3 true rules = true ∧ rules.length ≤ 256 ∧
  ∀ n m : ℕ, 1 ≤ n →
    (∃ a b : ℕ, a < n ∧ b < n ∧ PEqualNP.UniformTemplate.adj m a b = true ∧
      ∀ v : ℕ, v < n → v ≠ a → v ≠ b → (PEqualNP.UniformTemplate.adj m a v = true ∨ PEqualNP.UniformTemplate.adj m b v = true)) →
    PEqualNP.UniformTemplate.answer n 3 m rules = PEqualNP.UniformTemplate.threeCol n m) := by
  refine ⟨program, by decide, by decide, ?_⟩
  rintro n m hn ⟨u,v,hu,hv,huv,cover⟩
  have existsPair : ∃ a b : Fin n, Dom m a b := by
    refine ⟨⟨u,hu⟩,⟨v,hv⟩,huv,?_⟩
    intro x
    by_cases hx : x.val = u
    · right
      simpa only [hx,adjS m v u] using huv
    by_cases hy : x.val = v
    · left; simpa only [hy] using huv
    exact cover x x.isLt hx hy
  obtain ⟨a,ha⟩ := select existsPair
  obtain ⟨b,hb⟩ := select ha.1
  exact solve hn a b ha hb
