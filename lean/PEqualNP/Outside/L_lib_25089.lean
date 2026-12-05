import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Order.Extension.Linear
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Logic.Function.Basic
import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_25089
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

theorem adjS (m u v : Nat) : adj m u v = adj m v u := by
  unfold adj pairIdx
  rw [min_comm,max_comm,bne_comm]

def tf {n} (m : Nat) (x y : Fin n) := x ≠ y ∧ adj m x y = false
def ft {n} (m : Nat) (x y : Fin n) := adj m x y = true
def edge {n} (m : Nat) (x y : Fin n × Bool) :=
  (x.2 = true ∧ y.2 = false ∧ tf m x.1 y.1) ∨
  (x.2 = false ∧ y.2 = true ∧ ft m x.1 y.1)

def Split (n m : Nat) := ∃ s : Nat → Bool, ∀ u v : Nat, u < n → v < n → u ≠ v →
  (s u = true → s v = true → adj m u v = true) ∧
  (s u = false → s v = false → adj m u v = false)

theorem criterion (n m : Nat) :
    Split n m ↔ ¬ ∃ x : Fin n, Relation.TransGen (edge m) (x,true) (x,false) ∧
      Relation.TransGen (edge m) (x,false) (x,true) := by
  constructor
  · rintro ⟨s,hs⟩ ⟨x,ht,hf⟩
    let P (q : Fin n × Bool) := s q.1 = q.2
    have preserve : ∀ q r, edge m q r → P q → P r := by
      rintro ⟨u,i⟩ ⟨v,j⟩ (⟨rfl,rfl,ne,non⟩ | ⟨rfl,rfl,ed⟩) hu
      · change s u = true at hu
        change s v = false
        cases hv : s v with
        | false => rfl
        | true =>
          have := (hs u v u.isLt v.isLt (fun h => ne (Fin.ext h))).1 hu hv
          simp [non] at this
      · change s u = false at hu
        change s v = true
        have ne : u.val ≠ v.val := by
          rintro h
          change adj m u v = true at ed
          simp [adj,h] at ed
        cases hv : s v with
        | true => rfl
        | false =>
          have := (hs u v u.isLt v.isLt ne).2 hu hv
          change adj m u v = true at ed
          simp [ed] at this
    have ht' := along preserve ht
    have hf' := along preserve hf
    change (s x = true → s x = false) at ht'
    change (s x = false → s x = true) at hf'
    cases h : s x <;> simp_all
  · intro ok
    have rev : ∀ (x y : Fin n) i j, edge m (x,i) (y,j) → edge m (y,!j) (x,!i) := by
      rintro x y i j (⟨rfl,rfl,ne,he⟩ | ⟨rfl,rfl,he⟩)
      · exact Or.inl ⟨rfl,rfl,ne.symm,(adjS m y x).trans he⟩
      · exact Or.inr ⟨rfl,rfl,(adjS m y x).trans he⟩
    obtain ⟨s,hs⟩ := assignment (edge m) rev ok
    refine ⟨fun i => if h : i < n then s ⟨i,h⟩ else false,?_⟩
    intro u v hu hv ne
    simp only [dite_eq_left hu,dite_eq_left hv]
    let x : Fin n := ⟨u,hu⟩
    let y : Fin n := ⟨v,hv⟩
    change (s x = true → s y = true → _) ∧ (s x = false → s y = false → _)
    constructor
    · intro hx hy
      cases he : adj m u v with
      | true => rfl
      | false =>
        have hxy : edge m (x,true) (y,false) :=
          Or.inl ⟨rfl,rfl,fun h => ne (congrArg Fin.val h),he⟩
        have := hs x y true false hxy hx
        simp [hy] at this
    · intro hx hy
      cases he : adj m u v with
      | false => rfl
      | true =>
        have hxy : edge m (x,false) (y,true) := Or.inr ⟨rfl,rfl,he⟩
        have := hs x y false true hxy hx
        simp [hy] at this

def Tag {n : Nat} (s : List Nat) (i : Nat) (P : Env n → Prop) : Prop :=
  ∀ e, Holds s i e ↔ P e

def program : List Rule := [
  .prev 15,
  .prev 22,
  .prev 32,
  .prev 37,
  .eq 2 3,
  .and 2 5,
  .ex 2 6,
  .eq 3 2,
  .not 8,
  .E 3 2,
  .not 10,
  .and 9 11,
  .and 7 12,
  .ex 3 13,
  .or 1 14,
  .and 1 5,
  .ex 2 16,
  .and 17 10,
  .ex 3 18,
  .E 1 2,
  .or 20 19,
  .or 2 21,
  .and 4 5,
  .ex 2 23,
  .and 24 12,
  .ex 3 25,
  .eq 1 2,
  .not 27,
  .not 20,
  .and 28 29,
  .or 30 26,
  .or 3 31,
  .and 3 5,
  .ex 2 33,
  .and 34 10,
  .ex 3 35,
  .or 4 36,
  .and 32 22,
  .and 27 38,
  .ex 2 39,
  .ex 1 40,
  .not 41,
  .ex 1 42
]
theorem next_false_false {n} (m : Nat) (x y : Fin n) (k : Nat) :
    reach (edge m) (k+1) (x,false) (y,false) ↔ reach (edge m) k (x,false) (y,false) ∨
      (∃ z : Fin n, reach (edge m) k (x,false) (z,true) ∧ tf m z y) := by
  simp [reach, Prod.exists, Bool.exists_bool, edge, tf, ft]

theorem next_false_true {n} (m : Nat) (x y : Fin n) (k : Nat) :
    reach (edge m) (k+1) (x,false) (y,true) ↔ reach (edge m) k (x,false) (y,true) ∨
      ft m x y ∨ (∃ z : Fin n, reach (edge m) k (x,false) (z,false) ∧ ft m z y) := by
  simp [reach, Prod.exists, Bool.exists_bool, edge, tf, ft]

theorem next_true_false {n} (m : Nat) (x y : Fin n) (k : Nat) :
    reach (edge m) (k+1) (x,true) (y,false) ↔ reach (edge m) k (x,true) (y,false) ∨
      tf m x y ∨ (∃ z : Fin n, reach (edge m) k (x,true) (z,true) ∧ tf m z y) := by
  simp [reach, Prod.exists, Bool.exists_bool, edge, tf, ft]

theorem next_true_true {n} (m : Nat) (x y : Fin n) (k : Nat) :
    reach (edge m) (k+1) (x,true) (y,true) ↔ reach (edge m) k (x,true) (y,true) ∨
      (∃ z : Fin n, reach (edge m) k (x,true) (z,false) ∧ ft m z y) := by
  simp [reach, Prod.exists, Bool.exists_bool, edge, tf, ft]

def Inv {n : Nat} (m : Nat) (k : Nat) (p : List Nat) : Prop :=
  Tag (n:=n) p 15 (fun e => reach (edge m) k (e 1,false) (e 2,false)) ∧
  Tag (n:=n) p 22 (fun e => reach (edge m) k (e 1,false) (e 2,true)) ∧
  Tag (n:=n) p 32 (fun e => reach (edge m) k (e 1,true) (e 2,false)) ∧
  Tag (n:=n) p 37 (fun e => reach (edge m) k (e 1,true) (e 2,true))
def GoodAnswer {n : Nat} (m : Nat) (k : Nat) (p : List Nat) : Prop :=
  Tag (n:=n) p 43 (fun _ => ¬ ∃ x : Fin n, reach (edge m) k (x,true) (x,false) ∧ reach (edge m) k (x,false) (x,true))
theorem roundSpec {n} (m : Nat) (hn : 1 ≤ n) (k : Nat) (p : List Nat)
    (hp : Inv (n:=n) m k p) : Inv (n:=n) m (k+1) (round n 3 m program p) ∧ GoodAnswer (n:=n) m (k+1) (round n 3 m program p) := by
  classical
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨pff,pft,ptf,ptt⟩ := hp
  have h1 (e : Env n) : Holds (round n 3 m program p) 1 e ↔ reach (edge m) k (e 1,false) (e 2,false) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=0) (r:=.prev 15) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    exact pff e
  have h2 (e : Env n) : Holds (round n 3 m program p) 2 e ↔ reach (edge m) k (e 1,false) (e 2,true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=1) (r:=.prev 22) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    exact pft e
  have h3 (e : Env n) : Holds (round n 3 m program p) 3 e ↔ reach (edge m) k (e 1,true) (e 2,false) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=2) (r:=.prev 32) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    exact ptf e
  have h4 (e : Env n) : Holds (round n 3 m program p) 4 e ↔ reach (edge m) k (e 1,true) (e 2,true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=3) (r:=.prev 37) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    exact ptt e
  have h5 (e : Env n) : Holds (round n 3 m program p) 5 e ↔ e 2 = e 3 := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=4) (r:=.eq 2 3) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem]
  have h6 (e : Env n) : Holds (round n 3 m program p) 6 e ↔ (reach (edge m) k (e 1,false) (e 2,true)) ∧ (e 2 = e 3) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=5) (r:=.and 2 5) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h2,h5]
  have h7 (e : Env n) : Holds (round n 3 m program p) 7 e ↔ reach (edge m) k (e 1,false) (e 3,true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=6) (r:=.ex 2 6) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h6,Function.update]
  have h8 (e : Env n) : Holds (round n 3 m program p) 8 e ↔ e 3 = e 2 := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=7) (r:=.eq 3 2) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem]
  have h9 (e : Env n) : Holds (round n 3 m program p) 9 e ↔ ¬ (e 3 = e 2) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=8) (r:=.not 8) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h8]
  have h10 (e : Env n) : Holds (round n 3 m program p) 10 e ↔ adj m (e 3) (e 2) = true := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=9) (r:=.E 3 2) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem]
  have h11 (e : Env n) : Holds (round n 3 m program p) 11 e ↔ ¬ (adj m (e 3) (e 2) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=10) (r:=.not 10) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h10]
  have h12 (e : Env n) : Holds (round n 3 m program p) 12 e ↔ tf m (e 3) (e 2) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=11) (r:=.and 9 11) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h9,h11,tf]
  have h13 (e : Env n) : Holds (round n 3 m program p) 13 e ↔ (reach (edge m) k (e 1,false) (e 3,true)) ∧ (tf m (e 3) (e 2)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=12) (r:=.and 7 12) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h7,h12]
  have h14 (e : Env n) : Holds (round n 3 m program p) 14 e ↔ ∃ v14 : Fin n, (reach (edge m) k (e 1,false) (v14,true)) ∧ (tf m (v14) (e 2)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=13) (r:=.ex 3 13) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h13,Function.update]
  have h15 (e : Env n) : Holds (round n 3 m program p) 15 e ↔ reach (edge m) (k+1) (e 1,false) (e 2,false) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=14) (r:=.or 1 14) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    rw [next_false_false]
    simp [Sem,h1,h14,ft]
  have h16 (e : Env n) : Holds (round n 3 m program p) 16 e ↔ (reach (edge m) k (e 1,false) (e 2,false)) ∧ (e 2 = e 3) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=15) (r:=.and 1 5) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h1,h5]
  have h17 (e : Env n) : Holds (round n 3 m program p) 17 e ↔ reach (edge m) k (e 1,false) (e 3,false) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=16) (r:=.ex 2 16) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h16,Function.update]
  have h18 (e : Env n) : Holds (round n 3 m program p) 18 e ↔ (reach (edge m) k (e 1,false) (e 3,false)) ∧ (adj m (e 3) (e 2) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=17) (r:=.and 17 10) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h17,h10]
  have h19 (e : Env n) : Holds (round n 3 m program p) 19 e ↔ ∃ v19 : Fin n, (reach (edge m) k (e 1,false) (v19,false)) ∧ (adj m (v19) (e 2) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=18) (r:=.ex 3 18) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h18,Function.update]
  have h20 (e : Env n) : Holds (round n 3 m program p) 20 e ↔ adj m (e 1) (e 2) = true := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=19) (r:=.E 1 2) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem]
  have h21 (e : Env n) : Holds (round n 3 m program p) 21 e ↔ (adj m (e 1) (e 2) = true) ∨ (∃ v19 : Fin n, (reach (edge m) k (e 1,false) (v19,false)) ∧ (adj m (v19) (e 2) = true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=20) (r:=.or 20 19) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h20,h19]
  have h22 (e : Env n) : Holds (round n 3 m program p) 22 e ↔ reach (edge m) (k+1) (e 1,false) (e 2,true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=21) (r:=.or 2 21) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    rw [next_false_true]
    simp [Sem,h2,h21,ft]
  have h23 (e : Env n) : Holds (round n 3 m program p) 23 e ↔ (reach (edge m) k (e 1,true) (e 2,true)) ∧ (e 2 = e 3) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=22) (r:=.and 4 5) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h4,h5]
  have h24 (e : Env n) : Holds (round n 3 m program p) 24 e ↔ reach (edge m) k (e 1,true) (e 3,true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=23) (r:=.ex 2 23) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h23,Function.update]
  have h25 (e : Env n) : Holds (round n 3 m program p) 25 e ↔ (reach (edge m) k (e 1,true) (e 3,true)) ∧ (tf m (e 3) (e 2)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=24) (r:=.and 24 12) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h24,h12]
  have h26 (e : Env n) : Holds (round n 3 m program p) 26 e ↔ ∃ v26 : Fin n, (reach (edge m) k (e 1,true) (v26,true)) ∧ (tf m (v26) (e 2)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=25) (r:=.ex 3 25) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h25,Function.update]
  have h27 (e : Env n) : Holds (round n 3 m program p) 27 e ↔ e 1 = e 2 := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=26) (r:=.eq 1 2) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem]
  have h28 (e : Env n) : Holds (round n 3 m program p) 28 e ↔ ¬ (e 1 = e 2) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=27) (r:=.not 27) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h27]
  have h29 (e : Env n) : Holds (round n 3 m program p) 29 e ↔ ¬ (adj m (e 1) (e 2) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=28) (r:=.not 20) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h20]
  have h30 (e : Env n) : Holds (round n 3 m program p) 30 e ↔ tf m (e 1) (e 2) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=29) (r:=.and 28 29) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h28,h29,tf]
  have h31 (e : Env n) : Holds (round n 3 m program p) 31 e ↔ (tf m (e 1) (e 2)) ∨ (∃ v26 : Fin n, (reach (edge m) k (e 1,true) (v26,true)) ∧ (tf m (v26) (e 2))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=30) (r:=.or 30 26) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h30,h26]
  have h32 (e : Env n) : Holds (round n 3 m program p) 32 e ↔ reach (edge m) (k+1) (e 1,true) (e 2,false) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=31) (r:=.or 3 31) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    rw [next_true_false]
    simp [Sem,h3,h31,ft]
  have h33 (e : Env n) : Holds (round n 3 m program p) 33 e ↔ (reach (edge m) k (e 1,true) (e 2,false)) ∧ (e 2 = e 3) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=32) (r:=.and 3 5) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h3,h5]
  have h34 (e : Env n) : Holds (round n 3 m program p) 34 e ↔ reach (edge m) k (e 1,true) (e 3,false) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=33) (r:=.ex 2 33) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h33,Function.update]
  have h35 (e : Env n) : Holds (round n 3 m program p) 35 e ↔ (reach (edge m) k (e 1,true) (e 3,false)) ∧ (adj m (e 3) (e 2) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=34) (r:=.and 34 10) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h34,h10]
  have h36 (e : Env n) : Holds (round n 3 m program p) 36 e ↔ ∃ v36 : Fin n, (reach (edge m) k (e 1,true) (v36,false)) ∧ (adj m (v36) (e 2) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=35) (r:=.ex 3 35) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h35,Function.update]
  have h37 (e : Env n) : Holds (round n 3 m program p) 37 e ↔ reach (edge m) (k+1) (e 1,true) (e 2,true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=36) (r:=.or 4 36) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    rw [next_true_true]
    simp [Sem,h4,h36,ft]
  have h38 (e : Env n) : Holds (round n 3 m program p) 38 e ↔ (reach (edge m) (k+1) (e 1,true) (e 2,false)) ∧ (reach (edge m) (k+1) (e 1,false) (e 2,true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=37) (r:=.and 32 22) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h32,h22]
  have h39 (e : Env n) : Holds (round n 3 m program p) 39 e ↔ (e 1 = e 2) ∧ ((reach (edge m) (k+1) (e 1,true) (e 2,false)) ∧ (reach (edge m) (k+1) (e 1,false) (e 2,true))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=38) (r:=.and 27 38) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h27,h38]
  have h40 (e : Env n) : Holds (round n 3 m program p) 40 e ↔ ∃ v40 : Fin n, (e 1 = v40) ∧ ((reach (edge m) (k+1) (e 1,true) (v40,false)) ∧ (reach (edge m) (k+1) (e 1,false) (v40,true))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=39) (r:=.ex 2 39) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h39,Function.update]
  have h41 (e : Env n) : Holds (round n 3 m program p) 41 e ↔ ∃ x : Fin n, reach (edge m) (k+1) (x,true) (x,false) ∧ reach (edge m) (k+1) (x,false) (x,true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=40) (r:=.ex 1 40) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h40,Function.update]
  have h42 (e : Env n) : Holds (round n 3 m program p) 42 e ↔ ¬ (∃ x : Fin n, reach (edge m) (k+1) (x,true) (x,false) ∧ reach (edge m) (k+1) (x,false) (x,true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=41) (r:=.not 41) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h41]
  have h43 (e : Env n) : Holds (round n 3 m program p) 43 e ↔ ¬ (∃ x : Fin n, reach (edge m) (k+1) (x,true) (x,false) ∧ reach (edge m) (k+1) (x,false) (x,true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=42) (r:=.ex 1 42) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h42,Function.update]
  exact ⟨⟨h15,h22,h32,h37⟩,h43⟩

theorem initial {n} (m : Nat)  : Inv (n:=n) m 0 (program.map fun _ => 0) := by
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

theorem everyRound {n} (m : Nat) (hn : 1 ≤ n) (k : Nat) :
    Inv (n:=n) m k (iter n 3 m program k (program.map fun _ => 0)) := by
  induction k with
  | zero => exact initial m
  | succ k ih =>
    rw [iterEnd]
    exact (roundSpec m hn k _ ih).1

theorem allBits {n m} (a : Fin n) (p : List Nat) {Q : Prop}
    (h : Tag (n:=n) (round n 3 m program p) 43 (fun _ => Q)) :
    getRel (round n 3 m program p) 43 = 2 ^ (n^3) - 1 ↔ Q := by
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
    · rw [rule_read (i:=42) (r:=.ex 1 42) program p (by rfl) (by decide) (by unfold positiveReads; decide)]
      simp [evalRule,tb_maskOf,ht]

def accepted (n m k : Nat) : Bool :=
  getRel (iter n 3 m program k (program.map fun _ => 0)) program.length == 2^(n^3)-1

theorem accepted_iff {n m k : Nat} (hn : 1 ≤ n) (hk : program.length * n^3 ≤ k) :
    accepted n m k = true ↔ Split n m := by
  have len : program.length = 43 := by decide
  have bound : Fintype.card ((Fin n × Bool) × (Fin n × Bool)) < k := by
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    have hle : n^2 ≤ n^3 := Nat.pow_le_pow_right hn (by decide)
    have hpos : 0 < n^2 := by positivity
    rw [show n * 2 * (n * 2) = 4 * n^2 by ring]
    rw [len] at hk
    omega
  obtain ⟨j,hj⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
  let p := iter n 3 m program j (program.map fun _ => 0)
  have good := (roundSpec m hn j p (everyRound m hn j)).2
  unfold accepted
  rw [hj,iterEnd,len,beq_iff_eq,allBits (⟨0,hn⟩ : Fin n) p good,criterion]
  simp only [← hj,complete _ bound]

end PEqualNP.Outside.L_lib_25089

open PEqualNP.UniformTemplate PEqualNP.Outside.L_lib_25089 in
theorem PEqualNP.Outside.L_lib_25089 : (∃ rules : List PEqualNP.UniformTemplate.Rule,
  PEqualNP.UniformTemplate.WellFormed 3 false rules = true ∧ rules.length ≤ 64 ∧
  ∀ n m : ℕ, 1 ≤ n →
    (∀ k : ℕ, rules.length * n ^ 3 ≤ k →
      (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n 3 m rules k (rules.map fun _ => 0)) rules.length == 2 ^ (n ^ 3) - 1) = PEqualNP.UniformTemplate.answer n 3 m rules) ∧
    (PEqualNP.UniformTemplate.answer n 3 m rules = true ↔
    (∃ k : ℕ → Bool, ∀ u v : ℕ, u < n → v < n → u ≠ v →
      (k u = true → k v = true → PEqualNP.UniformTemplate.adj m u v = true) ∧
      (k u = false → k v = false → PEqualNP.UniformTemplate.adj m u v = false)))) := by
  refine ⟨program,by decide,by decide,?_⟩
  intro n m hn
  have h := accepted_iff (m:=m) hn (Nat.le_refl (program.length * n^3))
  constructor
  · intro k hk
    exact Bool.eq_iff_iff.mpr ((accepted_iff (m:=m) hn hk).trans h.symm)
  · exact h
