import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Logic.Function.Basic
import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_24590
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

def Four {n} (m : Nat) (a b c d : Fin n) : Prop :=
  adj m a b = true ∧ adj m a c = true ∧ adj m a d = true ∧
  adj m b c = true ∧ adj m b d = true ∧ adj m c d = true

theorem colorCriterion {n m : Nat} (p : Fin n → Nat) (inj : Function.Injective p)
    (peo : ∀ v u w : Fin n, u ≠ w → adj m v u = true → adj m v w = true →
      p v < p u → p v < p w → adj m u w = true) :
    threeCol n m = true ↔ ¬ ∃ a b c d : Fin n, Four m a b c d := by
  classical
  rw [graphColor]
  constructor
  · rintro ⟨col,proper⟩ ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd⟩
    have h₁ := proper _ _ hab
    have h₂ := proper _ _ hac
    have h₃ := proper _ _ had
    have h₄ := proper _ _ hbc
    have h₅ := proper _ _ hbd
    have h₆ := proper _ _ hcd
    omega
  · intro noFour
    let Proper (S : Finset (Fin n)) (c : Fin n → Fin 3) : Prop :=
      ∀ x ∈ S, ∀ y ∈ S, adj m x y = true → c x ≠ c y
    have paint (k : Nat) : ∀ S : Finset (Fin n), S.card ≤ k → ∃ c, Proper S c := by
      induction k with
      | zero =>
        intro S h
        have hS : S = ∅ := Finset.card_eq_zero.mp (by omega)
        subst S
        exact ⟨fun _ => 0, by simp [Proper]⟩
      | succ k ih =>
        intro S hS
        by_cases ne : S.Nonempty
        · obtain ⟨v,hv,minimum⟩ := S.exists_min_image p ne
          let rest := S.erase v
          have small : rest.card ≤ k := by
            have := Finset.card_erase_lt_of_mem hv
            dsimp [rest]; omega
          obtain ⟨c,hc⟩ := ih rest small
          have higher {u} (hu : u ∈ rest) : p v < p u := by
            obtain ⟨hne,hs⟩ := Finset.mem_erase.mp hu
            exact lt_of_le_of_ne (minimum u hs) (fun e => hne (inj e).symm)
          have fresh : ∃ j : Fin 3, ∀ u ∈ rest, adj m v u = true → c u ≠ j := by
            by_contra! h
            obtain ⟨a,ha,ea,ca⟩ := h 0
            obtain ⟨b,hb,eb,cb⟩ := h 1
            obtain ⟨d,hd,ed,cd⟩ := h 2
            have nab : a ≠ b := by rintro rfl; omega
            have nad : a ≠ d := by rintro rfl; omega
            have nbd : b ≠ d := by rintro rfl; omega
            exact noFour ⟨v,a,b,d,ea,eb,ed,
              peo v a b nab ea eb (higher ha) (higher hb),
              peo v a d nad ea ed (higher ha) (higher hd),
              peo v b d nbd eb ed (higher hb) (higher hd)⟩
          obtain ⟨j,hj⟩ := fresh
          refine ⟨fun x => if x = v then j else c x,?_⟩
          intro x hx y hy edge
          by_cases ex : x = v
          · subst x
            by_cases ey : y = v
            · subst y; simp [adj] at edge
            · simpa [ey] using (hj y (Finset.mem_erase.mpr ⟨ey,hy⟩) edge).symm
          · by_cases ey : y = v
            · subst y
              rw [adjS] at edge
              simpa [ex] using hj x (Finset.mem_erase.mpr ⟨ex,hx⟩) edge
            · simpa [ex,ey] using hc x (Finset.mem_erase.mpr ⟨ex,hx⟩) y (Finset.mem_erase.mpr ⟨ey,hy⟩) edge
        · have hs := Finset.not_nonempty_iff_eq_empty.mp ne
          subst S
          exact ⟨fun _ => 0, by simp [Proper]⟩
    obtain ⟨c,hc⟩ := paint _ Finset.univ (Nat.le_refl _)
    exact ⟨c,fun x y => hc x (Finset.mem_univ _) y (Finset.mem_univ _)⟩

def Near {n} (m k : Nat) (x : Fin n) := k < n ∧ adj m k x = true

theorem hasGap {n k} (x : Fin n) :
    (∃ u : Fin n, u < x ∧ ¬ u.val < k) ↔ k < x.val := by
  constructor
  · rintro ⟨u,hu,hk⟩
    change u.val < x.val at hu
    omega
  · intro h; exact ⟨⟨k,lt_trans h x.isLt⟩,h,lt_irrefl _⟩

theorem near_iff {n m k} (v : Fin n) :
    (∃ u : Fin n, u.val = k ∧ adj m u v = true) ↔ Near m k v := by
  constructor
  · rintro ⟨u,rfl,e⟩
    exact ⟨u.isLt,e⟩
  · rintro ⟨h,e⟩
    exact ⟨⟨k,h⟩,rfl,e⟩

def Seen (n m k : Nat) := ∃ a b c d : Fin n, a.val < k ∧ Four m a b c d
def Found (n m k : Nat) := ∃ b c d : Fin n,
  ((adj m b c = true ∧ adj m b d = true) ∧ adj m c d = true) ∧
  ((Near m k b ∧ Near m k c) ∧ Near m k d)

theorem seen_next {n m k} : (Seen n m k ∨ Found n m k) ↔ Seen n m (k+1) := by
  constructor
  · rintro (⟨a,b,c,d,h,f⟩ | ⟨b,c,d,⟨⟨bc,bd⟩,cd⟩,⟨⟨hk,kb⟩,_,kc⟩,_,kd⟩)
    · exact ⟨a,b,c,d,by omega,f⟩
    · exact ⟨⟨k,hk⟩,b,c,d,Nat.lt_succ_self k,kb,kc,kd,bc,bd,cd⟩
  · rintro ⟨a,b,c,d,h,f⟩
    by_cases ha : a.val < k
    · exact Or.inl ⟨a,b,c,d,ha,f⟩
    · have he : a.val = k := by omega
      subst k
      obtain ⟨ab,ac,ad,bc,bd,cd⟩ := f
      exact Or.inr ⟨b,c,d,⟨⟨bc,bd⟩,cd⟩,⟨⟨a.isLt,ab⟩,a.isLt,ac⟩,a.isLt,ad⟩

def program : List Rule := [
  .prev 9,
  .lt 1 2,
  .not 1,
  .and 2 3,
  .ex 1 4,
  .not 5,
  .eq 1 2,
  .and 7 6,
  .ex 2 8,
  .and 9 3,
  .E 1 2,
  .and 10 11,
  .ex 1 12,
  .and 7 13,
  .ex 2 14,
  .eq 3 2,
  .and 16 13,
  .ex 2 17,
  .E 1 3,
  .E 2 3,
  .and 11 19,
  .and 21 20,
  .and 15 13,
  .and 23 18,
  .and 22 24,
  .ex 3 25,
  .ex 2 26,
  .ex 1 27,
  .prev 30,
  .or 29 28,
  .not 30,
  .ex 1 31
]

def Inv (n m k : Nat) (s : List Nat) : Prop :=
  (∀ e : Env n, Holds s 9 e ↔ (e 1).val < k) ∧
  (∀ e : Env n, Holds s 30 e ↔ Seen n m k)

theorem step {n m k : Nat} (hn : 1 ≤ n) (p : List Nat) (inv : Inv n m k p) :
    Inv n m (k+1) (round n 3 m program p) ∧
    (∀ e : Env n, Holds (round n 3 m program p) 32 e ↔ ¬ Seen n m (k+1)) := by
  classical
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨priorVertices,latched⟩ := inv
  have h1 (e : Env n) : Holds (round n 3 m program p) 1 e ↔ (e 1).val < k := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 0) (r := .prev 9) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    exact priorVertices e
  have h2 (e : Env n) : Holds (round n 3 m program p) 2 e ↔ (e 1) < (e 2) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 1) (r := .lt 1 2) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem]
  have h3 (e : Env n) : Holds (round n 3 m program p) 3 e ↔ ¬ ((e 1).val < k) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 2) (r := .not 1) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h1]
  have h4 (e : Env n) : Holds (round n 3 m program p) 4 e ↔ ((e 1) < (e 2)) ∧ (¬ ((e 1).val < k)) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 3) (r := .and 2 3) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h2, h3]
  have h5 (e : Env n) : Holds (round n 3 m program p) 5 e ↔ k < (e 2).val := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 4) (r := .ex 1 4) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    apply Iff.trans _ (hasGap (e 2))
    simp [Sem, h4, Function.update]
  have h6 (e : Env n) : Holds (round n 3 m program p) 6 e ↔ (e 2).val < k+1 := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 5) (r := .not 5) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h5] <;> omega
  have h7 (e : Env n) : Holds (round n 3 m program p) 7 e ↔ (e 1) = (e 2) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 6) (r := .eq 1 2) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem]
  have h8 (e : Env n) : Holds (round n 3 m program p) 8 e ↔ ((e 1) = (e 2)) ∧ ((e 2).val < k+1) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 7) (r := .and 7 6) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h7, h6]
  have h9 (e : Env n) : Holds (round n 3 m program p) 9 e ↔ (e 1).val < k+1 := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 8) (r := .ex 2 8) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h8, Function.update]
  have h10 (e : Env n) : Holds (round n 3 m program p) 10 e ↔ (e 1).val = k := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 9) (r := .and 9 3) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h9, h3] <;> omega
  have h11 (e : Env n) : Holds (round n 3 m program p) 11 e ↔ adj m (e 1) (e 2) = true := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 10) (r := .E 1 2) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem]
  have h12 (e : Env n) : Holds (round n 3 m program p) 12 e ↔ ((e 1).val = k) ∧ (adj m (e 1) (e 2) = true) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 11) (r := .and 10 11) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h10, h11]
  have h13 (e : Env n) : Holds (round n 3 m program p) 13 e ↔ Near m k (e 2) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 12) (r := .ex 1 12) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    apply Iff.trans _ (near_iff (e 2))
    simp [Sem, h12, Function.update]
  have h14 (e : Env n) : Holds (round n 3 m program p) 14 e ↔ ((e 1) = (e 2)) ∧ (Near m k (e 2)) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 13) (r := .and 7 13) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h7, h13]
  have h15 (e : Env n) : Holds (round n 3 m program p) 15 e ↔ Near m k (e 1) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 14) (r := .ex 2 14) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h14, Function.update]
  have h16 (e : Env n) : Holds (round n 3 m program p) 16 e ↔ (e 3) = (e 2) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 15) (r := .eq 3 2) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem]
  have h17 (e : Env n) : Holds (round n 3 m program p) 17 e ↔ ((e 3) = (e 2)) ∧ (Near m k (e 2)) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 16) (r := .and 16 13) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h16, h13]
  have h18 (e : Env n) : Holds (round n 3 m program p) 18 e ↔ Near m k (e 3) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 17) (r := .ex 2 17) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h17, Function.update]
  have h19 (e : Env n) : Holds (round n 3 m program p) 19 e ↔ adj m (e 1) (e 3) = true := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 18) (r := .E 1 3) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem]
  have h20 (e : Env n) : Holds (round n 3 m program p) 20 e ↔ adj m (e 2) (e 3) = true := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 19) (r := .E 2 3) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem]
  have h21 (e : Env n) : Holds (round n 3 m program p) 21 e ↔ (adj m (e 1) (e 2) = true) ∧ (adj m (e 1) (e 3) = true) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 20) (r := .and 11 19) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h11, h19]
  have h22 (e : Env n) : Holds (round n 3 m program p) 22 e ↔ ((adj m (e 1) (e 2) = true) ∧ (adj m (e 1) (e 3) = true)) ∧ (adj m (e 2) (e 3) = true) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 21) (r := .and 21 20) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h21, h20]
  have h23 (e : Env n) : Holds (round n 3 m program p) 23 e ↔ (Near m k (e 1)) ∧ (Near m k (e 2)) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 22) (r := .and 15 13) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h15, h13]
  have h24 (e : Env n) : Holds (round n 3 m program p) 24 e ↔ ((Near m k (e 1)) ∧ (Near m k (e 2))) ∧ (Near m k (e 3)) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 23) (r := .and 23 18) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h23, h18]
  have h25 (e : Env n) : Holds (round n 3 m program p) 25 e ↔ (((adj m (e 1) (e 2) = true) ∧ (adj m (e 1) (e 3) = true)) ∧ (adj m (e 2) (e 3) = true)) ∧ (((Near m k (e 1)) ∧ (Near m k (e 2))) ∧ (Near m k (e 3))) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 24) (r := .and 22 24) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h22, h24]
  have h26 (e : Env n) : Holds (round n 3 m program p) 26 e ↔ ∃ v26 : Fin n, (((adj m (e 1) (e 2) = true) ∧ (adj m (e 1) (v26) = true)) ∧ (adj m (e 2) (v26) = true)) ∧ (((Near m k (e 1)) ∧ (Near m k (e 2))) ∧ (Near m k (v26))) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 25) (r := .ex 3 25) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h25, Function.update]
  have h27 (e : Env n) : Holds (round n 3 m program p) 27 e ↔ ∃ v27 : Fin n, ∃ v26 : Fin n, (((adj m (e 1) (v27) = true) ∧ (adj m (e 1) (v26) = true)) ∧ (adj m (v27) (v26) = true)) ∧ (((Near m k (e 1)) ∧ (Near m k (v27))) ∧ (Near m k (v26))) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 26) (r := .ex 2 26) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h26, Function.update]
  have h28 (e : Env n) : Holds (round n 3 m program p) 28 e ↔ Found n m k := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 27) (r := .ex 1 27) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h27, Function.update, Found]
  have h29 (e : Env n) : Holds (round n 3 m program p) 29 e ↔ Seen n m k := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 28) (r := .prev 30) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    exact latched e
  have h30 (e : Env n) : Holds (round n 3 m program p) 30 e ↔ Seen n m (k+1) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 29) (r := .or 29 28) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    apply Iff.trans _ seen_next
    simp [Sem, h29, h28]
  have h31 (e : Env n) : Holds (round n 3 m program p) 31 e ↔ ¬ (Seen n m (k+1)) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 30) (r := .not 30) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h30]
  have h32 (e : Env n) : Holds (round n 3 m program p) 32 e ↔ ¬ Seen n m (k+1) := by
    apply (ruleSem (rules := program) (p := p) (m := m) (i := 31) (r := .ex 1 31) rfl (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem, h31, Function.update]
  exact ⟨⟨h9,h30⟩,h32⟩

theorem iterEnd (n m : Nat) : ∀ k (s : List Nat),
    iter n 3 m program (k+1) s = round n 3 m program (iter n 3 m program k s) := by
  intro k; induction k with
  | zero => intro s; rfl
  | succ k ih => intro s; exact ih (round n 3 m program s)

theorem everyRound {n m : Nat} (hn : 1 ≤ n) (k : Nat) :
    Inv n m k (iter n 3 m program k (program.map fun _ => 0)) := by
  induction k with
  | zero =>
    have hz (i : Nat) : getRel (program.map fun _ => 0) i = 0 := by
      simp [getRel,List.getD_eq_getElem?_getD,List.getElem?_map]
    change Inv n m 0 (program.map fun _ => 0)
    simp only [Inv,Holds,hz]
    simp [Seen]
  | succ k ih =>
    rw [iterEnd]
    exact (step hn _ ih).1

theorem allBits {n m} (a : Fin n) (p : List Nat) {Q : Prop}
    (h : ∀ e : Env n, Holds (round n 3 m program p) 32 e ↔ Q) :
    getRel (round n 3 m program p) 32 = 2 ^ (n^3) - 1 ↔ Q := by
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
    · rw [rule_read (i:=31) (r:=.ex 1 31) program p (by rfl) (by decide) (by unfold positiveReads; decide)]
      simp [evalRule,tb_maskOf,ht]

theorem finalAnswer {n m : Nat} (hn : 1 ≤ n) :
    answer n 3 m program = true ↔ ¬ ∃ a b c d : Fin n, Four m a b c d := by
  let K := program.length * n^3
  have len : program.length = 32 := by decide
  have cover : n ≤ K := by
    have : n^1 ≤ n^3 := Nat.pow_le_pow_right hn (by decide)
    simp only [pow_one] at this
    dsimp [K]; rw [len]; omega
  obtain ⟨j,hj⟩ : ∃ j, K = j+1 := ⟨K-1,by omega⟩
  let p := iter n 3 m program j (program.map fun _ => 0)
  have hh := (step (m:=m) hn p (everyRound hn j)).2
  change (getRel (iter n 3 m program K (program.map fun _ => 0)) program.length == 2^(n^3)-1) = true ↔ _
  rw [hj,iterEnd,len,beq_iff_eq,allBits (⟨0,hn⟩ : Fin n) p hh]
  have all : Seen n m (j+1) ↔ ∃ a b c d : Fin n, Four m a b c d := by
    constructor
    · rintro ⟨a,b,c,d,_,f⟩; exact ⟨a,b,c,d,f⟩
    · rintro ⟨a,b,c,d,f⟩; exact ⟨a,b,c,d,lt_of_lt_of_le a.isLt (hj ▸ cover),f⟩
  exact not_congr all

end PEqualNP.Outside.L_lib_24590

open PEqualNP.UniformTemplate PEqualNP.Outside.L_lib_24590 in
theorem PEqualNP.Outside.L_lib_24590 : (∃ rules : List PEqualNP.UniformTemplate.Rule,
  PEqualNP.UniformTemplate.WellFormed 3 true rules = true ∧ rules.length ≤ 96 ∧
  ∀ n m : ℕ, 1 ≤ n →
    (∃ p : ℕ → ℕ, (∀ u v : ℕ, u < n → v < n → u ≠ v → p u ≠ p v) ∧
      ∀ v u w : ℕ, v < n → u < n → w < n → u ≠ w →
        PEqualNP.UniformTemplate.adj m v u = true → PEqualNP.UniformTemplate.adj m v w = true → p v < p u → p v < p w →
        PEqualNP.UniformTemplate.adj m u w = true) →
    PEqualNP.UniformTemplate.answer n 3 m rules = PEqualNP.UniformTemplate.threeCol n m) := by
  refine ⟨program,by decide,by decide,?_⟩
  rintro n m hn ⟨p,inj,peo⟩
  apply Bool.eq_iff_iff.mpr
  apply (finalAnswer hn).trans
  symm
  apply colorCriterion (fun x => p x)
  · intro u v h
    by_contra ne
    exact (inj u v u.isLt v.isLt (fun e => ne (Fin.ext e))) h
  · intro v u w ne vu vw hu hw
    exact peo v u w v.isLt u.isLt w.isLt (fun e => ne (Fin.ext e)) vu vw hu hw
