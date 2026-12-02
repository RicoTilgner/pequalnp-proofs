import PEqualNP.Defs
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.V_meta_124934__k14_aux.Lanes
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)
def build : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => build k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, build k (insert z av))
def reachAv : ℕ → Finset α → Finset α → Prop
  | 0, av0, av => av ⊆ av0
  | u + 1, av0, av => reachAv u av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, reachAv u (insert z av0) av) ∨
      (∃ a ∈ av0, ∃ z ∈ uop a, reachAv u (insert z av0) av)
def stepOk (A : Finset α) (z : α) : Prop :=
  (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b) ∨ (∃ a, A = {a} ∧ z ∈ uop a)
def liveStep (s : Finset α) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, stepOk bop uop A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def liveTrace : List α → Finset α → Prop
  | [], s => s = {goal}
  | z :: zs, s => ∃ s', liveStep bop uop s z s' ∧ liveTrace zs s'
variable {bop uop goal}
theorem build_mono {k n : ℕ} {av : Finset α} (h : build bop uop goal k av) (hle : k ≤ n) :
    build bop uop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih
theorem build_subset {k : ℕ} {av1 av2 : Finset α} (h : build bop uop goal k av1) (hsub : av1 ⊆ av2) :
    build bop uop goal k av2 := by
  induction k generalizing av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem reachAv_subset_right {u : ℕ} {av0 av1 av2 : Finset α}
    (h : reachAv bop uop u av0 av1) (hsub : av2 ⊆ av1) : reachAv bop uop u av0 av2 := by
  induction u generalizing av0 with
  | zero => exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem reachAv_build {u m : ℕ} {av0 av : Finset α}
    (hr : reachAv bop uop u av0 av) (hb : build bop uop goal m av) :
    build bop uop goal (u + m) av0 := by
  induction u generalizing av0 with
  | zero => simpa using build_subset hb hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem reachAv_snoc_noop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av) :
    reachAv bop uop (u + 1) av0 av := Or.inl h
theorem reachAv_snoc_bop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    reachAv bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)
theorem reachAv_snoc_uop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    reachAv bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inr ⟨a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)
theorem liveStep_reachAv {u : ℕ} {av0 s s' : Finset α} {z : α}
    (hr : reachAv bop uop u av0 s) (hs : liveStep bop uop s z s') :
    reachAv bop uop (u + 1) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_bop hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_uop hr ha hz) (Finset.insert_subset_insert z hsub)
theorem compress_trace {k : ℕ} {av : Finset α} (h : build bop uop goal k av) :
    ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, liveTrace bop uop goal zs s := by
  induction k generalizing av with
  | zero => exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · obtain ⟨zs, hlen, s, hs, htr⟩ := ih skip
      exact ⟨zs, Nat.le_succ_of_le hlen, s, hs, htr⟩
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := ({a, b} : Finset α) ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          ⟨{a, b}, rest, Or.inl ⟨a, b, hab, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := {a} ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.singleton_subset_iff.mpr ha) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          ⟨{a}, rest, Or.inr ⟨a, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
theorem liveTrace_to_build {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) :
    build bop uop goal zs.length s := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
    have hb := ih htl
    have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, build_subset hb hsub⟩)
    · exact Or.inr (Or.inr ⟨a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, build_subset hb hsub⟩)
theorem liveTrace_card {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) :
    s.card ≤ zs.length + 1 := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; simp [h]
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := ih htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨a, b, _, rfl, _⟩ | ⟨a, rfl, _⟩
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      simp only [List.length_cons]; omega
    · simp only [Finset.card_singleton, List.length_cons] at hu ⊢; omega
theorem liveTrace_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    obtain ⟨w, hw, hD⟩ := ih htl
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, hz⟩
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨a, Finset.mem_union_left _ (by simp), huop a w hz hD⟩
    · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
theorem liveTrace_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) (hc : s.card = zs.length + 1) :
    ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, _⟩
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard' : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      obtain ⟨w, hw, hD⟩ := ih htl hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · simp only [Finset.card_singleton, List.length_cons] at hu hc; omega
end Live
section Por
variable (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) (goal : ℕ)
def liveStepPor (ls : ℕ) (s : Finset ℕ) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, stepOk bop uop A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def livePor : ℕ → List ℕ → Finset ℕ → Prop
  | _, [], s => s = {goal}
  | ls, z :: zs, s => ∃ s', liveStepPor bop uop ls s z s' ∧ livePor z zs s'
variable {bop uop goal}
theorem livePor_to_trace {ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : livePor bop uop goal ls zs s) :
    liveTrace bop uop goal zs s := by
  induction zs generalizing ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    exact ⟨s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩
lemma swap_or_shorten {s0 s1 s2 : Finset ℕ} {z1 z2 : ℕ}
    (h1 : liveStep bop uop s0 z1 s1) (h2 : liveStep bop uop s1 z2 s2)
    (hnot : ¬ liveStepPor bop uop z1 s1 z2 s2) :
    (∃ s' ⊆ s0, liveStep bop uop s' z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, liveStep bop uop s0 z2 sm ∧ liveStep bop uop sm z1 s2) := by
  rcases h1 with ⟨A1, r1, hok1, hz1_0, hs0, hs1⟩
  rcases h2 with ⟨A2, r2, hok2, hz2_1, hs1', hs2⟩
  have hne : z1 ≠ z2 := fun he => hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
  have hcond : ¬ (z1 = 0 ∨ z1 ∈ A2 ∨ z1 < z2) := fun hc =>
    hnot ⟨A2, r2, hok2, hc, hz2_1, hs1', hs2⟩
  have hz1_nA2 : z1 ∉ A2 := fun hm => hcond (Or.inr (Or.inl hm))
  have hlt : z2 < z1 := by
    have hle : z2 ≤ z1 := Nat.le_of_not_lt (fun h => hcond (Or.inr (Or.inr h)))
    omega
  have hz1_r2 : z1 ∈ r2 := by
    have hm : z1 ∈ A2 ∪ r2 := hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
  let Q := r2.erase z1
  have hz1_nQ : z1 ∉ Q := Finset.notMem_erase z1 r2
  have hr2_eq : r2 = insert z1 Q := (Finset.insert_erase hz1_r2).symm
  have hz1_nr1 : z1 ∉ r1 := fun hm => hz1_0 (hs0 ▸ Finset.mem_union_right _ hm)
  have hr1_eq : r1 = A2 ∪ Q := by
    ext x
    have hmem : x ∈ insert z1 r1 ↔ x ∈ insert z1 (A2 ∪ Q) := by
      have : insert z1 r1 = A2 ∪ insert z1 Q := by rw [← hs1, hs1', ← hr2_eq]
      rw [this, Finset.union_insert]
    by_cases hx : x = z1
    · subst hx; simp [hz1_nr1, hz1_nA2, hz1_nQ]
    · simpa [Finset.mem_insert, hx] using hmem
  by_cases hz2_0 : z2 ∈ s0
  · left
    have hz2_nr1 : z2 ∉ r1 := fun hm => hz2_1 (hs1 ▸ Finset.mem_insert_of_mem hm)
    have hz2_A1 : z2 ∈ A1 := (Finset.mem_union.mp (hs0 ▸ hz2_0)).resolve_right hz2_nr1
    refine ⟨A1 ∪ Q, ?_, A1, insert z2 Q, hok1, ?_, ?_, ?_⟩
    · rw [hs0, hr1_eq]; exact Finset.union_subset_union_right Finset.subset_union_right
    · intro hm; exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm)
    · ext x; simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hz2_A1
        · exact Or.inr h
    · rw [hs2, hr2_eq, Finset.insert_comm]
  · right
    refine ⟨hlt, insert z2 (A1 ∪ Q),
      ⟨A2, A1 ∪ Q, hok2, hz2_0, ?_, rfl⟩,
      ⟨A1, insert z2 Q, hok1, ?_, ?_, ?_⟩⟩
    · rw [hs0, hr1_eq]; ext x; simp only [Finset.mem_union]; tauto
    · intro hm; rcases Finset.mem_insert.mp hm with he | hm'
      · exact hne he
      · exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm')
    · rw [Finset.union_insert]
    · rw [hs2, hr2_eq, Finset.insert_comm]
def listLex : List ℕ → List ℕ → Prop
  | [], [] => False
  | a :: xs, b :: ys => a < b ∨ (a = b ∧ listLex xs ys)
  | _, _ => False
lemma listLex_irrefl : ∀ xs, ¬ listLex xs xs
  | [] => id
  | _ :: xs => fun h => by rcases h with hlt | ⟨_, htl⟩; exact Nat.lt_irrefl _ hlt; exact listLex_irrefl xs htl
lemma listLex_append_left (pfx : List ℕ) {xs ys : List ℕ} (h : listLex xs ys) :
    listLex (pfx ++ xs) (pfx ++ ys) := by
  induction pfx with
  | nil => exact h
  | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩
lemma exists_lex_min : ∀ (t : ℕ) (P : List ℕ → Prop),
    (∃ xs, xs.length = t ∧ P xs) →
    ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ listLex ys xs := by
  intro t; induction t with
  | zero =>
    intro P ⟨xs, hlen, hP⟩
    have hx : xs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hx
    exact ⟨[], rfl, hP, fun ys hly _ => by rw [List.eq_nil_of_length_eq_zero hly]; exact id⟩
  | succ t ih =>
    intro P hex
    classical
    have hex_hd : ∃ a : ℕ, ∃ tl : List ℕ, tl.length = t ∧ P (a :: tl) := by
      rcases hex with ⟨xs, hlen, hP⟩
      cases xs with
      | nil => simp at hlen
      | cons a tl => exact ⟨a, tl, Nat.succ.inj hlen, hP⟩
    let a0 := Nat.find hex_hd
    have ha0 : ∃ tl : List ℕ, tl.length = t ∧ P (a0 :: tl) := Nat.find_spec hex_hd
    obtain ⟨tl0, htl_len, htl_P, htl_min⟩ := ih (fun tl => P (a0 :: tl)) ha0
    refine ⟨a0 :: tl0, by simp [htl_len], htl_P, fun ys hly hPy hlex => ?_⟩
    cases ys with
    | nil => simp at hly
    | cons b yt =>
      rcases hlex with hlt | ⟨rfl, hlex'⟩
      · exact Nat.find_min hex_hd hlt ⟨yt, Nat.succ.inj hly, hPy⟩
      · exact htl_min yt (Nat.succ.inj hly) hPy hlex'
def traceReach (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : List ℕ → Finset ℕ → Finset ℕ → Prop
  | [], s0, s => s = s0
  | z :: zs, s0, s => ∃ sm, liveStep bop uop s0 z sm ∧ traceReach bop uop zs sm s
lemma traceReach_append {p q : List ℕ} {s0 s1 s2 : Finset ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : traceReach bop uop q s1 s2) :
    traceReach bop uop (p ++ q) s0 s2 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩
lemma traceReach_snoc {p : List ℕ} {s0 s1 s2 : Finset ℕ} {z : ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : liveStep bop uop s1 z s2) :
    traceReach bop uop (p ++ [z]) s0 s2 :=
  traceReach_append h1 ⟨s2, h2, rfl⟩
lemma traceReach_to_liveTrace {p q : List ℕ} {s0 s1 : Finset ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : liveTrace bop uop goal q s1) :
    liveTrace bop uop goal (p ++ q) s0 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩
lemma traceReach_reachAv {p : List ℕ} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : traceReach bop uop p s0 s) :
    reachAv bop uop p.length av0 s := by
  have h0 : reachAv bop uop 0 av0 s0 := hsub
  have go : ∀ (p : List ℕ) (u : ℕ) (s1 s2 : Finset ℕ),
      reachAv bop uop u av0 s1 → traceReach bop uop p s1 s2 → reachAv bop uop (u + p.length) av0 s2 := by
    intro p; induction p with
    | nil => intro u s1 s2 hr heq; subst heq; simpa using hr
    | cons z p ih =>
      intro u s1 s2 hr ⟨sm, hst, htr⟩
      have hr' := liveStep_reachAv hr hst
      have res := ih (u + 1) sm s2 hr' htr
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
  simpa using go p 0 s0 s h0 h
lemma suffix_por_of_min {t : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal zs s)
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, liveTrace bop uop goal ys s') → ¬ listLex ys full_zs) :
    ∀ (sfx : List ℕ) (pfx : List ℕ) (s : Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      traceReach bop uop pfx s0 s →
      liveTrace bop uop goal sfx s →
      livePor bop uop goal (pfx.getLastD 0) sfx s := by
  intro sfx; induction sfx with
  | nil => intro pfx s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx s heq_full hlen hreach htr
    rcases htr with ⟨s_next, hst2, htr_tl⟩
    have hpor2 : liveStepPor bop uop (pfx.getLastD 0) s z2 s_next := by
      cases hpeq : pfx.reverse with
      | nil =>
        have hp : pfx = [] := List.reverse_eq_nil_iff.mp hpeq
        subst hp
        rcases hst2 with ⟨A, rest, hok, hz, hs, hs'⟩
        exact ⟨A, rest, hok, Or.inl rfl, hz, hs, hs'⟩
      | cons z1 prev_rev =>
        have hp : pfx = prev_rev.reverse ++ [z1] := by
          have := congrArg List.reverse hpeq; simpa using this
        have hlast : pfx.getLastD 0 = z1 := by rw [hp]; simp
        rw [hlast]
        by_contra hnot
        have hsplit : ∃ s_prev, traceReach bop uop prev_rev.reverse s0 s_prev ∧ liveStep bop uop s_prev z1 s := by
          rw [hp] at hreach
          have go : ∀ L s_cur, traceReach bop uop (L ++ [z1]) s_cur s →
              ∃ s_prev, traceReach bop uop L s_cur s_prev ∧ liveStep bop uop s_prev z1 s := by
            intro L; induction L with
            | nil =>
              intro s_cur hr
              simp only [List.nil_append] at hr
              unfold traceReach at hr
              rcases hr with ⟨sm, hs1, hsm⟩
              unfold traceReach at hsm; subst hsm
              exact ⟨s_cur, rfl, hs1⟩
            | cons u us ihp =>
              intro s_cur hr
              change ∃ sm, liveStep bop uop s_cur u sm ∧ traceReach bop uop (us ++ [z1]) sm s at hr
              rcases hr with ⟨sm, hsu, htr_u⟩
              obtain ⟨s_prev, htr_p, hst1⟩ := ihp sm htr_u
              exact ⟨s_prev, ⟨sm, hsu, htr_p⟩, hst1⟩
          exact go prev_rev.reverse s0 hreach
        obtain ⟨s_prev, hr_prev, hst1⟩ := hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · have hr_av : reachAv bop uop prev_rev.reverse.length av0 s' :=
            reachAv_subset_right (traceReach_reachAv hs0 hr_prev) hs'sub
          have htr_short : liveTrace bop uop goal (z1 :: sfx) s' := ⟨s_next, hst_short, htr_tl⟩
          have hb_tl : build bop uop goal (1 + sfx.length) s' := by
            simpa [Nat.add_comm] using liveTrace_to_build htr_short
          have hb_all : build bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) av0 :=
            reachAv_build hr_av hb_tl
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := compress_trace hb_all
          have hlt_t : zs'.length < t := by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have htr_ys : liveTrace bop uop goal ys s0 :=
            traceReach_to_liveTrace hr_prev ⟨sm, hst_a, ⟨s_next, hst_b, htr_tl⟩⟩
          have hlen_ys : ys.length = t := by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex : listLex ys full_zs := by
            have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach' : traceReach bop uop (pfx ++ [z2]) s0 s_next := traceReach_snoc hreach hst2
    have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
    have htl_por := ih (pfx ++ [z2]) s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    exact ⟨s_next, hpor2, htl_por⟩
theorem exists_min_por {k : ℕ} {av0 : Finset ℕ} (h : build bop uop goal k av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, livePor bop uop goal 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := compress_trace h
  have hex : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal zs s :=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t := Nat.find hex
  have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal zs s := Nat.find_spec hex
  have hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal zs s := by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩ :=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, liveTrace bop uop goal xs s) ht_spec
  refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
  have hpor := suffix_por_of_min hs hmin_len hlex_min zs [] s rfl hzs_len rfl htr
  simpa using hpor
end Por
section Lists
theorem all_first {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
    (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
  rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl
theorem all_next {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
    (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
    (L.drop s).all f = true := by
  have h2' : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl
theorem all_map_eq {α β : Type} (L : List α) (g : α → β) (f : β → Bool)
    (h : (L.map g).all f = true) : L.all (fun x => f (g x)) = true := by
  simpa [List.all_map] using h
theorem ball_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h
theorem ball_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)
theorem singleton_list_map {α : Type} {f : α → ℕ} {goal : ℕ} {ws : List α}
    (hn : (ws.map f).Nodup) (hs : (ws.map f).toFinset = {goal}) :
    ∃ a, ws = [a] ∧ f a = goal := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => exact ⟨w, rfl, by simpa using hs⟩
    | cons => simp at hc
lemma split_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
    ∃ l0 l1 post, ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha'
    · rcases hb with rfl | hb'
      · exact absurd rfl hab
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem hb'
        exact ⟨[], l1, post, Or.inl rfl⟩
    · rcases hb with rfl | hb'
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr rfl⟩
      · obtain ⟨l0, l1, post, h | h⟩ := ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩
end Lists
section BitPacked
lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl
def laneVal (x l : ℕ) : ℕ := (x >>> (6 * l)) &&& 63
lemma laneVal_eq (x l : ℕ) : laneVal x l = (x / 64 ^ l) % 64 := by
  unfold laneVal
  have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
  have h64 : (64 : ℕ) ^ l = 2 ^ (6 * l) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, h64]
lemma laneVal_zero (x : ℕ) : laneVal x 0 = x % 64 := by rw [laneVal_eq]; simp
lemma laneVal_succ (x l : ℕ) : laneVal x (l + 1) = laneVal (x / 64) l := by
  rw [laneVal_eq, laneVal_eq, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
lemma laneVal_lt64 (x l : ℕ) : laneVal x l < 64 := by
  rw [laneVal_eq]; exact Nat.mod_lt _ (by decide)
lemma laneVal_eq_zero_of_lt {x L l : ℕ} (hx : x < 64 ^ L) (hl : L ≤ l) : laneVal x l = 0 := by
  rw [laneVal_eq]
  have hle : 64 ^ L ≤ 64 ^ l := Nat.pow_le_pow_right (by decide) hl
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx hle)]
lemma laneVal_land (x y l : ℕ) : laneVal (x &&& y) l = laneVal x l &&& laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma laneVal_lor (x y l : ℕ) : laneVal (x ||| y) l = laneVal x l ||| laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma laneVal_add_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal x l + laneVal y l < 64) →
    x + y < 64 ^ L ∧ ∀ l < L, laneVal (x + y) l = laneVal x l + laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hsum
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : x % 64 + y % 64 < 64 := by simpa [laneVal_zero] using hsum 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (x / 64) l + laneVal (y / 64) l < 64 := fun l hl => by
      simpa [laneVal_succ] using hsum (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hdiv : (x + y) / 64 = x / 64 + y / 64 := by omega
    have hmod : (x + y) % 64 = x % 64 + y % 64 := by omega
    refine ⟨?_, fun l hl => ?_⟩
    · have : 64 ^ (L + 1) = 64 * 64 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    · cases l with
      | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
      | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma laneVal_sub_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal y l ≤ laneVal x l) →
    x - y < 64 ^ L ∧ ∀ l < L, laneVal (x - y) l = laneVal x l - laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hle
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : y % 64 ≤ x % 64 := by simpa [laneVal_zero] using hle 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (y / 64) l ≤ laneVal (x / 64) l := fun l hl => by
      simpa [laneVal_succ] using hle (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hge_div : y / 64 ≤ x / 64 := by
      by_contra hlt
      have hgt : x / 64 < y / 64 := Nat.lt_of_not_le hlt
      have : ∀ (k a b : ℕ), a < 64 ^ k → b < 64 ^ k → (∀ l < k, laneVal b l ≤ laneVal a l) → b ≤ a := by
        intro k; induction k with
        | zero => intro a b ha hb _; simp at ha hb; omega
        | succ k ihk =>
          intro a b ha hb h
          have ha' : a / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using ha)
          have hb' : b / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hb)
          have hhd : b % 64 ≤ a % 64 := by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ k)
          have htl := ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl))
          omega
      exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
    have hdiv : (x - y) / 64 = x / 64 - y / 64 := by omega
    have hmod : (x - y) % 64 = x % 64 - y % 64 := by omega
    refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx, fun l hl => ?_⟩
    cases l with
    | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
    | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def packedGuard : ℕ → ℕ
  | 0 => 0
  | L + 1 => 32 + 64 * packedGuard L
def packedBInit (K : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, lb) :: rest => (32 + K - lb) + 64 * packedBInit K rest
lemma packedGuard_lt (L : ℕ) : packedGuard L < 64 ^ L := by
  induction L with
  | zero => decide
  | succ L ih =>
    unfold packedGuard; rw [Nat.pow_succ, Nat.mul_comm]; omega
lemma laneVal_packedGuard (L l : ℕ) (hl : l < L) : laneVal (packedGuard L) l = 32 := by
  induction L generalizing l with
  | zero => omega
  | succ L ih =>
    unfold packedGuard
    cases l with
    | zero => rw [laneVal_zero]; omega
    | succ l =>
      rw [laneVal_succ]
      have hdiv : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
      rw [hdiv]; exact ih l (Nat.lt_of_succ_lt_succ hl)
lemma laneVal_guard_iff : ∀ (L x : ℕ), x < 64 ^ L →
    (x &&& packedGuard L = packedGuard L ↔ ∀ l < L, 32 ≤ laneVal x l) := by
  intro L; induction L with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; simp [packedGuard]
  | succ L ih =>
    intro x hx
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hsplit : ∀ a b : ℕ, (a &&& b = b) ↔ (a % 64 &&& b % 64 = b % 64 ∧ (a / 64) &&& (b / 64) = b / 64) := by
      intro a b
      constructor
      · intro h; constructor
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
          by_cases hr : r < 6
          · simp only [hr, decide_true, Bool.true_and]; rw [← Nat.testBit_land, h]
          · simp [hr]
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, ← Nat.testBit_land, h]
      · rintro ⟨hlo, hhi⟩
        apply Nat.eq_of_testBit_eq; intro r
        by_cases hr : r < 6
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have h1 := congrArg (fun n => n.testBit r) hlo
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at h1
          simp only [hr, decide_true, Bool.true_and] at h1
          rw [Nat.testBit_land]; exact h1
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have hr' : r = (r - 6) + 6 := by omega
          have h1 := congrArg (fun n => n.testBit (r - 6)) hhi
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow] at h1
          rw [hr', Nat.testBit_land]; exact h1
    rw [hsplit]
    unfold packedGuard
    have hm : (32 + 64 * packedGuard L) % 64 = 32 := by omega
    have hd : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
    rw [hm, hd, ih (x / 64) hx']
    have hbit32 : ∀ v < 64, (v &&& 32 = 32 ↔ 32 ≤ v) := by decide
    rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
    constructor
    · rintro ⟨h0, htl⟩ l hl
      cases l with
      | zero => rw [laneVal_zero]; exact h0
      | succ l => rw [laneVal_succ]; exact htl l (Nat.lt_of_succ_lt_succ hl)
    · intro h; exact ⟨by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ L),
        fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl)⟩
lemma packedBInit_props (K : ℕ) (lanes : List (ℕ × ℕ))
    (hK : K ≤ 30) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 19 + K) :
    packedBInit K lanes < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (packedBInit K lanes) l = 32 + K - (lanes.getD l (0, 0)).2 := by
  induction lanes with
  | nil => exact ⟨by simp [packedBInit], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    have hp := hLb p (by simp)
    obtain ⟨hlt, hl_eq⟩ := ih (fun q hq => hLb q (List.mem_cons_of_mem _ hq))
    have hval : 32 + K - p.2 < 64 := by omega
    unfold packedBInit
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
    · cases l with
      | zero => rw [laneVal_zero]; simp only [List.getD_cons_zero]; omega
      | succ l =>
        rw [laneVal_succ]
        have hdiv : ((32 + K - p.2) + 64 * packedBInit K rest) / 64 = packedBInit K rest := by omega
        rw [hdiv]; simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma lt_64_pow_land_left {x y L : ℕ} (hx : x < 64 ^ L) : x &&& y < 64 ^ L :=
  lt_of_le_of_lt Nat.and_le_left hx
lemma bit01_or {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma bit01_and {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma bit01_and_add {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) :
    (x = 0 ∧ y = 0 → (x &&& y) = 0 ∧ x + y = 0) ∧
    (x = 1 ∨ y = 1 → x + y = (x &&& y) + 1) := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma bit01_closed_and {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa ||| ba) ||| (ab &&& bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide
lemma bit01_closed_or {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa &&& ba) ||| (ab ||| bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide
lemma bit01_le1_and {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u ||| x) ||| (v &&& y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma bit01_le1_or {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u &&& x) ||| (v ||| y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma lt_64_pow_lor {x y L : ℕ} (hx : x < 64 ^ L) (hy : y < 64 ^ L) : x ||| y < 64 ^ L := by
  have h64 : (64 : ℕ) ^ L = 2 ^ (6 * L) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [h64] at hx hy ⊢
  exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def bopM (M a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a : ℕ) : Finset ℕ := ({M ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def inAvailM (M : ℕ) (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M ∨ x ∈ av
lemma bopM_comm (M a b : ℕ) : bopM M a b = bopM M b a := by
  simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]
lemma restrict_and (M a b : ℕ) : (a &&& b) &&& M = (a &&& M) &&& (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma restrict_or (M a b : ℕ) : (a ||| b) &&& M = (a &&& M) ||| (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma restrict_xor {M M' : ℕ} (hsub : M' &&& M = M') (a : ℕ) : (M ^^^ a) &&& M' = M' ^^^ (a &&& M') := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) hsub
  simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma land_self_of_sub {M x : ℕ} (h : x &&& M = x) : x &&& M = x := h
lemma lor_M_of_sub {M x : ℕ} (h : x &&& M = x) : x ||| M = M := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) h
  simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp
lemma restrict_step_bop {M M' : ℕ} (av : Finset ℕ) {a b z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hb : inAvailM M' av (b &&& M'))
    (hz : z ∈ bopM M a b) :
    inAvailM M' av (z &&& M') ∨
    (∃ a' ∈ av, ∃ b' ∈ av, a' ≠ b' ∧ (z &&& M') ∈ bopM M' a' b') := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  by_cases h0 : z &&& M' = 0
  · exact Or.inl (Or.inl h0)
  · by_cases h1 : z &&& M' = M'
    · exact Or.inl (Or.inr (Or.inl h1))
    · rcases hz.1 with rfl | rfl
      · rw [restrict_and] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · simp [ha0] at h0
        · left; rw [ha1, Nat.and_comm, restrict_and]; simpa [Nat.and_self] using hb
        · rcases hb with hb0 | hb1 | hbm
          · simp [hb0] at h0
          · left; rw [hb1, Nat.and_assoc, Nat.and_self]; exact Or.inr (Or.inr ham)
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.and_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
      · rw [restrict_or] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · left; rw [ha0, Nat.zero_or]; exact hb
        · rw [ha1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
          exact absurd rfl h1
        · rcases hb with hb0 | hb1 | hbm
          · left; rw [hb0, Nat.or_zero]; exact Or.inr (Or.inr ham)
          · rw [hb1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
            exact absurd rfl h1
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
lemma restrict_step_uop {M M' : ℕ} (hsub : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hz : z ∈ uopM M a) :
    inAvailM M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a') := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  rw [restrict_xor hsub]
  rcases ha with ha0 | ha1 | ham
  · left; right; left; simp [ha0]
  · left; left; simp [ha1]
  · by_cases h0 : M' ^^^ (a &&& M') = 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : M' ^^^ (a &&& M') = M'
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr ⟨a &&& M', ham, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h0, h1⟩⟩
def isFlatOn (M' w : ℕ) : Bool := decide (w &&& M' = 0 ∨ w &&& M' = M')
lemma isFlatOn_iff (M' w : ℕ) : isFlatOn M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M') := by
  unfold isFlatOn; simp
theorem liveTrace_proj_submat {M M' target : ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
    ∀ (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
      liveTrace (bopM M) (uopM M) target zs s →
      (∀ w ∈ s, inAvailM M' av (w &&& M')) →
      ∃ m, m + (s.filter (fun w => isFlatOn M' w = true)).card ≤ zs.length ∧
        build (bopM M') (uopM M') (target &&& M') m av := by
  intro zs; induction zs with
  | nil =>
    intro s av htr hinv
    change s = {target} at htr; subst htr
    have hnf : isFlatOn M' target = false := by
      cases h : isFlatOn M' target
      · rfl
      · rcases (isFlatOn_iff M' target).mp h with h0 | h1
        · exact absurd h0 ht0
        · exact absurd h1 ht1
    have hfc : ({target} : Finset ℕ).filter (fun w => isFlatOn M' w = true) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl; simp [hnf]
    refine ⟨0, by simp [hfc], ?_⟩
    rcases hinv target (Finset.mem_singleton_self _) with h0 | h1 | hm
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hm
  | cons z zs ih =>
    intro s av htr hinv
    rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest : ∀ w ∈ rest, inAvailM M' av (w &&& M') := fun w hw =>
      hinv w (hs ▸ Finset.mem_union_right _ hw)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have hb_mem : b ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hb_inv := hinv b hb_mem
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card +
          (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
        rw [hs, Finset.filter_union]
        have hu := Finset.card_union_le (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true))
          (rest.filter (fun w => isFlatOn M' w = true))
        have hpair : (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true)).card ≤
            (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
          rw [Finset.filter_insert, Finset.filter_singleton]
          split_ifs
          · exact le_trans (Finset.card_insert_le _ _) (by simp)
          · simp
          · simp
          · simp
        omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' z = true then 1 else 0) := by
        rw [Finset.filter_insert]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      have hboth_flat : isFlatOn M' a = true → isFlatOn M' b = true → isFlatOn M' z = true := by
        intro hfa hfb
        rw [isFlatOn_iff] at hfa hfb ⊢
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · rw [restrict_and]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
        · rw [restrict_or]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
      by_cases htriv : isFlatOn M' a = true ∨ isFlatOn M' b = true ∨ isFlatOn M' z = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases htriv with hfa | hfb | hfz
          · rcases (isFlatOn_iff M' a).mp hfa with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.zero_or]; exact hb_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hb_inv
              · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' b).mp hfb with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.or_zero]; exact ha_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact ha_inv
              · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' z).mp hfz with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        refine ⟨m', ?_, hb'⟩
        simp only [List.length_cons]
        cases hfa : isFlatOn M' a <;> cases hfb : isFlatOn M' b
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · have hfz := hboth_flat hfa hfb
          simp only [hfa, hfb, hfz, ↓reduceIte] at hcard_s hcard_s'; omega
      · push Not at htriv
        obtain ⟨hfa, hfb, hfz⟩ := htriv
        have hfa' : isFlatOn M' a = false := Bool.eq_false_iff.mpr hfa
        have hfb' : isFlatOn M' b = false := Bool.eq_false_iff.mpr hfb
        have hfz' : isFlatOn M' z = false := Bool.eq_false_iff.mpr hfz
        simp only [hfa', hfb', hfz', Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcard_s hcard_s'
        rcases restrict_step_bop av ha_inv hb_inv hz with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inl ⟨a', ha', b', hb', hab', z &&& M', hz', hbm'⟩)⟩
    · have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hzeq : z = M ^^^ a := (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
      have hflat_eq : isFlatOn M' z = isFlatOn M' a := by
        rw [hzeq, Bool.eq_iff_iff, isFlatOn_iff, isFlatOn_iff, restrict_xor hsub]
        constructor
        · rintro (h0 | h1)
          · right; have := congrArg (M' ^^^ ·) h0; simpa [← Nat.xor_assoc] using this
          · left; have := congrArg (M' ^^^ ·) h1; simpa [← Nat.xor_assoc] using this
        · rintro (h0 | h1)
          · right; simp [h0]
          · left; simp [h1]
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [hs, Finset.filter_union, Finset.filter_singleton]
        have hu := Finset.card_union_le (if isFlatOn M' a = true then {a} else ∅)
          (rest.filter (fun w => isFlatOn M' w = true))
        split_ifs at hu ⊢ <;> simp only [Finset.card_singleton, Finset.card_empty] at hu <;> omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [Finset.filter_insert, hflat_eq]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      by_cases hfa : isFlatOn M' a = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases (isFlatOn_iff M' z).mp (hflat_eq ▸ hfa) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
      · rcases restrict_step_uop hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inr ⟨a', ha', z &&& M', hz', hb'⟩)⟩
end MaskOps
section Encoding
def enc : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l
theorem testBit_enc (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [enc]
  | cons b l ih =>
    cases i with
    | zero => simp only [enc, Nat.testBit_zero, List.getD_cons_zero]; cases b <;> simp
    | succ i =>
      rw [Nat.testBit_add_one, List.getD_cons_succ, ← ih i]
      congr 1; simp only [enc]; cases b
      · simp
      · simp; omega
def loOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.1)
def hiOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.2)
lemma getD_map_bool {α : Type} (l : List α) (f : α → Bool) (r : ℕ) :
    (l.map f).getD r false = if h : r < l.length then f l[r] else false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < l.length
  · simp [h]
  · simp [h]
lemma testBit_loOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (loOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].1 else false := by
  rw [loOf, testBit_enc, getD_map_bool]
lemma testBit_hiOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (hiOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].2 else false := by
  rw [hiOf, testBit_enc, getD_map_bool]
lemma loOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a &&& b) = loOf pairs a &&& loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp
lemma loOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a ||| b) = loOf pairs a ||| loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp
lemma hiOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a &&& b) = hiOf pairs a &&& hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp
lemma hiOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a ||| b) = hiOf pairs a ||| hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp
lemma loOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.1 = true) (a : ℕ) :
    loOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ loOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_loOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]
lemma hiOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.2 = true) (a : ℕ) :
    hiOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ hiOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_hiOf, testBit_hiOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]
def mkPairs (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)
lemma valid_mkPairs (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ mkPairs M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  simp only [mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
  rcases hpq with ⟨p, ⟨_, hMp, htp⟩, q, ⟨_, hMq, htq⟩, rfl⟩
  exact ⟨hMp, htp, hMq, htq⟩
end Encoding
structure W where
  tt : ℕ
  lo : ℕ
  hi : ℕ
  s0 : ℕ
  s1 : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq
structure St where
  ls : ℕ
  pz : ℕ
  ws : List W
  deriving DecidableEq
section FastEval
def st (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) n
def stT {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n
theorem st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
theorem stT_eq {α : Type} (n : ℕ) (f : ℕ → α) : stT n f = f n := by cases n <;> rfl
def orB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl
def porOk (ls a b s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
        true (Nat.beq b ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
def porOk1 (ls a s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
theorem porOk_of (ls a b s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s) : porOk ls a b s = true := by
  unfold porOk; simp only [brec]
  rcases h with rfl | h | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all
theorem porOk1_of (ls a s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls < s) : porOk1 ls a s = true := by
  unfold porOk1; simp only [brec]
  rcases h with rfl | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all
def wsep (d : Bool) (w : W) : ℕ := Bool.rec (motive := fun _ => ℕ) w.s0 w.s1 d
def ncuts (d : Bool) (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep d w) ih) ws
theorem ncuts_nil (d : Bool) : ncuts d [] = 0 := rfl
theorem ncuts_cons (d : Bool) (w : W) (ws : List W) : ncuts d (w :: ws) = (wsep d w) ||| ncuts d ws := rfl
theorem ncuts_append (d : Bool) (l1 l2 : List W) : ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2 := by
  induction l1 with
  | nil => simp [ncuts_nil]
  | cons x xs ih => simp [ncuts_cons, ih, Nat.or_assoc]
theorem testBit_ncuts (d : Bool) (ws : List W) (r : ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (wsep d w).testBit r) := by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons, ih]
def disjPairGo (m60 : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) m60)
    (fun w tl ih =>
      stT (Nat.land w.hi w.s1) (fun wA =>
      stT (ncuts true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec (motive := fun _ => Bool)
          (st (Nat.lor r0 w.s0) (fun r1 =>
           st (Nat.lor sA wA) (fun s1 =>
             Bool.rec (motive := fun _ => Bool)
               (Bool.rec (motive := fun _ => Bool)
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                   (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60)))
                 (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                 (Nat.beq s1 sA))
               (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) m60))))
    ws
def disjPair (m60 : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (disjPairGo m60 ws 0 0) true (Nat.beq (ncuts false ws) m60)
def memW (z : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun x _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq z x.tt))
    ws
theorem memW_eq (z : ℕ) (ws : List W) : memW z ws = (ws.map W.tt).contains z := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (memW z xs) true (Nat.beq z x.tt) = _
    rw [brec, ih, List.map_cons, List.contains_cons]
    have hq : Nat.beq z x.tt = (z == x.tt) := rfl
    rw [hq]; cases z == x.tt <;> simp
def isFreshW (cell z : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (memW z ws))
      false (Nat.beq z cell))
    false (Nat.beq z 0)
theorem isFreshW_true {cell z : ℕ} {ws : List W} (h0 : z ≠ 0) (h1 : z ≠ cell) (hm : z ∉ ws.map W.tt) :
    isFreshW cell z ws = true := by
  unfold isFreshW; simp only [brec, memW_eq]
  have b0 : Nat.beq z 0 = false := by
    cases h : Nat.beq z 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have b1 : Nat.beq z cell = false := by
    cases h : Nat.beq z cell
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  have bm : (ws.map W.tt).contains z = false := by
    cases h : (ws.map W.tt).contains z
    · rfl
    · exact absurd (List.contains_iff_mem.mp h) hm
  simp only [b0, b1, bm, Bool.false_eq_true, ↓reduceIte]
def revK (xs acc : List W) (k : List W → Bool) : Bool :=
  List.rec (motive := fun _ => List W → Bool) (fun acc => k acc)
    (fun x _ ih acc => ih (x :: acc)) xs acc
theorem revK_eq (xs : List W) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp
def isGoalW (target : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt target) (fun _ _ _ => false) t) ws
theorem isGoalW_eq (target : ℕ) (ws : List W) : isGoalW target ws = (ws.map W.tt == [target]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [isGoalW]; rfl
    | cons _ _ => simp [isGoalW]
def reach1W (target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws
def reach2W (cell target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (st (Nat.land a.tt b.tt) fun ab =>
         st (Nat.lor a.tt b.tt) fun aob =>
           orB (Nat.beq a.tt target)
           (orB (Nat.beq b.tt target)
           (orB (Nat.beq ab target)
           (orB (Nat.beq aob target)
           (orB (Nat.beq ab ngoal)
           (orB (Nat.beq aob ngoal)
             (st (Nat.xor cell a.tt) fun na =>
              st (Nat.xor cell b.tt) fun nb =>
                orB (Nat.beq (Nat.land na b.tt) target)
                (orB (Nat.beq (Nat.lor na b.tt) target)
                (orB (Nat.beq (Nat.land a.tt nb) target)
                     (Nat.beq (Nat.lor a.tt nb) target))))))))))
        (fun c t3 _ => List.rec (motive := fun _ => Bool)
          (st (Nat.land a.tt b.tt) fun ab =>
           st (Nat.lor a.tt b.tt) fun aob =>
             orB (Nat.beq a.tt target)
             (orB (Nat.beq b.tt target)
             (orB (Nat.beq c.tt target)
             (orB (Nat.beq (Nat.land ab c.tt) target)
             (orB (Nat.beq (Nat.lor aob c.tt) target)
             (orB (Nat.beq (Nat.lor ab c.tt) target)
             (orB (Nat.beq (Nat.land aob c.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
                  (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
          (fun _ _ _ => false) t3)
        t2)
      t)
    ws
def lenW (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws
theorem lenW_eq (ws : List W) : lenW ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]
def callChk (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls z : ℕ) (c : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (next ls z c) (Bool.rec (motive := fun _ => Bool) false (next ls z c) (disjPair m60 c)) chkS)
    (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Nat.beq (ncuts false c) m60))
    chkT
def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
       st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
       st (Nat.lor x y) fun zc =>
       st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
         Bool.rec (motive := fun _ => Bool) false
           (Bool.rec (motive := fun _ => Bool) false
             (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
              st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
              st (Nat.xor zlo zhi) fun zs1 =>
              st (Nat.land zlo zs1) fun zs0 =>
              st (Nat.lor (Nat.lor pmCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
               revK mid post fun m => revK pre m fun r =>
                 orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (Bool.rec (motive := fun _ => Bool) false
                       (callChk m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: r))
                       (Nat.beq baseZ m60))
                     (Nat.ble (Nat.sub sz 1) maxNext))
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (st (Nat.sub pz0 a.c) fun pza =>
                       Bool.rec (motive := fun _ => Bool) false
                         (Bool.rec (motive := fun _ => Bool) false
                           (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: r))
                           (Nat.beq (Nat.lor baseZ sa) m60))
                         (Nat.beq (Nat.land pza guard) guard))
                     (Nat.ble sz maxNext))
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (st (Nat.sub pz0 b.c) fun pzb =>
                       Bool.rec (motive := fun _ => Bool) false
                         (Bool.rec (motive := fun _ => Bool) false
                           (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: b :: r))
                           (Nat.beq (Nat.lor baseZ sb) m60))
                         (Nat.beq (Nat.land pzb guard) guard))
                     (Nat.ble sz maxNext))
                   (Bool.rec (motive := fun _ => Bool) false
                     (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
                       Bool.rec (motive := fun _ => Bool) false
                         (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: b :: r))
                         (Nat.beq (Nat.land pzab guard) guard))
                     (Nat.ble (Nat.succ sz) maxNext)))))
             (isFreshW cell tt ws))
           (Nat.beq (Nat.land pz0 guard) guard))
      (porOk ls a.tt b.tt tt)
def bInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (sa : ℕ) (pre : List W) (rem mid : List W) (pmCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid pmCut =>
      st (wsep d b) fun sb =>
        Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (ih (b :: mid) (Nat.lor pmCut sb)) true
            (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
          true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))
    rem mid pmCut
def bOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut
def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (st (Nat.sub pz a.c) fun pz0 =>
        Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (st (Nat.xor m60 a.lo) fun zlo =>
             st (Nat.xor m60 a.hi) fun zhi =>
             st (Nat.land a.hi a.s1) fun zs0 =>
             st (Nat.lor (Nat.lor preCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
              revK pre post fun r =>
                orB
                  (Bool.rec (motive := fun _ => Bool) false
                    (Bool.rec (motive := fun _ => Bool) false
                      (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: r))
                      (Nat.beq baseZ m60))
                    (Nat.ble sz maxNext))
                  (Bool.rec (motive := fun _ => Bool) false
                    (st (Nat.sub pz0 a.c) fun pza =>
                      Bool.rec (motive := fun _ => Bool) false
                        (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: a :: r))
                        (Nat.beq (Nat.land pza guard) guard))
                    (Nat.ble (Nat.succ sz) maxNext)))
            (isFreshW cell tt ws))
          (Nat.beq (Nat.land pz0 guard) guard))
      (porOk1 ls a.tt tt)
def uAux (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
        (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut
def stepF (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (bOuter cell m60 guard true maxNext sz ls pz next ws ws [] 0)
               (uAux cell m60 guard true maxNext sz ls pz next ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (bOuter cell m60 guard false maxNext sz ls pz next ws ws [] 0)
            (Nat.beq (ncuts false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))
def noptF (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => reach1W target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => reach2W cell target ngoal ws)
            (fun k2 _ => stepF cell target m60 guard (Nat.succ (Nat.succ k2)) ih)
            k1)
        k)
def rOfW (pre mid post : List W) : List W := pre.reverse ++ (mid.reverse ++ post)
def keepChk (m60 : ℕ) (chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
  if chkT then (if Nat.beq (ncuts false c) m60 then [⟨ls, pz, c⟩] else [])
  else if chkS then (if disjPair m60 c then [⟨ls, pz, c⟩] else [])
  else [⟨ls, pz, c⟩]
theorem callChk_eq (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (c : List W) :
    callChk m60 chkT chkS next ls pz c = (keepChk m60 chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws) := by
  unfold callChk keepChk; simp only [brec]
  cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) m60 <;> cases disjPair m60 c <;> simp
def kidsBOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (r post : List W) (isOr : Bool) : List St :=
  let tt := if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !porOk ls a.tt b.tt tt then [] else
  let x := if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y := if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc := Nat.lor x y
  let pz0 := Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi := if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1 := Nat.xor zlo zhi
  let zs0 := Nat.land zlo zs1
  let nw : W := ⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩
  let baseZ := Nat.lor (Nat.lor pmCut (ncuts d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ m60 then keepChk m60 false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])
def kidsBInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    List W → List W → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pmCut =>
    let sb := wsep d b
    let r := rOfW pre mid post
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)
def kidsBOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, preCut =>
    let sa := wsep d a
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
    kidsBOuter cell m60 guard d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)
def kidsUOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !porOk1 ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩
  let baseZ := Nat.lor (Nat.lor preCut (ncuts d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])
def kidsU (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut =>
    kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    kidsU cell m60 guard d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))
def kidsL (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (ncuts false st0.ws) m60 then kidsBOuter cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    kidsBOuter cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
    kidsU cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
lemma if_bool_any {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp
theorem bOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
      (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold bOne kidsBOne rOfW
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  · cases porOk ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]
  · cases porOk ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]
theorem bInner_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    ∀ rem mid pmCut,
      bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
        (kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [st_eq, brec, brec, ih, bOne_eq, bOne_eq]
    simp only [kidsBInner, List.any_append]
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem bOuter_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      bOuter cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsBOuter cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (bOuter cell m60 guard d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [st_eq, brec, ih, bInner_eq]
    simp only [kidsBOuter, List.any_append]
    cases (kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem uOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut : ℕ) (pre post : List W) :
    uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post =
      (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold uOne kidsUOne
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases porOk1 ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases isFreshW cell (Nat.xor cell a.tt) ws
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, if_bool_any, hd, Bool.and_assoc]
theorem uAux_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      uAux cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsU cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux cell m60 guard d maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut (wsep d a))) true
      (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post) = _
    rw [brec, ih, uOne_eq]
    simp only [kidsU, List.any_append]
    cases (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem stepF_eq (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (st0 : St) :
    stepF cell target m60 guard nk next st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws || (kidsL cell m60 guard nk st0).any (fun s => next s.ls s.pz s.ws)) := by
  unfold stepF kidsL
  simp only [st_eq, orB_eq, brec, bOuter_eq, uAux_eq]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp [List.any_append]
  · cases Nat.beq (ncuts false st0.ws) m60 <;> simp
theorem expand_refute (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !isGoalW target s.ws) = true)
    (h2 : (L.flatMap (kidsL cell m60 guard (k + 2))).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun s => !noptF cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  change !stepF cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws = true
  rw [stepF_eq]
  have hng : isGoalW target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kidsL cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ L.flatMap (kidsL cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this
def sumC (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws
def okRoot (m60 guard binit k : ℕ) (l : List W) : Bool :=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
  Nat.beq (ncuts (!Nat.beq l.length (k + 1)) l) m60 &&
  (if Nat.beq l.length k then disjPair m60 l else true)
end FastEval
section Soundness
def bitLane (x L : ℕ) (P : ℕ → Prop) : Prop :=
  x < 64 ^ L ∧ ∀ l < L, laneVal x l ≤ 1 ∧ (laneVal x l = 1 → P l)
structure WWF (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop where
  sub : w.tt &&& M = w.tt
  hlo : w.lo = loOf pairs w.tt
  hhi : w.hi = hiOf pairs w.tt
  hs1 : w.s1 = w.lo ^^^ w.hi
  hs0 : w.s0 = w.lo &&& w.s1
  ha : bitLane w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0)
  hb : bitLane w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1)
  hc : w.c = w.a ||| w.b
lemma WWF_c_bitLane {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) :
    bitLane w.c lanes.length (fun l => isFlatOn (lanes.getD l (0, 0)).1 w.tt = true) := by
  refine ⟨hw.hc ▸ lt_64_pow_lor hw.ha.1 hw.hb.1, fun l hl => ?_⟩
  rw [hw.hc, laneVal_lor]
  have ⟨ha1, haP⟩ := hw.ha.2 l hl
  have ⟨hb1, hbP⟩ := hw.hb.2 l hl
  obtain ⟨h1, h2⟩ := bit01_or ha1 hb1
  refine ⟨h1, fun he => (isFlatOn_iff _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)
lemma WWF_testBit_s0 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s0.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 && !w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma WWF_testBit_sA {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    (w.hi &&& w.s1).testBit r = if h : r < pairs.length then (!w.tt.testBit pairs[r].1 && w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma WWF_testBit_s1 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s1.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma WWF_and {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt &&& b.tt
    let lo := a.lo &&& b.lo
    let hi := a.hi &&& b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a ||| b.a
    let xb := a.b &&& b.b
    WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_and, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_and]
  · rw [ha.hhi, hb.hhi, hiOf_and]
  · refine ⟨lt_64_pow_lor ha.ha.1 hb.ha.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and]
    rcases h2 he with h | h
    · rw [uP h, Nat.zero_and]
    · rw [vP h, Nat.and_zero]
  · refine ⟨lt_64_pow_land_left ha.hb.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and, uP (h2 he).1, vP (h2 he).2, Nat.and_self]
lemma WWF_or {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt ||| b.tt
    let lo := a.lo ||| b.lo
    let hi := a.hi ||| b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a &&& b.a
    let xb := a.b ||| b.b
    WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_or, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_or]
  · rw [ha.hhi, hb.hhi, hiOf_or]
  · refine ⟨lt_64_pow_land_left ha.ha.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or, uP (h2 he).1, vP (h2 he).2]; rfl
  · refine ⟨lt_64_pow_lor ha.hb.1 hb.hb.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or]
    rcases h2 he with h | h
    · rw [uP h, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]
    · rw [vP h, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]
lemma WWF_not {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a : W}
    (hM_p : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ M.testBit pq.2 = true)
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    (ha : WWF M pairs lanes a) :
    let m60 := 2 ^ pairs.length - 1
    let lo := m60 ^^^ a.lo
    let hi := m60 ^^^ a.hi
    WWF M pairs lanes ⟨M ^^^ a.tt, lo, hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro r
    have hsub := congrArg (fun n => n.testBit r) ha.sub
    simp only [Nat.testBit_land, Nat.testBit_xor] at hsub ⊢
    revert hsub; cases M.testBit r <;> cases a.tt.testBit r <;> simp
  · rw [ha.hlo, loOf_xor (fun pq h => (hM_p pq h).1)]
  · rw [ha.hhi, hiOf_xor (fun pq h => (hM_p pq h).2)]
  · rw [ha.hs1]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_xor]
    cases (2 ^ pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
  · rw [ha.hs1, ha.hlo, ha.hhi]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_hiOf]
    by_cases hr : r < pairs.length
    · simp only [hr, ↓reduceDIte, decide_true]
      cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
    · simp [hr]
  · refine ⟨ha.hb.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.hb.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_self]
  · refine ⟨ha.ha.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.ha.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_zero]
  · rw [ha.hc, Nat.or_comm]
lemma flat_binary_closed {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) (isOr : Bool) :
    ∀ l < lanes.length,
      let za := if isOr then a.a &&& b.a else a.a ||| b.a
      let zb := if isOr then a.b ||| b.b else a.b &&& b.b
      let zc := za ||| zb
      laneVal (a.c &&& b.c) l ≤ laneVal zc l := by
  intro l hl
  have h1 := (ha.ha.2 l hl).1; have h2 := (ha.hb.2 l hl).1
  have h3 := (hb.ha.2 l hl).1; have h4 := (hb.hb.2 l hl).1
  rw [ha.hc, hb.hc]
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
  · exact bit01_closed_and h1 h2 h3 h4
  · exact bit01_closed_or h1 h2 h3 h4
lemma bopM_sep (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q ∨ b.testBit p ≠ b.testBit q := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma uopM_sep (M p q : ℕ) (hp : M.testBit p = true) (hq : M.testBit q = true)
    (a z : ℕ) (hz : z ∈ uopM M a) (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  revert hd; simp only [Nat.testBit_xor, hp, hq]
  cases a.testBit p <;> cases a.testBit q <;> simp
lemma bopM_mon (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = true ∧ z.testBit q = false) :
    (a.testBit p = true ∧ a.testBit q = false) ∨ (b.testBit p = true ∧ b.testBit q = false) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma bopM_anti (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = false ∧ z.testBit q = true) :
    (a.testBit p = false ∧ a.testBit q = true) ∨ (b.testBit p = false ∧ b.testBit q = true) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma ncuts1_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) :
    ncuts true ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 ≠ target.testBit pairs[r].2 := by simp [hpr.2.1, hpr.2.2.2]
    obtain ⟨t, ht, hd⟩ := liveTrace_separates (fun w => w.testBit pairs[r].1 ≠ w.testBit pairs[r].2)
      hgd (bopM_sep M pairs[r].1 pairs[r].2) (uopM_sep M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s1.testBit r = true
    rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s1.testBit r = true at hwr
      rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
lemma ncuts0_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k + 1) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  have hcard_le := liveTrace_card h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  have hzeq : zs.length = k := by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (bopM_mon M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [WWF_testBit_s0 (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [WWF_testBit_s0 (hwf w hw)] at hwr; simp [hr] at hwr
theorem liveTrace_slack1_split {M target : ℕ} {pairs : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false) :
    ∀ (zs : List ℕ) (s : Finset ℕ), liveTrace (bopM M) (uopM M) target zs s → s.card = zs.length →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r (hr : r < pairs.length),
        (∃ w ∈ R, w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false) ∨
        (∃ w ∈ S, w.testBit pairs[r].1 = false ∧ w.testBit pairs[r].2 = true) := by
  intro zs; induction zs with
  | nil => intro s h hc; change s = {target} at h; simp [h] at hc
  | cons z zs ih =>
    intro s htr hc
    rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have htcard := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at htcard
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have hs' : s = insert a (insert b rest) := by rw [hs]; ext x; simp
      by_cases hreuse : a ∈ rest ∨ b ∈ rest
      · have hrc : rest.card ≥ zs.length := by
          rw [hs'] at hc; simp only [List.length_cons] at hc
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
            have := Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have := Finset.card_insert_le a rest; omega
        have ht_eq : (insert z rest).card = zs.length + 1 := by
          rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
        have hpr := hp _ (List.getElem_mem hr)
        obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
          ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, hs' ▸ by simp, h1⟩
          · exact Or.inl ⟨b, hs' ▸ by simp, h2⟩
        · exact Or.inl ⟨w, hs' ▸ by simp [hw'], hd⟩
      · push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩ := hreuse
        have hsc : s.card = rest.card + 2 := by
          rw [hs', Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
        have ht_eq : (insert z rest).card = zs.length := by
          rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih (insert z rest) htl ht_eq
        have hsubR : R'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS : S'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR : z ∈ R'
        · have hzS : z ∉ S' := Finset.disjoint_left.mp hdisj hzR
          have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
          refine ⟨insert a (insert b (R'.erase z)), S',
            hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
            hSrest.trans (fun u hu => hs' ▸ by simp [hu]), ?_, fun r hr => ?_⟩
          · rw [Finset.disjoint_left]; intro u hu huS
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact ha_nr (hSrest huS)
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact hb_nr (hSrest huS)
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
          · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
            · by_cases hwz : w = z
              · subst hwz
                rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a, by simp, h1⟩
                · exact Or.inl ⟨b, by simp, h2⟩
              · exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
            · exact Or.inr ⟨w, hw, hwA⟩
        · by_cases hzS : z ∈ S'
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            refine ⟨R', insert a (insert b (S'.erase z)),
              hRrest.trans (fun u hu => hs' ▸ by simp [hu]),
              hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS), ?_, fun r hr => ?_⟩
            · rw [Finset.disjoint_right]; intro u hu huR
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact ha_nr (hRrest huR)
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · exact hb_nr (hRrest huR)
                · exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
            · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
              · exact Or.inl ⟨w, hw, hw0⟩
              · by_cases hwz : w = z
                · subst hwz
                  rcases bopM_anti M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, h1⟩
                  · exact Or.inr ⟨b, by simp, h2⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => hs' ▸ by simp [hu]), hSrest.trans (fun u hu => hs' ▸ by simp [hu]), hdisj, hcov⟩
    · have hs' : s = insert a rest := by rw [hs]; ext x; simp
      have ha_nr : a ∉ rest := by
        intro hm; rw [hs', Finset.insert_eq_of_mem hm] at hc; simp only [List.length_cons] at hc; omega
      have hsc : s.card = rest.card + 1 := by rw [hs', Finset.card_insert_of_notMem ha_nr]
      have ht_eq : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      have hzeq : z = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
      refine ⟨rest, {a}, fun u hu => hs' ▸ by simp [hu], Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      have hpr := hp _ (List.getElem_mem hr)
      obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
        ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq, Nat.testBit_xor, Nat.testBit_xor, hpr.1, hpr.2.2.1] at hd
        cases ha1 : a.testBit pairs[r].1 <;> cases ha2 : a.testBit pairs[r].2 <;> simp_all
      · exact Or.inl ⟨w, hw', hd⟩
lemma suf_eq_m60 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (rest : List W) (hwf : ∀ w ∈ rest, WWF M pairs lanes w)
    (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ (rest.map W.tt).toFinset) (hS : S ⊆ (rest.map W.tt).toFinset)
    (hcov : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
      (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true))
    (hhi : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) (2 ^ pairs.length - 1) = true := by
  rw [Nat.beq_eq, lor_eq, lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (wsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp hq
        change w.s1.testBit r = true at hwr
        rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
    simp [h1, h2, h3]
lemma disjPairGo_of_split {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} :
    ∀ (ws : List W), (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
      (∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
        (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true)) →
      (∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      disjPairGo (2 ^ pairs.length - 1) ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    rw [Nat.beq_eq, lor_eq]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor, Nat.testBit_two_pow_sub_one]
    by_cases hr : r < pairs.length
    · simp only [hr, decide_true, Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]
      have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
  | cons w rest ih =>
    intro hnd hwf R S r0 sA hR hS hdisj hcov hhi
    have hnd' : w.tt ∉ rest.map W.tt ∧ (rest.map W.tt).Nodup := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    change (stT (Nat.land w.hi w.s1) (fun wA => stT (ncuts true rest) (fun suf =>
      fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1))))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Nat.beq s1 sA))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1)))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1))))) r0 sA = true
    simp only [stT_eq, st_eq, brec]
    by_cases hdone : Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hsub_er : ∀ (A : Finset ℕ), A ⊆ ((w :: rest).map W.tt).toFinset → A.erase w.tt ⊆ (rest.map W.tt).toFinset := by
        intro A hA u hu
        have hu' := Finset.mem_erase.mp hu
        have hm := List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1 : ∀ r, pairs.length ≤ r → (Nat.lor r0 w.s0).testBit r = false ∧ sA.testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [h1, h2, hlt]
      have hcov_R : w.tt ∉ S → ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w.tt
          · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        · right; right; right; exact ⟨u, hu, hu1, hu2⟩
      have hcov_S : w.tt ∉ R → ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
          (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; exact h1
        · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu1, hu2⟩
        · by_cases huw : u = w.tt
          · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
          · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
      by_cases hr1 : Nat.beq (Nat.lor r0 w.s0) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r : Nat.lor r0 w.s0 = r0 := Nat.beq_eq.mp hr1
        have hcov' : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
            (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
            (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
          · left; exact h1
          · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w.tt
            · subst huw; left; rw [← heq_r, lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          · by_cases huw : u = w.tt
            · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s : Nat.lor sA (Nat.land w.hi w.s1) = sA := Nat.beq_eq.mp hs1
          have hcov' : ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
              (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
            · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w.tt
              · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
            · by_cases huw : u = w.tt
              · subst huw; right; left; rw [← heq_s, lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true]
          by_cases hwS : w.tt ∈ S
          · right
            have hwR : w.tt ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma disjPair_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k) :
    disjPair (2 ^ pairs.length - 1) ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
    by_cases htight : zs.length + 1 = k
    · exfalso
      have hcut0 := ncuts0_of_live hp hnd hwf h (Nat.le_refl _) (by omega)
      simp [hcut0] at h0
    · have hzeq : zs.length = k := by omega
      obtain ⟨R, S, hR, hS, hdisj, hcov⟩ :=
        liveTrace_slack1_split hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)
lemma reach1W_complete {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    reach1W target (M ^^^ target) ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := singleton_list_map hnd h
    simp [reach1W, orB_eq, ha]
  | cons z zs =>
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
    subst hz0
    rcases h with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    change insert z rest = {target} at htl
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card htl
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have hzg : z = target := Finset.singleton_injective (by simpa using htl)
    subst hzg
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have hs' : (ws.map W.tt).toFinset = {a, b} := by simpa using hs
      have hlen : ws.length = 2 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs', Finset.card_pair hab]
      match ws, hlen, hs' with
      | [x, y], _, hs' =>
        have hxy_fs : ({x.tt, y.tt} : Finset ℕ) = {a, b} := by simpa using hs'
        have hxy : (x.tt = a ∧ y.tt = b) ∨ (x.tt = b ∧ y.tt = a) := by
          have hx : x.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          have hy : y.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          have hne : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
          rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
            first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hz.1 with he | he <;> simp [reach1W, orB_eq, h1, h2, ← he]
        · rcases hz.1 with he | he
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [h1, h2, Nat.and_comm, ← he]
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [h1, h2, Nat.or_comm, ← he]
    · have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
      obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hs'
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = M ^^^ z := by
        have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [reach1W, orB_eq, hx, hae]
lemma reach2W_complete {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    reach2W M target (M ^^^ target) ws = true := by
  have hcomp_and_or : ∀ a : ℕ, a &&& M = a → (M ^^^ a) &&& a = 0 ∧ (M ^^^ a) ||| a = M := by
    intro a ha; constructor
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_xor, Nat.zero_testBit] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_xor] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
  by_cases h1 : zs.length ≤ 1
  · have hr1 := reach1W_complete hnd h h1
    cases ws with
    | nil => simp [reach1W] at hr1
    | cons a t =>
      cases t with
      | nil => simpa [reach2W, reach1W] using hr1
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq] at hr1
          simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq]
          rcases hr1 with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [reach1W] at hr1
  · have hlen2 : zs.length = 2 := by omega
    have hcard_ws := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen2] at hcard_ws
    match zs, hlen2 with
    | [z1, z2], _ =>
      rcases h with ⟨s1, ⟨A1, rest1, hok1, hout1, hs0, rfl⟩, ⟨s2, ⟨A2, rest2, hok2, hout2, hs1, rfl⟩, htl⟩⟩
      change insert z2 rest2 = {target} at htl
      have hzr2 : z2 ∉ rest2 := fun hm => hout2 (hs1 ▸ Finset.mem_union_right _ hm)
      have hr20 : rest2 = ∅ := by
        have hc := congrArg Finset.card htl
        rw [Finset.card_insert_of_notMem hzr2, Finset.card_singleton] at hc
        exact Finset.card_eq_zero.mp (by omega)
      subst hr20
      have hz2g : z2 = target := Finset.singleton_injective (by simpa using htl)
      subst z2
      have hs1' : insert z1 rest1 = A2 := by simpa using hs1
      have hzr1 : z1 ∉ rest1 := fun hm => hout1 (hs0 ▸ Finset.mem_union_right _ hm)
      have hws_ne : ws ≠ [] := by
        intro he; subst he; simp only [List.map_nil, List.toFinset_nil] at hs0
        rcases hok1 with ⟨a, _, _, rfl, _⟩ | ⟨a, rfl, _⟩ <;>
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
      match ws, hcard_ws, hws_ne with
      | [x], _, _ =>
        have hxfs : ({x.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · exfalso
          have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          have hb : b ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          simp only [Finset.mem_singleton] at ha hb; exact hab (ha.trans hb.symm)
        · have hxa : x.tt = a := by
            have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
            exact (Finset.mem_singleton.mp ha).symm
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          have hr1_sub : rest1 ⊆ {a} := by
            intro u hu; have : u ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_right _ hu
            simpa [hxa] using this
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · exfalso
            have hsub2 : ({u, v} : Finset ℕ) ⊆ {z1, a} := hs1' ▸ Finset.insert_subset_insert z1 hr1_sub
            have hu : u = z1 ∨ u = a := by simpa using hsub2 (by simp)
            have hv : v = z1 ∨ v = a := by simpa using hsub2 (by simp)
            have huv_pair : (u = z1 ∧ v = a) ∨ (u = a ∧ v = z1) := by
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have hza := hcomp_and_or a (hxa ▸ hsub x (by simp))
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (Nat.and_comm _ _ ▸ hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (Nat.or_comm _ _ ▸ hz1_eq ▸ hza.2))
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at this
            have hxt : x.tt = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, hxa]
            simp [reach2W, orB_eq, hxt]
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq, xor_eq]
        have hmem_xy : ∀ u, u ∈ A1 ∪ rest1 → u = x.tt ∨ u = y.tt := fun u hu => by
          rw [← hxyfs] at hu; simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · have hab_xy : (a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt) := by
            have ha := hmem_xy a (Finset.mem_union_left _ (by simp))
            have hb := hmem_xy b (Finset.mem_union_left _ (by simp))
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
              first | exact absurd rfl hab | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
          have hz1_op : z1 = x.tt &&& y.tt ∨ z1 = x.tt ||| y.tt := by
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hab_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hz1.1
            · rcases hz1.1 with h | h
              · left; rw [h, Nat.and_comm]
              · right; rw [h, Nat.or_comm]
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            have habsorb : ∀ p q : ℕ, (p &&& q) &&& p = p &&& q ∧ (p &&& q) ||| p = p ∧
                (p ||| q) &&& p = p ∧ (p ||| q) ||| p = p ||| q := fun p q => by
              refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]; cases p.testBit r <;> cases q.testBit r <;> rfl)
            rcases hz1_op with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases htz with h | h
            · right; right; left; rw [h, (habsorb x.tt y.tt).1]
            · left; rw [h, (habsorb x.tt y.tt).2.1]
            · right; right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).1, Nat.and_comm]
            · right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).2.1]
            · left; rw [h, (habsorb x.tt y.tt).2.2.1]
            · right; right; right; left; rw [h, (habsorb x.tt y.tt).2.2.2]
            · right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.1]
            · right; right; right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.2, Nat.or_comm]
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : z1 = M ^^^ target := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rw [← hu_eq] at h1
              have := congrArg (M ^^^ ·) h1; simpa [← Nat.xor_assoc] using this.symm
            rcases hz1_op with he | he
            · right; right; right; right; left; exact he.symm.trans hz2_eq
            · right; right; right; right; right; left; exact he.symm.trans hz2_eq
        · have ha_xy : a = x.tt ∨ a = y.tt := hmem_xy a (Finset.mem_union_left _ (by simp))
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            rcases ha_xy with rfl | rfl <;> rcases hw with rfl | rfl
            · exfalso
              have hza := hcomp_and_or x.tt (hsub x (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases htz with h | h
              · right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
            · rcases htz with h | h
              · right; right; right; right; right; right; right; right; left; rw [Nat.and_comm]; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; right; right; rw [Nat.or_comm]; exact (hz1_eq ▸ h).symm
            · exfalso
              have hza := hcomp_and_or y.tt (hsub y (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at h1
            have hat : a = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            rcases ha_xy with rfl | rfl
            · left; exact hat
            · right; left; exact hat
      | [x, y, w], _, _ =>
        have hnd3 : x.tt ≠ y.tt ∧ x.tt ≠ w.tt ∧ y.tt ≠ w.tt := by
          have h1 := List.nodup_cons.mp hnd
          have h2 := List.nodup_cons.mp h1.2
          exact ⟨fun he => h1.1 (by simp [he]), fun he => h1.1 (by simp [he]), fun he => h2.1 (by simp [he])⟩
        have h3fs : ({x.tt, y.tt, w.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        have hcard3 : (A1 ∪ rest1).card = 3 := by
          rw [← h3fs, Finset.card_insert_of_notMem (by simp [hnd3.1, hnd3.2.1]),
              Finset.card_insert_of_notMem (by simp [hnd3.2.2]), Finset.card_singleton]
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, _⟩
        · rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, _⟩
          · have hrcard : rest1.card = 1 := by
              have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hrcard
            subst hc_eq
            have huv_pair : (u = z1 ∧ v = c) ∨ (u = c ∧ v = z1) := by
              have h1 : u ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              have h2 : v ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have habc : ({a, b, c} : Finset ℕ) = {x.tt, y.tt, w.tt} := by
              rw [h3fs]; ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
            have ha_nc : a ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {a} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hb_nc : b ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {b} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hperm3 : (c = w.tt ∧ ((a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt))) ∨
                          (c = y.tt ∧ ((a = x.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = x.tt))) ∨
                          (c = x.tt ∧ ((a = y.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = y.tt))) := by
              have ha : a ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hb : b ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hc' : c ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc'
              rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
                first
                | exact absurd rfl hab
                | exact absurd rfl ha_nc
                | exact absurd rfl hb_nc
                | exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
                | exact Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
                | exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
            have htz : target = z1 &&& c ∨ target = z1 ||| c := by
              rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq]
            have hl3 : ∀ p q r : ℕ, (p &&& q) &&& r = (q &&& p) &&& r ∧ (p ||| q) ||| r = (q ||| p) ||| r ∧
                (p &&& r) &&& q = (p &&& q) &&& r ∧ (q &&& r) &&& p = (p &&& q) &&& r ∧
                (p ||| r) ||| q = (p ||| q) ||| r ∧ (q ||| r) ||| p = (p ||| q) ||| r := fun p q r => by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                (apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_land, Nat.testBit_lor];
                 cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
            rcases hperm3 with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
              rcases hz1.1 with rfl | rfl <;> rcases htz with h | h
            all_goals
              try (rw [Nat.and_comm y.tt x.tt] at h)
              try (rw [Nat.or_comm y.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt x.tt] at h)
              try (rw [Nat.or_comm w.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt y.tt] at h)
              try (rw [Nat.or_comm w.tt y.tt] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.2] at h)
              simp [← h]
          · exfalso
            have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
            rw [Finset.card_insert_of_notMem hzr1] at hc1
            have hr0 : rest1.card = 0 := by omega
            have hu := Finset.card_union_le ({a, b} : Finset ℕ) rest1
            have h2 := Finset.card_insert_le a {b}; simp at h2; omega
        · exfalso
          have hrcard : rest1.card ≤ 1 := by
            rcases hok2 with ⟨u, v, huv, rfl, _⟩ | ⟨u, rfl, _⟩
            · have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            · have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
              rw [Finset.card_insert_of_notMem hzr1] at hc1; omega
          have hu := Finset.card_union_le ({a} : Finset ℕ) rest1; rw [Finset.card_singleton] at hu; omega
      | _ :: _ :: _ :: _ :: _, hc, _ => simp only [List.length_cons] at hc; omega
def sumLaneC (ws : List W) (l : ℕ) : ℕ := (ws.map fun w => laneVal w.c l).sum
lemma sumLaneC_le_filter {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    {l : ℕ} (hl : l < lanes.length) :
    sumLaneC ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true)).card := by
  induction ws with
  | nil => simp [sumLaneC]
  | cons w rest ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have iht := ih hnd'.2 hwf_r
    have ⟨hc1, hcP⟩ := (WWF_c_bitLane hwf_w).2 l hl
    simp only [sumLaneC, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
    have hnm : w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true) :=
      fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf : isFlatOn (lanes.getD l (0, 0)).1 w.tt = true
    · simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold sumLaneC at iht; omega
    · have hc0 : laneVal w.c l = 0 := by
        by_contra hne; exact hf (hcP (by omega))
      simp only [hf, hc0, Nat.zero_add]; exact iht
def LaneInv (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (k pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    laneVal pz l ≤ 62 ∧
    ∃ u : ℕ, ∃ av : Finset ℕ,
      reachAv (bopM M_l) (uopM M_l) u (avM_fn M_l) av ∧
      (∀ w ∈ ws, inAvailM M_l av (w.tt &&& M_l)) ∧
      laneVal pz l + lb_l + sumLaneC ws l = 32 + u + k
lemma laneInv_guard {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes k pz ws)
    (htr : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& packedGuard lanes.length = packedGuard lanes.length := by
  rw [laneVal_guard_iff lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, inAvailM (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, hm_le, hb_m⟩ := liveTrace_proj_submat hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := reachAv_build hr_av hb_m
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    exact hno (build_mono hb_all (by omega))
  have hfc := sumLaneC_le_filter hnd hwf hl
  omega
lemma mem_kidsBInner_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsBInner, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsBInner, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc
lemma mem_kidsBOuter_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (l1 post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ kidsBOuter cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, kidsBOuter, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact mem_kidsBInner_app l1 [] accCut post c (by simpa using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, kidsBOuter, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc
lemma mem_kidsU_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      c ∈ kidsUOne cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (ncuts d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ kidsU cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsU, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsU, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc
lemma sumLaneC_perm {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : sumLaneC l1 l = sumLaneC l2 l :=
  (hp.map _).sum_eq
lemma laneInv_binary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {k pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : LaneInv avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA keepB : Bool) :
    let pz0 := (pz + (a.c &&& b.c)) - nw.c
    let pz' := match keepA, keepB with
      | false, false => pz0
      | true, false => pz0 - a.c
      | false, true => pz0 - b.c
      | true, true => (pz0 - a.c) - b.c
    let cws := match keepA, keepB with
      | false, false => nw :: r
      | true, false => nw :: a :: r
      | false, true => nw :: b :: r
      | true, true => nw :: a :: b :: r
    LaneInv avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧
      laneVal pz0 l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hbc_bl := WWF_c_bitLane hwf_b
  have habc_lt : a.c &&& b.c < 64 ^ lanes.length := lt_64_pow_land_left hac_bl.1
  have hzc_lt : nw.c < 64 ^ lanes.length := by
    rw [hnw_c]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact lt_64_pow_lor (lt_64_pow_lor hwf_a.ha.1 hwf_b.ha.1) (lt_64_pow_land_left hwf_a.hb.1)
    · exact lt_64_pow_lor (lt_64_pow_land_left hwf_a.ha.1) (lt_64_pow_lor hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1 : ∀ l < lanes.length, laneVal nw.c l ≤ 1 := by
    intro l hl; rw [hnw_c]
    have h1 := (hwf_a.ha.2 l hl).1; have h2 := (hwf_a.hb.2 l hl).1
    have h3 := (hwf_b.ha.2 l hl).1; have h4 := (hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
    · exact bit01_le1_and h1 h2 h3 h4
    · exact bit01_le1_or h1 h2 h3 h4
  have habc_le1 : ∀ l < lanes.length, laneVal (a.c &&& b.c) l ≤ 1 := by
    intro l hl; rw [laneVal_land]
    have h1 := (hac_bl.2 l hl).1; have h2 := (hbc_bl.2 l hl).1
    exact (bit01_and h1 h2).1
  have hadd := laneVal_add_packed lanes.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
    have := (hinv.2 l hl).1; have := habc_le1 l hl; omega)
  have hsub0 := laneVal_sub_packed lanes.length (pz + (a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl => by
    rw [hadd.2 l hl]; have := hge32 l hl; have := hzc_le1 l hl; omega)
  have hcl := flat_binary_closed hwf_a hwf_b isOr
  have hpz0_props : ∀ l < lanes.length, laneVal ((pz + (a.c &&& b.c)) - nw.c) l ≤ 62 ∧
      31 ≤ laneVal ((pz + (a.c &&& b.c)) - nw.c) l ∧
      laneVal ((pz + (a.c &&& b.c)) - nw.c) l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l := by
    intro l hl
    rw [hsub0.2 l hl, hadd.2 l hl]
    have h62 := (hinv.2 l hl).1
    have h32 := hge32 l hl
    have hcz := hzc_le1 l hl
    have hle_cz : laneVal (a.c &&& b.c) l ≤ laneVal nw.c l := by rw [hnw_c]; exact hcl l hl
    omega
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        reachAv (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hb_in : b ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + laneVal b.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal nw.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]
    have ⟨_, _, hpz0_eq⟩ := hpz0_props l hl
    have hca1 := (hac_bl.2 l hl).1; have hcb1 := (hbc_bl.2 l hl).1
    by_cases hboth0 : laneVal a.c l = 0 ∧ laneVal b.c l = 0
    · rcases restrict_step_bop av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
      · refine ⟨u + 1, av, reachAv_snoc_noop hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, reachAv_snoc_bop hr_av ha' hb' hab' hz', ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
          · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rw [hwb]; rcases hav_ws b hb_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
    · have hone : laneVal a.c l = 1 ∨ laneVal b.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rcases hone with hca | hcb
        · rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.zero_or]; exact hav_ws b hb_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hav_ws b hb_in
            · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
        · rcases (isFlatOn_iff _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.or_zero]; exact hav_ws a ha_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact hav_ws a ha_in
            · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
      refine ⟨u, av, hr_av, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · rw [hwb]; exact hav_ws b hb_in
        · exact hav_ws w (hr_in w hrw)
      · have hrel := (bit01_and_add hca1 hcb1).2 hone
        rw [laneVal_land] at hpz0_eq
        omega
  refine ⟨?_, hsub0.1, fun l hl => ⟨(hpz0_props l hl).1, (hpz0_props l hl).2.2⟩⟩
  cases keepA <;> cases keepB
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨(hpz0_props l hl).1, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsb := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hcb := (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: b :: r) l = laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    have hsab := laneVal_sub_packed lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1
    have hca := (hac_bl.2 l hl).1; have hcb := (hbc_bl.2 l hl).1
    rw [hsab.2 l hl, hsa.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: b :: r) l = laneVal a.c l + laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
lemma laneInv_unary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    {k pz : ℕ} {ws r : List W} {a nw : W}
    (hwf_a : WWF M pairs lanes a)
    (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
    (hz_uop : nw.tt ∈ uopM M a.tt)
    (hperm : ws.Perm (a :: r))
    (hinv : LaneInv avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    LaneInv avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧ laneVal pz0 l = laneVal pz l - laneVal a.c l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hsub0 := laneVal_sub_packed lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        reachAv (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal (pz - a.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal a.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons, hnw_c]
    have hca1 := (hac_bl.2 l hl).1; have h32 := hge32 l hl
    rw [hsub0.2 l hl]
    by_cases hca0 : laneVal a.c l = 0
    · rcases restrict_step_uop (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a', ha', hz'⟩
      · refine ⟨u + 1, av, reachAv_snoc_noop hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, reachAv_snoc_uop hr_av ha' hz', ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    · have hca1' : laneVal a.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rw [hnw_tt, restrict_xor (hL_sub _ hmem)]
        rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
        · right; left; rw [h0, Nat.xor_zero]
        · left; rw [h1, Nat.xor_self]
      refine ⟨u, av, hr_av, ?_, by omega⟩
      intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      · exact hz_in
      · rw [hwa]; exact hav_ws a ha_in
      · exact hav_ws w (hr_in w hrw)
  refine ⟨?_, hsub0.1, fun l hl => ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, hsub0.2 l hl⟩⟩
  cases keepA <;> simp only [↓reduceIte, Bool.false_eq_true]
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, u', av', hr',
      fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hinv.2 l hl).1; have h32 := hge32 l hl; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl, hsub0.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega
lemma step_kidsL {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes (k + 3) pz ws)
    (hpor : livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ c ∈ kidsL M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩,
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        LaneInv avM_fn lanes (k + 2) c.pz c.ws ∧
        livePor (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := livePor_to_trace hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s', ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    have htl_tr := livePor_to_trace htl_por
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have htr_card := liveTrace_card htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l :=
      (laneVal_guard_iff lanes.length pz hinv.1).mp (laneInv_guard hL_ok hnd hwf hinv htr hle)
    let m60 := 2 ^ pairs.length - 1
    let gd := packedGuard lanes.length
    have hmem_chk : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ keepChk m60 chkT chkS cls cpz cws := by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := disjPair_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd, m60]
      · have h0 := ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
        simp [h0, m60]
    rcases hok with ⟨a_tt, b_tt, hab_tt, rfl, hz⟩ | ⟨a_tt, rfl, hz⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      have hb_mem : b_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨wa, hwa_in, rfl⟩ := List.mem_map.mp ha_mem
      obtain ⟨wb, hwb_in, rfl⟩ := List.mem_map.mp hb_mem
      have hwab : wa ≠ wb := fun he => hab_tt (congrArg W.tt he)
      have go : ∀ {d : Bool} {a b : W} {l0 l1 post : List W},
          ws = l0 ++ (a :: (l1 ++ (b :: post))) →
          (ws.map W.tt).toFinset = ({a.tt, b.tt} : Finset ℕ) ∪ rest →
          z ∈ bopM M a.tt b.tt →
          (ls = 0 ∨ ls = a.tt ∨ ls = b.tt ∨ ls < z) →
          (∀ cws : List W, (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts d cws = m60) →
          ∃ c ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              LaneInv avM_fn lanes (k + 2) c.pz c.ws ∧
              livePor (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
        intro d a b l0 l1 post hws hset hz' hpor_ab hcut_c
        let r := l0 ++ l1 ++ post
        have hperm : ws.Perm (a :: b :: r) := by
          rw [hws]
          have p1 : (l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))) := List.perm_middle
          have p2 : (l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ l1 ++ post)) := by
            simpa [List.append_assoc] using (List.perm_middle (l₁ := l0 ++ l1) (a := b) (l₂ := post))
          exact p1.trans (p2.cons a)
        have hnd_abr : ((a :: b :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
        have ha_nr : a.tt ∉ r.map W.tt := fun hm => (List.nodup_cons.mp hnd_abr).1 (List.mem_cons_of_mem _ hm)
        have hb_nr : b.tt ∉ r.map W.tt := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).1
        have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).2
        have hab' : a.tt ≠ b.tt := fun he => (List.nodup_cons.mp hnd_abr).1 (by simp [he])
        have hr_len : ws.length = r.length + 2 := by simpa using hperm.length_eq
        have hwf_a : WWF M pairs lanes a := hwf a (hperm.mem_iff.mpr (by simp))
        have hwf_b : WWF M pairs lanes b := hwf b (hperm.mem_iff.mpr (by simp))
        have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
        have hz_props := Finset.mem_filter.mp hz'
        have hfr : isFreshW M z ws = true :=
          isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b : porOk ls a.tt b.tt z = true := porOk_of ls a.tt b.tt z hpor_ab
        have hz_op : ∃ isOr : Bool, z = if isOr then a.tt ||| b.tt else a.tt &&& b.tt := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_props
          rcases hz_props.1 with h | h
          · exact ⟨false, h⟩
          · exact ⟨true, h⟩
        obtain ⟨isOr, hz_eq⟩ := hz_op
        let zlo := if isOr then a.lo ||| b.lo else a.lo &&& b.lo
        let zhi := if isOr then a.hi ||| b.hi else a.hi &&& b.hi
        let zs1 := zlo ^^^ zhi
        let zs0 := zlo &&& zs1
        let za := if isOr then a.a &&& b.a else a.a ||| b.a
        let zb := if isOr then a.b ||| b.b else a.b &&& b.b
        let zc := za ||| zb
        let nw : W := ⟨z, zlo, zhi, zs0, zs1, za, zb, zc⟩
        have hwf_nw : WWF M pairs lanes nw := by
          cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
          · subst hz_eq; exact WWF_and hwf_a hwf_b
          · subst hz_eq; exact WWF_or hwf_a hwf_b
        have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt ∧ v ≠ b.tt := by
          intro v
          have hbase : (ws.map W.tt).toFinset = insert a.tt (insert b.tt (r.map W.tt).toFinset) := by
            ext x; simp [(hperm.map W.tt).mem_iff]
          have he : v ∈ insert a.tt (insert b.tt (r.map W.tt).toFinset) ↔ v ∈ ({a.tt, b.tt} : Finset ℕ) ∪ rest := by
            rw [← hbase, ← hset]
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
          constructor
          · intro hv
            have h1 : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
            have h2 : v ≠ b.tt := fun h => hb_nr (h ▸ hv)
            rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact ⟨hr, h1, h2⟩
          · rintro ⟨hv, h1, h2⟩
            rcases he.mpr (Or.inr hv) with h | h | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact hr
        let keepA : Bool := decide (a.tt ∈ rest)
        let keepB : Bool := decide (b.tt ∈ rest)
        let pz0 := (pz + (a.c &&& b.c)) - nw.c
        have hli := laneInv_binary_step (nw := nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
        have hstep_inv := hli.1
        have hpz0_lt := hli.2.1
        have h_cws_def : ∃ cws cpz,
            cws = (match keepA, keepB with | false, false => nw :: r | true, false => nw :: a :: r | false, true => nw :: b :: r | true, true => nw :: a :: b :: r) ∧
            cpz = (match keepA, keepB with | false, false => pz0 | true, false => pz0 - a.c | false, true => pz0 - b.c | true, true => (pz0 - a.c) - b.c) ∧
            (cws.map W.tt).Nodup ∧ (∀ w ∈ cws, WWF M pairs lanes w) ∧
            (cws.map W.tt).toFinset = insert z rest ∧ cws.length ≤ k + 3 := by
          have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
          have hz_na : z ≠ a.tt := fun he => hout (hset ▸ by simp [he])
          have hz_nb : z ≠ b.tt := fun he => hout (hset ▸ by simp [he])
          cases hka : keepA <;> cases hkb : keepB
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: r).map W.tt).Nodup := List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
            have hfs_c : ((nw :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                exact Or.inr ⟨hv, fun h => ha' (h ▸ hv), fun h => hb' (h ▸ hv)⟩
            have hlen_c : (nw :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: r, pz0, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_nb, hz_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h2 : v = b.tt
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr ⟨hv, fun h => ha' (h ▸ hv), h2⟩)
            have hlen_c : (nw :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: b :: r, pz0 - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: a :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · exact Or.inr (Or.inr ⟨hv, h1, fun h => hb' (h ▸ hv)⟩)
            have hlen_c : (nw :: a :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: r, pz0 - a.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nb, hz_nr], List.nodup_cons.mpr ⟨by simp [hab', ha_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩⟩
            have hfs_c : ((nw :: a :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · by_cases h2 : v = b.tt
                  · exact Or.inr (Or.inr (Or.inl h2))
                  · exact Or.inr (Or.inr (Or.inr ⟨hv, h1, h2⟩))
            have hlen_c : (nw :: a :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: b :: r, (pz0 - a.c) - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
        obtain ⟨cws, cpz, hcws_eq, hcpz_eq, hnc, hwfc, hfc, hlen_c⟩ := h_cws_def
        have hstep_inv' : LaneInv avM_fn lanes (k + 2) cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
        have hpz0_gd : pz0 &&& gd = gd := by
          rw [laneVal_guard_iff lanes.length pz0 hpz0_lt]
          intro l hl
          have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hsub_le : laneVal cpz l ≤ laneVal pz0 l := by
            rw [hcpz_eq]
            have hac_bl := WWF_c_bitLane hwf_a; have hbc_bl := WWF_c_bitLane hwf_b
            have h31 : ∀ j < lanes.length, 31 ≤ laneVal pz0 j := by
              intro j hj
              have hq : laneVal pz0 j + laneVal nw.c j = laneVal pz j + laneVal (a.c &&& b.c) j := (hli.2.2 j hj).2
              have := hge32 j hj
              have := (WWF_c_bitLane hwf_nw).2 j hj |>.1
              omega
            cases keepA <;> cases keepB
            · exact le_refl _
            · rw [(laneVal_sub_packed lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj => by
                have := h31 j hj; have := (hbc_bl.2 j hj).1; omega)).2 l hl]; omega
            · rw [(laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)).2 l hl]; omega
            · have hsa := laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)
              have hsab := laneVal_sub_packed lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj => by
                rw [hsa.2 j hj]; have := h31 j hj; have := (hac_bl.2 j hj).1; have := (hbc_bl.2 j hj).1; omega)
              rw [hsab.2 l hl, hsa.2 l hl]; omega
          omega
        have hcut : ncuts d cws = m60 := hcut_c cws hnc hwfc hfc
        have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r := by
          simp [r, ncuts_append, Nat.or_assoc]
        have hbin : ⟨z, cpz, cws⟩ ∈ kidsBOne M m60 gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) r post isOr := by
          unfold kidsBOne
          have hpor' : porOk ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hpor_b
          have hpz0' : Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true := by
            simpa [Nat.beq_eq, land_eq, lor_eq, pz0, nw, zc, za, zb] using hpz0_gd
          have hfr' : isFreshW M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hfr
          simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfr']
          have hcond_pz0 : Nat.beq (Nat.land pz0 gd) gd = true := Nat.beq_eq.mpr hpz0_gd
          have hbase_eq : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post)) (if d then zs1 else zs0) =
              wsep d nw ||| ncuts d r := by
            rw [hbase_cut, lor_eq, Nat.or_comm]; cases d <;> rfl
          have hnw_eq : (⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt,
              if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
              if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
              Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
              Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
              if isOr then Nat.land a.a b.a else Nat.lor a.a b.a,
              if isOr then Nat.lor a.b b.b else Nat.land a.b b.b,
              Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩ : W) = nw := by
            cases isOr <;> simp [nw, hz_eq, zlo, zhi, zs1, zs0, za, zb, zc]
          have hz_if : (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z := by
            cases isOr <;> simp [hz_eq]
          have hpz0_if : Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0 := by
            cases isOr <;> rfl
          simp only [hpz0_if, hcond_pz0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hbase_if : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post))
              (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| ncuts d r := by
            cases isOr <;> simpa [zlo, zhi, zs1, zs0, land_eq, lor_eq, xor_eq] using hbase_eq
          rw [hnw_eq, hz_if, hbase_if]
          simp only [List.mem_append]
          cases hka : keepA <;> cases hkb : keepB <;> simp only [hka, hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b : Nat.ble (Nat.sub ws.length 1) (k + 3) = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b : Nat.beq (wsep d nw ||| ncuts d r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d b)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d a)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - a.c) (nw :: a :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            right
            have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 3)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz0 - a.c) - b.c) (nw :: a :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        have hmem_out : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z, cpz, cws⟩
            have hrEq : rOfW (l0.reverse ++ []) l1.reverse post = r := by simp [rOfW, r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por⟩
      unfold kidsL; simp only [lenW_eq]
      split_ifs with htight hcut0
      · have hlen_t : ws.length = k + 4 := Nat.beq_eq.mp htight
        have hcut_child : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60 := by
          intro cws hnc hwfc hfc
          have hwr : ws.length ≤ rest.card + 2 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
            have h1 := Finset.card_union_le ({wa.tt, wb.tt} : Finset ℕ) rest
            have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
          have hclen : cws.length = k + 3 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
        have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · exact go hws hs hz hpor_pair hcut_child
        · exact go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
      · exfalso
        have h0 := ncuts0_of_live hp hnd hwf htr hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      · have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, ha_in, rfl⟩ := List.mem_map.mp ha_mem
      have hz_props := Finset.mem_filter.mp hz
      have hzeq : z = M ^^^ a.tt := Finset.mem_singleton.mp hz_props.1
      have hws_le : ws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
        have := Finset.card_union_le ({a.tt} : Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
      have hfr : isFreshW M z ws = true :=
        isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      have hpor_u : porOk1 ls a.tt z = true := porOk1_of ls a.tt z (by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
        · exact Or.inr (Or.inr hlt))
      obtain ⟨l0, post, hws⟩ := List.append_of_mem ha_in
      let r := l0 ++ post
      have hperm : ws.Perm (a :: r) := by rw [hws]; exact List.perm_middle
      have hnd_ar : ((a :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
      have ha_nr : a.tt ∉ r.map W.tt := (List.nodup_cons.mp hnd_ar).1
      have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp hnd_ar).2
      have hr_len : ws.length = r.length + 1 := by simpa using hperm.length_eq
      have hwf_a : WWF M pairs lanes a := hwf a ha_in
      have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
      let nw : W := ⟨z, m60 ^^^ a.lo, m60 ^^^ a.hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩
      have hwf_nw : WWF M pairs lanes nw := by
        subst hzeq
        exact WWF_not (fun pq h => ⟨(hp pq h).1, (hp pq h).2.2.1⟩) (fun p h => (hL_ok p h).1) hwf_a
      have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt := by
        intro v
        have hbase : (ws.map W.tt).toFinset = insert a.tt (r.map W.tt).toFinset := by
          ext x; simp [(hperm.map W.tt).mem_iff]
        have he : v ∈ insert a.tt (r.map W.tt).toFinset ↔ v ∈ ({a.tt} : Finset ℕ) ∪ rest := by rw [← hbase, ← hs]
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
        constructor
        · intro hv; have hne : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
          rcases he.mp (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact ⟨hr, hne⟩
        · rintro ⟨hv, hne⟩
          rcases he.mpr (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact hr
      let keepA : Bool := decide (a.tt ∈ rest)
      have hli := laneInv_unary_step (nw := nw) (fun p h => (hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
      have hstep_inv := hli.1
      have hpz0_lt := hli.2.1
      have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
      have hz_na : z ≠ a.tt := fun he => hout (hs ▸ by simp [he])
      let cws := if keepA then nw :: a :: r else nw :: r
      let cpz := if keepA then (pz - a.c) - a.c else pz - a.c
      have hnd_c : (cws.map W.tt).Nodup := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · exact List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
        · exact List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
      have hwfc : ∀ w ∈ cws, WWF M pairs lanes w := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw
      have hfc : (cws.map W.tt).toFinset = insert z rest := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl; exact Or.inr ⟨hv, fun h => ha' (h ▸ hv)⟩
        · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl
            by_cases h1 : v = a.tt
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr ⟨hv, h1⟩)
      have hlen_c : cws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfc, Finset.card_insert_of_notMem hzr]; omega
      have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
      have hpz0_gd : (pz - a.c) &&& gd = gd := by
        rw [laneVal_guard_iff lanes.length (pz - a.c) hpz0_lt]
        intro l hl
        have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
        cases hka : keepA <;> simp only [cpz, hka, ↓reduceIte, Bool.false_eq_true] at h32c
        · exact h32c
        · have hac_bl := WWF_c_bitLane hwf_a
          have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
            (fun j hj => by rw [(hli.2.2 j hj).2]; have := hge32 j hj; have := (hac_bl.2 j hj).1; omega)
          rw [hsa.2 l hl] at h32c; omega
      have hcut : ncuts true cws = m60 := ncuts1_of_live hp hwfc (hfc ▸ htl_tr)
      have hbase_cut : Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r := by
        simp [r, ncuts_append]
      have hun : ⟨z, cpz, cws⟩ ∈ kidsUOne M m60 gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (ncuts true l0)) r post := by
        unfold kidsUOne
        have hpor' : porOk1 ls a.tt (Nat.xor M a.tt) = true := by simpa [xor_eq, ← hzeq] using hpor_u
        have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
        have hfr' : isFreshW M (Nat.xor M a.tt) ws = true := by simpa [xor_eq, ← hzeq] using hfr
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq : (⟨Nat.xor M a.tt, Nat.xor m60 a.lo, Nat.xor m60 a.hi, Nat.land a.hi a.s1, a.s1, a.b, a.a, a.c⟩ : W) = nw := by
          simp [nw, hzeq]
        have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post)) a.s1 = wsep true nw ||| ncuts true r := by
          rw [hbase_cut, lor_eq, Nat.or_comm]; rfl
        rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
        cases hka : keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
          have hcut_b : Nat.beq (wsep true nw ||| ncuts true r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
          simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq ws.length (k + 3)) (true && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz - a.c) (nw :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        · right
          have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
          have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
          simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 3)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz - a.c) - a.c) (nw :: a :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
      have hmem_un : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws ws [] 0 := by
        have htmp : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
          apply mem_kidsU_app l0 [] 0 post ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      unfold kidsL; simp only [lenW_eq]
      have hne_cap : Nat.beq ws.length (k + 4) = false := by
        cases hb : Nat.beq ws.length (k + 4)
        · rfl
        · have := Nat.beq_eq.mp hb; omega
      simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨z, cpz, cws⟩, List.mem_append_right _ hmem_un, zs', hle', hnd_c, hwfc, hstep_inv, hfc ▸ htl_por⟩
theorem noptF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      LaneInv avM_fn lanes k pz ws →
      livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    simp [noptF, isGoalW_eq, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact reach1W_complete hnd (livePor_to_trace hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact reach2W_complete hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (livePor_to_trace hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change stepF M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ls pz ws = true
        have hst := stepF_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [isGoalW_eq, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
def packFlatA (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * packFlatA tt rest
def packFlatB (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * packFlatB tt rest
lemma packFlatA_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatA tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = 0) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatA], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatA
    have hbit : (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) / 64 =
            packFlatA tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma packFlatB_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatB tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatB], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatB
    have hbit : (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) / 64 =
            packFlatB tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma sumC_props {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (hlen : ws.length ≤ 63) :
    sumC ws < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (sumC ws) l = sumLaneC ws l ∧ sumLaneC ws l ≤ ws.length := by
  induction ws with
  | nil =>
    exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, sumLaneC, laneVal_eq], by simp [sumLaneC]⟩⟩
  | cons w rest ih =>
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r, hl_r⟩ := ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl := WWF_c_bitLane hwf_w
    have hadd := laneVal_add_packed lanes.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
      have := (hc_bl.2 l hl).1; have := (hl_r l hl).1; have := (hl_r l hl).2
      simp only [List.length_cons] at hlen; omega)
    refine ⟨hadd.1, fun l hl => ?_⟩
    change laneVal (w.c + sumC rest) l = laneVal w.c l + sumLaneC rest l ∧
      laneVal w.c l + sumLaneC rest l ≤ rest.length + 1
    rw [hadd.2 l hl, (hl_r l hl).1]
    have := (hc_bl.2 l hl).1; have := (hl_r l hl).2
    exact ⟨rfl, by omega⟩
end Soundness
section CircP
def NM : ℕ := 36
def CELL_FULL : ℕ := 68719476735
def TARGET_FULL : ℕ := 16372544360
lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel
lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]
def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
def avM (M : ℕ) : Finset ℕ := (INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def SubRefute (M k : ℕ) : Prop := ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k (avM M)
def checkW (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf pairs w.tt) && Nat.beq w.hi (hiOf pairs w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (packFlatA w.tt lanes) && Nat.beq w.b (packFlatB w.tt lanes) &&
  Nat.beq w.c (Nat.lor w.a w.b)
def mkW (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
  let lo := loOf pairs w
  let hi := hiOf pairs w
  let s1 := Nat.xor lo hi
  let s0 := Nat.land lo s1
  let a := packFlatA w lanes
  let b := packFlatB w lanes
  ⟨w, lo, hi, s0, s1, a, b, Nat.lor a b⟩
def dedupNat : List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | x :: xs, acc => if acc.contains x then dedupNat xs acc else dedupNat xs (x :: acc)
def mkInpw (M target : ℕ) (lanes : List (ℕ × ℕ)) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (INP_ALL.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)
def checkNode (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 13 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (18 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  INP_ALL.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (INP_ALL.map (fun x => Nat.land x M)).contains w.tt)
lemma checkW_WWF {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : checkW M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold checkW at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, land_eq, lor_eq, xor_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, _⟩, _⟩, hlo⟩, hhi⟩, hs1⟩, hs0⟩, ha⟩, hb⟩, hc⟩ := h
  refine ⟨hsub, hlo, hhi, hs1, hs0, ?_, ?_, hc⟩
  · rw [ha]; exact packFlatA_bitLane w.tt lanes
  · rw [hb]; exact packFlatB_bitLane w.tt lanes
theorem prove_submat {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefute M K := by
  unfold checkNode at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK11⟩, hL_chk⟩, hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM p.1) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 18 + K := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro hb
  rw [← ht_eq] at hb
  obtain ⟨zs, hzs_le, S, hS_sub, hpor⟩ := exists_min_por hb
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avM, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePor_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega) (fun v hv => ⟨(hL_bnd v hv).1, by have := (hL_bnd v hv).2; omega⟩)
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv avM lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avM (lanes.getD idx (0, 0)).1, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := (List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l : (binit - sumC l) &&& guard = guard := by
    rw [hguard]; exact laneInv_guard hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < NM, M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg : ∃ b < NM, M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : okRoot m60 guard binit K l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hl_root : l ∈ inpw.sublists.filter (okRoot m60 guard binit K) := List.mem_filter.mpr ⟨hl_sub, hok⟩
  have h1 := noptF_complete ht0 ht1 hpairs hL_props K 0 (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !noptF M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)
theorem getD_map_row (W : List (List Bool)) (i r : ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp
theorem beh_testBit (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, testBit_enc, getD_map_row]
theorem row_of_lt {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h
theorem row_of_ge {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
theorem getD_step_ne {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
    (step w g).getD i false = w.getD i false := by
  simp only [step, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
theorem getD_step_eq {w : List Bool} {g : Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]
theorem mapstep_row (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]
theorem beh_old {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [row_of_ge (Nat.le_of_not_lt h)]
theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
  · rw [row_of_ge (Nat.le_of_not_lt h)]; rfl
theorem beh_ltNM {W : List (List Bool)} (hN : W.length = NM) (i r : ℕ) (hr : NM ≤ r) :
    (beh W i).testBit r = false := by
  rw [beh_testBit, row_of_ge (by omega)]; rfl
lemma land_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x &&& CELL_FULL = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
lemma lor_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x ||| CELL_FULL = CELL_FULL := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
def okGateN (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2
theorem beh_new {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < NM → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (NM ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (row_of_lt h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl
theorem gate_stepM {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (av : Finset ℕ) (hinv : ∀ i, inAvailM CELL_FULL av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z, (inAvailM CELL_FULL av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM CELL_FULL a b) ∨
        (∃ a ∈ av, z ∈ uopM CELL_FULL a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi := beh_ltNM hN
  have hmk : ∀ r, NM ≤ r → CELL_FULL.testBit r = false := fun r hr => by rw [testBit_CELL]; simp; omega
  have hmk' : ∀ r, r < NM → CELL_FULL.testBit r = true := fun r hr => by rw [testBit_CELL]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, land_CELL (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, land_CELL (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, lor_CELL (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, lor_CELL (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h
def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W
theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl
theorem to_buildM (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g)
    (ht0 : TARGET_FULL ≠ 0) (ht1 : TARGET_FULL ≠ CELL_FULL) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, inAvailM CELL_FULL av (beh W i)) → ∀ o, beh (stepAll gs W) o = TARGET_FULL →
      build (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL gs.length av := by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩ := gate_stepM hl hN av hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = NM := by simp [hN]
    rw [List.length_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨a, ha, hz⟩
    · have hinv' : ∀ i, inAvailM CELL_FULL av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma hX_len : X_FULL.length = NM := by decide +kernel
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 12 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (16372544360 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel
theorem empty_submat (M t n q g b k : Nat) (L : List (Nat × Nat)) (ws : List W)
    (hc : checkNode M t n q g b k L ws = true)
    (hl : ∀ v ∈ L, SubRefute v.1 (v.2 - 1))
    (he : (ws.sublists.filter (okRoot q g b k)).isEmpty = true) : SubRefute M k := by
  apply prove_submat hc hl
  cases eq : ws.sublists.filter (okRoot q g b k) with
  | nil => rfl
  | cons x xs => simp [eq] at he
theorem refute_core (main_refute : SubRefute 68719476735 13) (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (16372544360 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, inAvailM CELL_FULL (avM CELL_FULL) (beh X_FULL i) := by
    intro i; by_cases h : i < 12
    · have hm := List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0 : beh X_FULL i = 0
        · exact Or.inl hx0
        · by_cases hx1 : beh X_FULL i = CELL_FULL
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond hX_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X_FULL) C.output = TARGET_FULL := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X_FULL; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 12 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb
end CircP
end PEqualNP.Outside.V_meta_124934__k14_aux.Lanes
namespace PEqualNP.Outside.V_meta_124934__k14_aux.Banked
open PEqualNP.Outside.V_meta_124934__k14_aux.Lanes
def stock (bank : List Nat) (M : ℕ) : Finset ℕ :=
  (bank.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def Excluded (bank : List Nat) (M k : ℕ) : Prop :=
  ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k (stock bank M)
def under (M : Nat) (banks : List (List Nat)) (ws : List W) : Bool :=
  banks.any (fun b => ws.all (fun w => decide (w.tt ∈ stock b M)))
theorem weaker {a b : List Nat} {M i k : Nat} (sub : stock a M ⊆ stock b M)
    (le : i ≤ k) (ex : Excluded b M k) : Excluded a M i :=
  fun h => ex (build_mono (build_subset h sub) le)
def checkNodeB (bank : List Nat) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 13 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (18 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  bank.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (bank.map (fun x => Nat.land x M)).contains w.tt)
theorem prove {bank : List Nat} {banks : List (List Nat)} {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNodeB bank M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, Excluded bank p.1 (p.2 - 1))
    (hBanks : ∀ b ∈ banks, Excluded b M K)
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => under M banks s.ws || !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    Excluded bank M K := by
  unfold checkNodeB at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK11⟩, hL_chk⟩, hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) ((stock bank) p.1) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 18 + K := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro hb
  rw [← ht_eq] at hb
  obtain ⟨zs, hzs_le, S, hS_sub, hpor⟩ := exists_min_por hb
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [stock, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePor_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega) (fun v hv => ⟨(hL_bnd v hv).1, by have := (hL_bnd v hv).2; omega⟩)
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv (stock bank) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, (stock bank) (lanes.getD idx (0, 0)).1, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := (List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l : (binit - sumC l) &&& guard = guard := by
    rw [hguard]; exact laneInv_guard hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < NM, M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg : ∃ b < NM, M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : okRoot m60 guard binit K l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hl_root : l ∈ inpw.sublists.filter (okRoot m60 guard binit K) := List.mem_filter.mpr ⟨hl_sub, hok⟩
  have h1 := noptF_complete ht0 ht1 hpairs hL_props K 0 (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change (under M banks l || !noptF M target ngoal m60 guard K 0 (binit - sumC l) l) = true at h2
  simp only [Bool.or_eq_true] at h2
  cases h2 with
  | inr hx => rw [h1] at hx; exact Bool.noConfusion hx
  | inl hx =>
    obtain ⟨b, hbmem, hsup⟩ := List.any_eq_true.mp hx
    apply hBanks b hbmem
    rw [← ht_eq]
    apply build_subset (build_mono (liveTrace_to_build htr') hzs_le)
    intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
    exact of_decide_eq_true (List.all_eq_true.mp hsup v hv)
end PEqualNP.Outside.V_meta_124934__k14_aux.Banked
namespace PEqualNP.Outside.V_meta_124934__k14_aux.Compact
open PEqualNP.Outside.V_meta_124934__k14_aux.Lanes
open PEqualNP.Outside.V_meta_124934__k14_aux.Banked
def bank (bits : Nat) : List Nat :=
  (List.range 12).filterMap (fun i => if bits.testBit i then some (INP_ALL.getD i 0) else none)
def inputs (b M : Nat) (cuts : List (Nat × Nat)) : List W :=
  let pairs := mkPairs M (TARGET_FULL &&& M) (List.range NM)
  let projected := ((bank b).map (fun w => w &&& M)).filter (fun w => !Nat.beq w 0 && !Nat.beq w M)
  (dedupNat projected []).map (mkW pairs cuts)
def pairsMask (M : Nat) : Nat := 2^(mkPairs M (TARGET_FULL &&& M) (List.range NM)).length-1
def initialStates (k mask guard init : Nat) (ws : List W) : List St :=
  (ws.sublists.filter (okRoot mask guard init k)).map (fun l => ⟨0, init-sumC l, l⟩)
def good (M k mask guard : Nat) (others : List (List Nat)) (s : St) : Bool :=
  under M others s.ws || !noptF M (TARGET_FULL &&& M) (M ^^^ (TARGET_FULL &&& M)) mask guard k s.ls s.pz s.ws
def audit (b M k : Nat) (cuts : List (Nat × Nat)) (others : List Nat) : Bool :=
  let ws := inputs b M cuts
  let lo := TARGET_FULL &&& M
  let mask := pairsMask M
  let guard := packedGuard cuts.length
  let init := packedBInit k cuts
  checkNodeB (bank b) M lo (M ^^^ lo) mask guard init k cuts ws &&
    (initialStates k mask guard init ws).all (good M k mask guard (others.map bank))
def No (b M k : Nat) : Prop := Excluded (bank b) M k
theorem fromAudit {b M k : Nat} {cuts : List (Nat × Nat)} {others : List Nat}
    (passed : audit b M k cuts others = true)
    (hc : ∀ item ∈ cuts, No b item.1 (item.2-1))
    (hb : ∀ e ∈ others, No e M k) : No b M k := by
  unfold audit at passed
  simp only [Bool.and_eq_true] at passed
  apply Banked.prove passed.1 hc (banks := others.map bank)
  · intro x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    exact hb e he
  · exact passed.2
theorem weaken {b a M i j : Nat} (sub : stock (bank a) M ⊆ stock (bank b) M)
    (le : i ≤ j) (h : No b M j) : No a M i := Banked.weaker sub le h
end PEqualNP.Outside.V_meta_124934__k14_aux.Compact
namespace PEqualNP.Outside.V_meta_124934__k14_aux.Lanes
def swapGateWord (i j w : Nat) : Nat :=
  if w.testBit i = w.testBit j then w else w ^^^ ((2^i) ||| (2^j))
theorem swapGateWord_bit (i j w k : Nat) :
    (swapGateWord i j w).testBit k = w.testBit (Equiv.swap i j k) := by
  by_cases eqij : i = j
  · subst j
    simp [swapGateWord]
  by_cases ki : k = i
  · subst k
    simp only [Equiv.swap_apply_left]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [swapGateWord, if_pos h] using h
    · simp only [swapGateWord, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.true_or]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  by_cases kj : k = j
  · subst k
    simp only [Equiv.swap_apply_right]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [swapGateWord, if_pos h] using h.symm
    · simp only [swapGateWord, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.or_true]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  · rw [Equiv.swap_apply_of_ne_of_ne ki kj]
    unfold swapGateWord
    split
    · rfl
    · simp [Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_two_pow_of_ne (Ne.symm ki),
        Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def permGateWord : List (Nat × Nat) → Nat → Nat
  | [], w => w
  | (i,j)::xs, w => swapGateWord i j (permGateWord xs w)
def permGateIndex : List (Nat × Nat) → Equiv.Perm Nat
  | [] => Equiv.refl _
  | (i,j)::xs => (Equiv.swap i j).trans (permGateIndex xs)
theorem permGateWord_bit (xs : List (Nat × Nat)) (w k : Nat) :
    (permGateWord xs w).testBit k = w.testBit (permGateIndex xs k) := by
  induction xs generalizing k with
  | nil => rfl
  | cons p tail ih =>
    rcases p with ⟨i,j⟩
    exact (swapGateWord_bit i j _ k).trans (ih _)
theorem permGateWord_inj (xs : List (Nat × Nat)) : Function.Injective (permGateWord xs) := by
  intro x y eq
  apply Nat.eq_of_testBit_eq
  intro k
  obtain ⟨j,rfl⟩ := (permGateIndex xs).surjective k
  simpa only [permGateWord_bit] using congrArg (fun z : Nat => z.testBit j) eq
theorem permGateWord_and (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a &&& b) = permGateWord xs a &&& permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_land]
theorem permGateWord_or (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a ||| b) = permGateWord xs a ||| permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_lor]
theorem permGateWord_xor (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a ^^^ b) = permGateWord xs a ^^^ permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_xor]
theorem permGateWord_zero (xs : List (Nat × Nat)) : permGateWord xs 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp [permGateWord_bit]
theorem permGateWord_build (xs : List (Nat × Nat)) (m g : Nat) (k : Nat) (s : Finset Nat) :
    build (bopM m) (uopM m) g k s →
    build (bopM (permGateWord xs m)) (uopM (permGateWord xs m))
      (permGateWord xs g) k (s.image (permGateWord xs)) := by
  let f := permGateWord xs
  have fi : Function.Injective f := permGateWord_inj xs
  have z0 : f 0 = 0 := permGateWord_zero xs
  have proper {x : Nat} (hn : x ≠ 0 ∧ x ≠ m) : f x ≠ 0 ∧ f x ≠ f m :=
    ⟨fun eq => hn.1 (fi (eq.trans z0.symm)),fun eq => hn.2 (fi eq)⟩
  induction k generalizing s with
  | zero =>
    intro h
    exact Finset.mem_image_of_mem f h
  | succ k ih =>
    rintro (skip | ⟨a,ha,b,hb,ne,z,hz,next⟩ | ⟨a,ha,z,hz,next⟩)
    · exact Or.inl (ih s skip)
    · obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inl ⟨f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb,
        fun e => ne (fi e), f z, Finset.mem_filter.mpr ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_insert.mp member with rfl | h
        · exact Finset.mem_insert.mpr (Or.inl (permGateWord_and xs a b))
        · rcases Finset.mem_singleton.mp h with rfl
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (permGateWord_or xs a b)))
      · simpa only [Finset.image_insert] using ih _ next
    · obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inr ⟨f a, Finset.mem_image_of_mem f ha, f z, Finset.mem_filter.mpr
        ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_singleton.mp member with rfl
        exact Finset.mem_singleton.mpr (permGateWord_xor xs m a)
      · simpa only [Finset.image_insert] using ih _ next
end PEqualNP.Outside.V_meta_124934__k14_aux.Lanes
namespace PEqualNP.Outside.V_meta_124934__k14_aux.Compact
open PEqualNP.Outside.V_meta_124934__k14_aux.Lanes PEqualNP.Outside.V_meta_124934__k14_aux.Banked
theorem transported {s t src dst k j : Nat} (swaps : List (Nat × Nat))
    (hm : permGateWord swaps src = dst)
    (hg : permGateWord swaps (TARGET_FULL &&& src) = TARGET_FULL &&& dst)
    (hsub : (stock (bank s) src).image (permGateWord swaps) ⊆ stock (bank t) dst)
    (hle : k ≤ j) (h : No t dst j) : No s src k := by
  intro run
  have old := permGateWord_build swaps src (TARGET_FULL &&& src) k _ run
  rw [hm,hg] at old
  exact h (build_mono (build_subset old hsub) hle)
theorem finish (hc : No 4095 68719476735 13) : Lanes.SubRefute 68719476735 13 := by
  have hb : bank 4095 = INP_ALL := by decide +kernel
  unfold No Excluded at hc
  rw [hb] at hc
  exact hc
end PEqualNP.Outside.V_meta_124934__k14_aux.Compact
namespace PEqualNP.Outside.V_meta_124934__k14_aux.Compact
open PEqualNP.Outside.V_meta_124934__k14_aux.Lanes PEqualNP.Outside.V_meta_124934__k14_aux.Banked
def starting (b M k : Nat) (cs : List (Nat × Nat)) (bs : List Nat) : List St :=
  (initialStates k (pairsMask M) (packedGuard cs.length) (packedBInit k cs) (inputs b M cs)).filter
    (fun s => !under M (bs.map bank) s.ws)
def baseCheck (b M k : Nat) (cs : List (Nat × Nat)) : Bool :=
  checkNodeB (bank b) M (TARGET_FULL &&& M) (M ^^^ (TARGET_FULL &&& M)) (pairsMask M)
    (packedGuard cs.length) (packedBInit k cs) k cs (inputs b M cs)
def testF (M guard k : Nat) (s : St) : Bool :=
  !noptF M (TARGET_FULL &&& M) (M ^^^ (TARGET_FULL &&& M)) (pairsMask M) guard k s.ls s.pz s.ws
theorem assembleAudit {b M k : Nat} {cs : List (Nat × Nat)} {bs : List Nat}
    (ck : baseCheck b M k cs = true)
    (h : (starting b M k cs bs).all (testF M (packedGuard cs.length) k) = true) :
    audit b M k cs bs = true := by
  apply Bool.and_eq_true_iff.mpr ⟨ck, ?_⟩
  apply List.all_eq_true.mpr
  intro s hs
  unfold good
  cases u : under M (bs.map bank) s.ws
  · exact (List.all_eq_true.mp h) s (List.mem_filter.mpr ⟨hs,by simp [u]⟩)
  · rfl
theorem across {M guard k : Nat} (ss : List St)
    (ng : ss.all (fun s => !isGoalW (TARGET_FULL &&& M) s.ws) = true)
    (ok : (ss.flatMap (kidsL M (pairsMask M) guard (k+2))).all (testF M guard (k+2)) = true) :
    ss.all (testF M guard (k+3)) = true :=
  expand_refute M _ _ _ _ k ss ng ok
theorem catAll {α : Type} (ss : List α) (f : α → Bool) (j width : Nat)
    (h : ((ss.drop j).take width).all f = true)
    (t : (ss.drop (j + width)).all f = true) : (ss.drop j).all f = true :=
  all_next ss f j width h t
end PEqualNP.Outside.V_meta_124934__k14_aux.Compact
namespace PEqualNP.Outside.V_meta_124934__k14_aux.Construction
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def exampleCircuit : Circuit := ⟨[⟨.or, [0, 7]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [15, 12]⟩, ⟨.or, [15, 14]⟩, ⟨.or, [14, 11]⟩, ⟨.or, [18, 8]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [20, 21]⟩, ⟨.or, [19, 16]⟩, ⟨.and, [17, 23]⟩, ⟨.or, [24, 22]⟩], 25⟩
theorem upper : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 16372544360 (6 * i.val + j.val)) C) := by
  refine ⟨exampleCircuit, ?_, ?_, by decide, by decide, by decide +kernel⟩
  · intro g hg
    simp [exampleCircuit] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
end PEqualNP.Outside.V_meta_124934__k14_aux.Construction
namespace PEqualNP.Outside.V_meta_124934__k14_aux.Certificate
open PEqualNP.Outside.V_meta_124934__k14_aux.Lanes PEqualNP.Outside.V_meta_124934__k14_aux.Banked PEqualNP.Outside.V_meta_124934__k14_aux.Compact
def wire (t l h a b : Nat) : W := ⟨t,l,h,l &&& (l ^^^ h),l ^^^ h,a,b,a ||| b⟩
def andW (u v : W) : W := wire (u.tt &&& v.tt) (u.lo &&& v.lo) (u.hi &&& v.hi) (u.a ||| v.a) (u.b &&& v.b)
def orW (u v : W) : W := wire (u.tt ||| v.tt) (u.lo ||| v.lo) (u.hi ||| v.hi) (u.a &&& v.a) (u.b ||| v.b)
def notW (m mask : Nat) (u : W) : W := wire (m ^^^ u.tt) (mask ^^^ u.lo) (mask ^^^ u.hi) u.b u.a
abbrev r757 := starting 3727 67628691390 12 [(58902408630,11),(32723560350,11),(67628691328,11),(67628687422,11),(67628437438,11),(66588503998,12),(1056698302,12),(56720834560,8),(30541987868,9),(58902408576,10),(32723560320,10),(58902405174,10),(67628687360,10),(58902187446,10),(65446871100,9),(65447116860,10),(32723558430,10),(32723558400,9),(56720834612,9),(65447116800,9),(58902405120,9),(56720621620,8),(63265550010,11),(50176125870,10)] []
abbrev f757 := testF 67628691390 (packedGuard 24)
abbrev c757 := kidsL 67628691390 (pairsMask 67628691390) (packedGuard 24)
namespace P757
def w0 : W := wire 0x3e 0x3fffffff (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1c0038007 60) 0xe001c0038007) 60) 0xe001c0038007) 60) 0xe001c0038007) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0x40040000001001) 60) 0x40040000001000) 0x0
def w1 : W := wire 0xf80 0xfffffffc0000000 (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe001c0038 60) 0x7000e001c0038) 60) 0x7000e001c0038) 60) 0x7000e001c0038) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x41 60) 0x41041041001040) 60) 0x1040000040000) 0x0
def w2 : W := wire 0x3e000 (Nat.lor (Nat.shiftLeft 0x3fffffff 60) 0x0) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7000e001c0 60) 0x38007000e001c0) 60) 0x38007000e001c0) 60) 0x38007000e001c0) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40 60) 0x1040000) 60) 0x1000000) 0x0
def w3 : W := wire 0xf80000 (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fff 60) 0xfffffffc0000000) 60) 0x0) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18003000600 60) 0xc0018003000600) 60) 0xc0018003000600) 60) 0xc0018003000600) 0x0 0x0
def w4 : W := wire 0x82082082 (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fff 60) 0x3fff8000) 60) 0x7fff) 60) 0x0) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8241048209 60) 0x41208241048209) 60) 0x41208241048209) 60) 0x41208241048209) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40 60) 0x41000041000000) 60) 0x1040000000000) 0x0
def w5 : W := wire 0x208208208 (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1fffc0000000 60) 0xfffe00000000000) 60) 0x1fffc0000000) 60) 0xfffe00000007fff) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2000400080 60) 0x10002000400080) 60) 0x10002000400080) 60) 0x10002000400080) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x41 60) 0x1000000040040) 60) 0x40040000000001) 0x0
def w6 : W := wire 0x410410410 (Nat.lor (Nat.shiftLeft 0xfffe0003fff8000 60) 0x0) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa05140a2814 60) 0x5028a05140a2814) 60) 0x5028a05140a2814) 60) 0x5028a05140a2814) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40000 60) 0x0) 60) 0x0) 0x0
def w7 : W := wire 0x820820820 (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fff 60) 0x0) 60) 0x3fff8000) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x144828905120 60) 0xa24144828905120) 60) 0xa24144828905120) 60) 0xa24144828905120) (Nat.lor (Nat.shiftLeft 0x41000000001 60) 0x1000000000040) 0x0
def w8 : W := orW w3 w0
def w9 : W := orW w6 w0
def w10 : W := orW w3 w1
def w11 : W := orW w5 w1
def w12 : W := orW w6 w1
def w13 : W := orW w3 w2
def w14 : W := orW w7 w2
def w15 : W := orW w4 w3
def w16 : W := orW w6 w3
def w17 : W := orW w6 w4
def w18 : W := orW w6 w5
def w19 : W := orW w7 w6
def w20 : W := notW 67628691390 (pairsMask 67628691390) w3
def w21 : W := notW 67628691390 (pairsMask 67628691390) w6
def z0 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x861820 60) 0x820820820820820) 60) 0x820820820820820)
def z1 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x821820 60) 0x820820820820820) 60) 0x820820820820820)
def states : List St := [⟨16252990,z0,[w8,w3,w1,w2,w4,w5,w6,w7]⟩,⟨17452565566,z0,[w9,w1,w2,w3,w4,w5,w7]⟩,⟨17452565566,z1,[w9,w6,w1,w2,w3,w4,w5,w7]⟩,⟨16256896,z0,[w10,w3,w0,w2,w4,w5,w6,w7]⟩,⟨8726286216,z0,[w11,w0,w2,w3,w4,w6,w7]⟩,⟨17452568464,z1,[w12,w6,w0,w2,w3,w4,w5,w7]⟩,⟨16506880,z0,[w13,w3,w0,w1,w4,w5,w6,w7]⟩,⟨34905253920,z0,[w14,w0,w1,w3,w4,w5,w6]⟩,⟨2197299330,z0,[w15,w3,w0,w1,w2,w5,w6,w7]⟩,⟨17464624144,z1,[w16,w3,w6,w0,w1,w2,w4,w5,w7]⟩,⟨19634136210,z1,[w17,w6,w0,w1,w2,w3,w5,w7]⟩,⟨26178848280,z1,[w18,w6,w0,w1,w2,w3,w4,w7]⟩,⟨52357696560,z1,[w19,w6,w0,w1,w2,w3,w4,w5]⟩,⟨67612438462,z0,[w20,w0,w1,w2,w4,w5,w6,w7]⟩,⟨67612438462,z0,[w20,w3,w0,w1,w2,w4,w5,w6,w7]⟩,⟨50176125870,z1,[w21,w0,w1,w2,w3,w4,w5,w7]⟩]
end P757
abbrev a757 := P757.states
set_option maxRecDepth 100000 in
lemma eq757 : r757.flatMap (c757 11) = a757 := by decide +kernel
abbrev d757_0 := (a757.drop 0).take 2
abbrev e757_0 := d757_0.flatMap (c757 10)
set_option maxRecDepth 100000 in
lemma t757_0_0 : ((e757_0.drop 0).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_0_1 : ((e757_0.drop 1).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_0_2 : ((e757_0.drop 2).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_0_3 : ((e757_0.drop 3).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_0_4 : ((e757_0.drop 4).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_0_5 : ((e757_0.drop 5).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_0_6 : ((e757_0.drop 6).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_0_7 : ((e757_0.drop 7).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_0_8 : ((e757_0.drop 8).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_0_9 : ((e757_0.drop 9).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_0_10 : ((e757_0.drop 10).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_0_11 : ((e757_0.drop 11).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_0_12 : ((e757_0.drop 12).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_0_13 : ((e757_0.drop 13).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_0_14 : ((e757_0.drop 14).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_0_15 : ((e757_0.drop 15).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_0_16 : ((e757_0.drop 16).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_0_17 : ((e757_0.drop 17).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_0_18 : ((e757_0.drop 18).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_0_19 : ((e757_0.drop 19).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_0_20 : ((e757_0.drop 20).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_0_21 : ((e757_0.drop 21).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_0_22 : ((e757_0.drop 22).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_0_23 : ((e757_0.drop 23).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_0_24 : ((e757_0.drop 24).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_0_25 : ((e757_0.drop 25).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_0_26 : ((e757_0.drop 26).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_0_27 : ((e757_0.drop 27).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_0_28 : ((e757_0.drop 28).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_0_29 : ((e757_0.drop 29).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_0_30 : ((e757_0.drop 30).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_0_31 : ((e757_0.drop 31).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma u757_0 : (e757_0.drop 32).all (f757 10) = true := by decide +kernel
lemma u757_0_31 : (e757_0.drop 31).all (f757 10) = true := catAll _ _ 31 1 t757_0_31 u757_0
lemma u757_0_30 : (e757_0.drop 30).all (f757 10) = true := catAll _ _ 30 1 t757_0_30 u757_0_31
lemma u757_0_29 : (e757_0.drop 29).all (f757 10) = true := catAll _ _ 29 1 t757_0_29 u757_0_30
lemma u757_0_28 : (e757_0.drop 28).all (f757 10) = true := catAll _ _ 28 1 t757_0_28 u757_0_29
lemma u757_0_27 : (e757_0.drop 27).all (f757 10) = true := catAll _ _ 27 1 t757_0_27 u757_0_28
lemma u757_0_26 : (e757_0.drop 26).all (f757 10) = true := catAll _ _ 26 1 t757_0_26 u757_0_27
lemma u757_0_25 : (e757_0.drop 25).all (f757 10) = true := catAll _ _ 25 1 t757_0_25 u757_0_26
lemma u757_0_24 : (e757_0.drop 24).all (f757 10) = true := catAll _ _ 24 1 t757_0_24 u757_0_25
lemma u757_0_23 : (e757_0.drop 23).all (f757 10) = true := catAll _ _ 23 1 t757_0_23 u757_0_24
lemma u757_0_22 : (e757_0.drop 22).all (f757 10) = true := catAll _ _ 22 1 t757_0_22 u757_0_23
lemma u757_0_21 : (e757_0.drop 21).all (f757 10) = true := catAll _ _ 21 1 t757_0_21 u757_0_22
lemma u757_0_20 : (e757_0.drop 20).all (f757 10) = true := catAll _ _ 20 1 t757_0_20 u757_0_21
lemma u757_0_19 : (e757_0.drop 19).all (f757 10) = true := catAll _ _ 19 1 t757_0_19 u757_0_20
lemma u757_0_18 : (e757_0.drop 18).all (f757 10) = true := catAll _ _ 18 1 t757_0_18 u757_0_19
lemma u757_0_17 : (e757_0.drop 17).all (f757 10) = true := catAll _ _ 17 1 t757_0_17 u757_0_18
lemma u757_0_16 : (e757_0.drop 16).all (f757 10) = true := catAll _ _ 16 1 t757_0_16 u757_0_17
lemma u757_0_15 : (e757_0.drop 15).all (f757 10) = true := catAll _ _ 15 1 t757_0_15 u757_0_16
lemma u757_0_14 : (e757_0.drop 14).all (f757 10) = true := catAll _ _ 14 1 t757_0_14 u757_0_15
lemma u757_0_13 : (e757_0.drop 13).all (f757 10) = true := catAll _ _ 13 1 t757_0_13 u757_0_14
lemma u757_0_12 : (e757_0.drop 12).all (f757 10) = true := catAll _ _ 12 1 t757_0_12 u757_0_13
lemma u757_0_11 : (e757_0.drop 11).all (f757 10) = true := catAll _ _ 11 1 t757_0_11 u757_0_12
lemma u757_0_10 : (e757_0.drop 10).all (f757 10) = true := catAll _ _ 10 1 t757_0_10 u757_0_11
lemma u757_0_9 : (e757_0.drop 9).all (f757 10) = true := catAll _ _ 9 1 t757_0_9 u757_0_10
lemma u757_0_8 : (e757_0.drop 8).all (f757 10) = true := catAll _ _ 8 1 t757_0_8 u757_0_9
lemma u757_0_7 : (e757_0.drop 7).all (f757 10) = true := catAll _ _ 7 1 t757_0_7 u757_0_8
lemma u757_0_6 : (e757_0.drop 6).all (f757 10) = true := catAll _ _ 6 1 t757_0_6 u757_0_7
lemma u757_0_5 : (e757_0.drop 5).all (f757 10) = true := catAll _ _ 5 1 t757_0_5 u757_0_6
lemma u757_0_4 : (e757_0.drop 4).all (f757 10) = true := catAll _ _ 4 1 t757_0_4 u757_0_5
lemma u757_0_3 : (e757_0.drop 3).all (f757 10) = true := catAll _ _ 3 1 t757_0_3 u757_0_4
lemma u757_0_2 : (e757_0.drop 2).all (f757 10) = true := catAll _ _ 2 1 t757_0_2 u757_0_3
lemma u757_0_1 : (e757_0.drop 1).all (f757 10) = true := catAll _ _ 1 1 t757_0_1 u757_0_2
lemma u757_0_0 : (e757_0.drop 0).all (f757 10) = true := catAll _ _ 0 1 t757_0_0 u757_0_1
set_option maxRecDepth 100000 in
lemma b757_0 : d757_0.all (f757 11) = true := across d757_0 (by decide +kernel) u757_0_0
abbrev d757_2 := (a757.drop 2).take 2
abbrev e757_2 := d757_2.flatMap (c757 10)
set_option maxRecDepth 100000 in
lemma t757_2_0 : ((e757_2.drop 0).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_2_1 : ((e757_2.drop 1).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_2_2 : ((e757_2.drop 2).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_2_3 : ((e757_2.drop 3).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_2_4 : ((e757_2.drop 4).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_2_5 : ((e757_2.drop 5).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_2_6 : ((e757_2.drop 6).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_2_7 : ((e757_2.drop 7).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_2_8 : ((e757_2.drop 8).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_2_9 : ((e757_2.drop 9).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_2_10 : ((e757_2.drop 10).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_2_11 : ((e757_2.drop 11).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_2_12 : ((e757_2.drop 12).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_2_13 : ((e757_2.drop 13).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_2_14 : ((e757_2.drop 14).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_2_15 : ((e757_2.drop 15).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_2_16 : ((e757_2.drop 16).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_2_17 : ((e757_2.drop 17).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_2_18 : ((e757_2.drop 18).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_2_19 : ((e757_2.drop 19).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_2_20 : ((e757_2.drop 20).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_2_21 : ((e757_2.drop 21).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_2_22 : ((e757_2.drop 22).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_2_23 : ((e757_2.drop 23).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_2_24 : ((e757_2.drop 24).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_2_25 : ((e757_2.drop 25).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_2_26 : ((e757_2.drop 26).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_2_27 : ((e757_2.drop 27).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_2_28 : ((e757_2.drop 28).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_2_29 : ((e757_2.drop 29).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_2_30 : ((e757_2.drop 30).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_2_31 : ((e757_2.drop 31).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_2_32 : ((e757_2.drop 32).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma u757_2 : (e757_2.drop 33).all (f757 10) = true := by decide +kernel
lemma u757_2_32 : (e757_2.drop 32).all (f757 10) = true := catAll _ _ 32 1 t757_2_32 u757_2
lemma u757_2_31 : (e757_2.drop 31).all (f757 10) = true := catAll _ _ 31 1 t757_2_31 u757_2_32
lemma u757_2_30 : (e757_2.drop 30).all (f757 10) = true := catAll _ _ 30 1 t757_2_30 u757_2_31
lemma u757_2_29 : (e757_2.drop 29).all (f757 10) = true := catAll _ _ 29 1 t757_2_29 u757_2_30
lemma u757_2_28 : (e757_2.drop 28).all (f757 10) = true := catAll _ _ 28 1 t757_2_28 u757_2_29
lemma u757_2_27 : (e757_2.drop 27).all (f757 10) = true := catAll _ _ 27 1 t757_2_27 u757_2_28
lemma u757_2_26 : (e757_2.drop 26).all (f757 10) = true := catAll _ _ 26 1 t757_2_26 u757_2_27
lemma u757_2_25 : (e757_2.drop 25).all (f757 10) = true := catAll _ _ 25 1 t757_2_25 u757_2_26
lemma u757_2_24 : (e757_2.drop 24).all (f757 10) = true := catAll _ _ 24 1 t757_2_24 u757_2_25
lemma u757_2_23 : (e757_2.drop 23).all (f757 10) = true := catAll _ _ 23 1 t757_2_23 u757_2_24
lemma u757_2_22 : (e757_2.drop 22).all (f757 10) = true := catAll _ _ 22 1 t757_2_22 u757_2_23
lemma u757_2_21 : (e757_2.drop 21).all (f757 10) = true := catAll _ _ 21 1 t757_2_21 u757_2_22
lemma u757_2_20 : (e757_2.drop 20).all (f757 10) = true := catAll _ _ 20 1 t757_2_20 u757_2_21
lemma u757_2_19 : (e757_2.drop 19).all (f757 10) = true := catAll _ _ 19 1 t757_2_19 u757_2_20
lemma u757_2_18 : (e757_2.drop 18).all (f757 10) = true := catAll _ _ 18 1 t757_2_18 u757_2_19
lemma u757_2_17 : (e757_2.drop 17).all (f757 10) = true := catAll _ _ 17 1 t757_2_17 u757_2_18
lemma u757_2_16 : (e757_2.drop 16).all (f757 10) = true := catAll _ _ 16 1 t757_2_16 u757_2_17
lemma u757_2_15 : (e757_2.drop 15).all (f757 10) = true := catAll _ _ 15 1 t757_2_15 u757_2_16
lemma u757_2_14 : (e757_2.drop 14).all (f757 10) = true := catAll _ _ 14 1 t757_2_14 u757_2_15
lemma u757_2_13 : (e757_2.drop 13).all (f757 10) = true := catAll _ _ 13 1 t757_2_13 u757_2_14
lemma u757_2_12 : (e757_2.drop 12).all (f757 10) = true := catAll _ _ 12 1 t757_2_12 u757_2_13
lemma u757_2_11 : (e757_2.drop 11).all (f757 10) = true := catAll _ _ 11 1 t757_2_11 u757_2_12
lemma u757_2_10 : (e757_2.drop 10).all (f757 10) = true := catAll _ _ 10 1 t757_2_10 u757_2_11
lemma u757_2_9 : (e757_2.drop 9).all (f757 10) = true := catAll _ _ 9 1 t757_2_9 u757_2_10
lemma u757_2_8 : (e757_2.drop 8).all (f757 10) = true := catAll _ _ 8 1 t757_2_8 u757_2_9
lemma u757_2_7 : (e757_2.drop 7).all (f757 10) = true := catAll _ _ 7 1 t757_2_7 u757_2_8
lemma u757_2_6 : (e757_2.drop 6).all (f757 10) = true := catAll _ _ 6 1 t757_2_6 u757_2_7
lemma u757_2_5 : (e757_2.drop 5).all (f757 10) = true := catAll _ _ 5 1 t757_2_5 u757_2_6
lemma u757_2_4 : (e757_2.drop 4).all (f757 10) = true := catAll _ _ 4 1 t757_2_4 u757_2_5
lemma u757_2_3 : (e757_2.drop 3).all (f757 10) = true := catAll _ _ 3 1 t757_2_3 u757_2_4
lemma u757_2_2 : (e757_2.drop 2).all (f757 10) = true := catAll _ _ 2 1 t757_2_2 u757_2_3
lemma u757_2_1 : (e757_2.drop 1).all (f757 10) = true := catAll _ _ 1 1 t757_2_1 u757_2_2
lemma u757_2_0 : (e757_2.drop 0).all (f757 10) = true := catAll _ _ 0 1 t757_2_0 u757_2_1
set_option maxRecDepth 100000 in
lemma b757_2 : d757_2.all (f757 11) = true := across d757_2 (by decide +kernel) u757_2_0
abbrev d757_4 := (a757.drop 4).take 2
abbrev e757_4 := d757_4.flatMap (c757 10)
set_option maxRecDepth 100000 in
lemma t757_4_0 : ((e757_4.drop 0).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_4_1 : ((e757_4.drop 1).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_4_2 : ((e757_4.drop 2).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_4_3 : ((e757_4.drop 3).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_4_4 : ((e757_4.drop 4).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_4_5 : ((e757_4.drop 5).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_4_6 : ((e757_4.drop 6).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_4_7 : ((e757_4.drop 7).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_4_8 : ((e757_4.drop 8).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_4_9 : ((e757_4.drop 9).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_4_10 : ((e757_4.drop 10).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_4_11 : ((e757_4.drop 11).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_4_12 : ((e757_4.drop 12).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_4_13 : ((e757_4.drop 13).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_4_14 : ((e757_4.drop 14).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_4_15 : ((e757_4.drop 15).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_4_16 : ((e757_4.drop 16).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_4_17 : ((e757_4.drop 17).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_4_18 : ((e757_4.drop 18).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_4_19 : ((e757_4.drop 19).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_4_20 : ((e757_4.drop 20).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_4_21 : ((e757_4.drop 21).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_4_22 : ((e757_4.drop 22).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma u757_4 : (e757_4.drop 23).all (f757 10) = true := by decide +kernel
lemma u757_4_22 : (e757_4.drop 22).all (f757 10) = true := catAll _ _ 22 1 t757_4_22 u757_4
lemma u757_4_21 : (e757_4.drop 21).all (f757 10) = true := catAll _ _ 21 1 t757_4_21 u757_4_22
lemma u757_4_20 : (e757_4.drop 20).all (f757 10) = true := catAll _ _ 20 1 t757_4_20 u757_4_21
lemma u757_4_19 : (e757_4.drop 19).all (f757 10) = true := catAll _ _ 19 1 t757_4_19 u757_4_20
lemma u757_4_18 : (e757_4.drop 18).all (f757 10) = true := catAll _ _ 18 1 t757_4_18 u757_4_19
lemma u757_4_17 : (e757_4.drop 17).all (f757 10) = true := catAll _ _ 17 1 t757_4_17 u757_4_18
lemma u757_4_16 : (e757_4.drop 16).all (f757 10) = true := catAll _ _ 16 1 t757_4_16 u757_4_17
lemma u757_4_15 : (e757_4.drop 15).all (f757 10) = true := catAll _ _ 15 1 t757_4_15 u757_4_16
lemma u757_4_14 : (e757_4.drop 14).all (f757 10) = true := catAll _ _ 14 1 t757_4_14 u757_4_15
lemma u757_4_13 : (e757_4.drop 13).all (f757 10) = true := catAll _ _ 13 1 t757_4_13 u757_4_14
lemma u757_4_12 : (e757_4.drop 12).all (f757 10) = true := catAll _ _ 12 1 t757_4_12 u757_4_13
lemma u757_4_11 : (e757_4.drop 11).all (f757 10) = true := catAll _ _ 11 1 t757_4_11 u757_4_12
lemma u757_4_10 : (e757_4.drop 10).all (f757 10) = true := catAll _ _ 10 1 t757_4_10 u757_4_11
lemma u757_4_9 : (e757_4.drop 9).all (f757 10) = true := catAll _ _ 9 1 t757_4_9 u757_4_10
lemma u757_4_8 : (e757_4.drop 8).all (f757 10) = true := catAll _ _ 8 1 t757_4_8 u757_4_9
lemma u757_4_7 : (e757_4.drop 7).all (f757 10) = true := catAll _ _ 7 1 t757_4_7 u757_4_8
lemma u757_4_6 : (e757_4.drop 6).all (f757 10) = true := catAll _ _ 6 1 t757_4_6 u757_4_7
lemma u757_4_5 : (e757_4.drop 5).all (f757 10) = true := catAll _ _ 5 1 t757_4_5 u757_4_6
lemma u757_4_4 : (e757_4.drop 4).all (f757 10) = true := catAll _ _ 4 1 t757_4_4 u757_4_5
lemma u757_4_3 : (e757_4.drop 3).all (f757 10) = true := catAll _ _ 3 1 t757_4_3 u757_4_4
lemma u757_4_2 : (e757_4.drop 2).all (f757 10) = true := catAll _ _ 2 1 t757_4_2 u757_4_3
lemma u757_4_1 : (e757_4.drop 1).all (f757 10) = true := catAll _ _ 1 1 t757_4_1 u757_4_2
lemma u757_4_0 : (e757_4.drop 0).all (f757 10) = true := catAll _ _ 0 1 t757_4_0 u757_4_1
set_option maxRecDepth 100000 in
lemma b757_4 : d757_4.all (f757 11) = true := across d757_4 (by decide +kernel) u757_4_0
abbrev d757_6 := (a757.drop 6).take 2
abbrev e757_6 := d757_6.flatMap (c757 10)
set_option maxRecDepth 100000 in
lemma t757_6_0 : ((e757_6.drop 0).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_6_1 : ((e757_6.drop 1).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_6_2 : ((e757_6.drop 2).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_6_3 : ((e757_6.drop 3).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_6_4 : ((e757_6.drop 4).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_6_5 : ((e757_6.drop 5).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_6_6 : ((e757_6.drop 6).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_6_7 : ((e757_6.drop 7).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_6_8 : ((e757_6.drop 8).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_6_9 : ((e757_6.drop 9).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_6_10 : ((e757_6.drop 10).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_6_11 : ((e757_6.drop 11).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_6_12 : ((e757_6.drop 12).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_6_13 : ((e757_6.drop 13).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_6_14 : ((e757_6.drop 14).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_6_15 : ((e757_6.drop 15).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_6_16 : ((e757_6.drop 16).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_6_17 : ((e757_6.drop 17).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_6_18 : ((e757_6.drop 18).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_6_19 : ((e757_6.drop 19).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_6_20 : ((e757_6.drop 20).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_6_21 : ((e757_6.drop 21).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_6_22 : ((e757_6.drop 22).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_6_23 : ((e757_6.drop 23).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_6_24 : ((e757_6.drop 24).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_6_25 : ((e757_6.drop 25).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_6_26 : ((e757_6.drop 26).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_6_27 : ((e757_6.drop 27).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma u757_6 : (e757_6.drop 28).all (f757 10) = true := by decide +kernel
lemma u757_6_27 : (e757_6.drop 27).all (f757 10) = true := catAll _ _ 27 1 t757_6_27 u757_6
lemma u757_6_26 : (e757_6.drop 26).all (f757 10) = true := catAll _ _ 26 1 t757_6_26 u757_6_27
lemma u757_6_25 : (e757_6.drop 25).all (f757 10) = true := catAll _ _ 25 1 t757_6_25 u757_6_26
lemma u757_6_24 : (e757_6.drop 24).all (f757 10) = true := catAll _ _ 24 1 t757_6_24 u757_6_25
lemma u757_6_23 : (e757_6.drop 23).all (f757 10) = true := catAll _ _ 23 1 t757_6_23 u757_6_24
lemma u757_6_22 : (e757_6.drop 22).all (f757 10) = true := catAll _ _ 22 1 t757_6_22 u757_6_23
lemma u757_6_21 : (e757_6.drop 21).all (f757 10) = true := catAll _ _ 21 1 t757_6_21 u757_6_22
lemma u757_6_20 : (e757_6.drop 20).all (f757 10) = true := catAll _ _ 20 1 t757_6_20 u757_6_21
lemma u757_6_19 : (e757_6.drop 19).all (f757 10) = true := catAll _ _ 19 1 t757_6_19 u757_6_20
lemma u757_6_18 : (e757_6.drop 18).all (f757 10) = true := catAll _ _ 18 1 t757_6_18 u757_6_19
lemma u757_6_17 : (e757_6.drop 17).all (f757 10) = true := catAll _ _ 17 1 t757_6_17 u757_6_18
lemma u757_6_16 : (e757_6.drop 16).all (f757 10) = true := catAll _ _ 16 1 t757_6_16 u757_6_17
lemma u757_6_15 : (e757_6.drop 15).all (f757 10) = true := catAll _ _ 15 1 t757_6_15 u757_6_16
lemma u757_6_14 : (e757_6.drop 14).all (f757 10) = true := catAll _ _ 14 1 t757_6_14 u757_6_15
lemma u757_6_13 : (e757_6.drop 13).all (f757 10) = true := catAll _ _ 13 1 t757_6_13 u757_6_14
lemma u757_6_12 : (e757_6.drop 12).all (f757 10) = true := catAll _ _ 12 1 t757_6_12 u757_6_13
lemma u757_6_11 : (e757_6.drop 11).all (f757 10) = true := catAll _ _ 11 1 t757_6_11 u757_6_12
lemma u757_6_10 : (e757_6.drop 10).all (f757 10) = true := catAll _ _ 10 1 t757_6_10 u757_6_11
lemma u757_6_9 : (e757_6.drop 9).all (f757 10) = true := catAll _ _ 9 1 t757_6_9 u757_6_10
lemma u757_6_8 : (e757_6.drop 8).all (f757 10) = true := catAll _ _ 8 1 t757_6_8 u757_6_9
lemma u757_6_7 : (e757_6.drop 7).all (f757 10) = true := catAll _ _ 7 1 t757_6_7 u757_6_8
lemma u757_6_6 : (e757_6.drop 6).all (f757 10) = true := catAll _ _ 6 1 t757_6_6 u757_6_7
lemma u757_6_5 : (e757_6.drop 5).all (f757 10) = true := catAll _ _ 5 1 t757_6_5 u757_6_6
lemma u757_6_4 : (e757_6.drop 4).all (f757 10) = true := catAll _ _ 4 1 t757_6_4 u757_6_5
lemma u757_6_3 : (e757_6.drop 3).all (f757 10) = true := catAll _ _ 3 1 t757_6_3 u757_6_4
lemma u757_6_2 : (e757_6.drop 2).all (f757 10) = true := catAll _ _ 2 1 t757_6_2 u757_6_3
lemma u757_6_1 : (e757_6.drop 1).all (f757 10) = true := catAll _ _ 1 1 t757_6_1 u757_6_2
lemma u757_6_0 : (e757_6.drop 0).all (f757 10) = true := catAll _ _ 0 1 t757_6_0 u757_6_1
set_option maxRecDepth 100000 in
lemma b757_6 : d757_6.all (f757 11) = true := across d757_6 (by decide +kernel) u757_6_0
abbrev d757_8 := (a757.drop 8).take 2
abbrev e757_8 := d757_8.flatMap (c757 10)
set_option maxRecDepth 100000 in
lemma t757_8_0 : ((e757_8.drop 0).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_8_1 : ((e757_8.drop 1).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_8_2 : ((e757_8.drop 2).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_8_3 : ((e757_8.drop 3).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_8_4 : ((e757_8.drop 4).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_8_5 : ((e757_8.drop 5).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_8_6 : ((e757_8.drop 6).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_8_7 : ((e757_8.drop 7).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_8_8 : ((e757_8.drop 8).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_8_9 : ((e757_8.drop 9).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_8_10 : ((e757_8.drop 10).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_8_11 : ((e757_8.drop 11).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_8_12 : ((e757_8.drop 12).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_8_13 : ((e757_8.drop 13).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_8_14 : ((e757_8.drop 14).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_8_15 : ((e757_8.drop 15).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_8_16 : ((e757_8.drop 16).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_8_17 : ((e757_8.drop 17).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_8_18 : ((e757_8.drop 18).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_8_19 : ((e757_8.drop 19).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_8_20 : ((e757_8.drop 20).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_8_21 : ((e757_8.drop 21).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_8_22 : ((e757_8.drop 22).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_8_23 : ((e757_8.drop 23).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_8_24 : ((e757_8.drop 24).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_8_25 : ((e757_8.drop 25).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_8_26 : ((e757_8.drop 26).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_8_27 : ((e757_8.drop 27).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma u757_8 : (e757_8.drop 28).all (f757 10) = true := by decide +kernel
lemma u757_8_27 : (e757_8.drop 27).all (f757 10) = true := catAll _ _ 27 1 t757_8_27 u757_8
lemma u757_8_26 : (e757_8.drop 26).all (f757 10) = true := catAll _ _ 26 1 t757_8_26 u757_8_27
lemma u757_8_25 : (e757_8.drop 25).all (f757 10) = true := catAll _ _ 25 1 t757_8_25 u757_8_26
lemma u757_8_24 : (e757_8.drop 24).all (f757 10) = true := catAll _ _ 24 1 t757_8_24 u757_8_25
lemma u757_8_23 : (e757_8.drop 23).all (f757 10) = true := catAll _ _ 23 1 t757_8_23 u757_8_24
lemma u757_8_22 : (e757_8.drop 22).all (f757 10) = true := catAll _ _ 22 1 t757_8_22 u757_8_23
lemma u757_8_21 : (e757_8.drop 21).all (f757 10) = true := catAll _ _ 21 1 t757_8_21 u757_8_22
lemma u757_8_20 : (e757_8.drop 20).all (f757 10) = true := catAll _ _ 20 1 t757_8_20 u757_8_21
lemma u757_8_19 : (e757_8.drop 19).all (f757 10) = true := catAll _ _ 19 1 t757_8_19 u757_8_20
lemma u757_8_18 : (e757_8.drop 18).all (f757 10) = true := catAll _ _ 18 1 t757_8_18 u757_8_19
lemma u757_8_17 : (e757_8.drop 17).all (f757 10) = true := catAll _ _ 17 1 t757_8_17 u757_8_18
lemma u757_8_16 : (e757_8.drop 16).all (f757 10) = true := catAll _ _ 16 1 t757_8_16 u757_8_17
lemma u757_8_15 : (e757_8.drop 15).all (f757 10) = true := catAll _ _ 15 1 t757_8_15 u757_8_16
lemma u757_8_14 : (e757_8.drop 14).all (f757 10) = true := catAll _ _ 14 1 t757_8_14 u757_8_15
lemma u757_8_13 : (e757_8.drop 13).all (f757 10) = true := catAll _ _ 13 1 t757_8_13 u757_8_14
lemma u757_8_12 : (e757_8.drop 12).all (f757 10) = true := catAll _ _ 12 1 t757_8_12 u757_8_13
lemma u757_8_11 : (e757_8.drop 11).all (f757 10) = true := catAll _ _ 11 1 t757_8_11 u757_8_12
lemma u757_8_10 : (e757_8.drop 10).all (f757 10) = true := catAll _ _ 10 1 t757_8_10 u757_8_11
lemma u757_8_9 : (e757_8.drop 9).all (f757 10) = true := catAll _ _ 9 1 t757_8_9 u757_8_10
lemma u757_8_8 : (e757_8.drop 8).all (f757 10) = true := catAll _ _ 8 1 t757_8_8 u757_8_9
lemma u757_8_7 : (e757_8.drop 7).all (f757 10) = true := catAll _ _ 7 1 t757_8_7 u757_8_8
lemma u757_8_6 : (e757_8.drop 6).all (f757 10) = true := catAll _ _ 6 1 t757_8_6 u757_8_7
lemma u757_8_5 : (e757_8.drop 5).all (f757 10) = true := catAll _ _ 5 1 t757_8_5 u757_8_6
lemma u757_8_4 : (e757_8.drop 4).all (f757 10) = true := catAll _ _ 4 1 t757_8_4 u757_8_5
lemma u757_8_3 : (e757_8.drop 3).all (f757 10) = true := catAll _ _ 3 1 t757_8_3 u757_8_4
lemma u757_8_2 : (e757_8.drop 2).all (f757 10) = true := catAll _ _ 2 1 t757_8_2 u757_8_3
lemma u757_8_1 : (e757_8.drop 1).all (f757 10) = true := catAll _ _ 1 1 t757_8_1 u757_8_2
lemma u757_8_0 : (e757_8.drop 0).all (f757 10) = true := catAll _ _ 0 1 t757_8_0 u757_8_1
set_option maxRecDepth 100000 in
lemma b757_8 : d757_8.all (f757 11) = true := across d757_8 (by decide +kernel) u757_8_0
abbrev d757_10 := (a757.drop 10).take 2
abbrev e757_10 := d757_10.flatMap (c757 10)
set_option maxRecDepth 100000 in
lemma t757_10_0 : ((e757_10.drop 0).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_10_1 : ((e757_10.drop 1).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_10_2 : ((e757_10.drop 2).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_10_3 : ((e757_10.drop 3).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_10_4 : ((e757_10.drop 4).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_10_5 : ((e757_10.drop 5).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_10_6 : ((e757_10.drop 6).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_10_7 : ((e757_10.drop 7).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_10_8 : ((e757_10.drop 8).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_10_9 : ((e757_10.drop 9).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_10_10 : ((e757_10.drop 10).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_10_11 : ((e757_10.drop 11).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_10_12 : ((e757_10.drop 12).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_10_13 : ((e757_10.drop 13).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_10_14 : ((e757_10.drop 14).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_10_15 : ((e757_10.drop 15).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_10_16 : ((e757_10.drop 16).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_10_17 : ((e757_10.drop 17).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_10_18 : ((e757_10.drop 18).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_10_19 : ((e757_10.drop 19).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_10_20 : ((e757_10.drop 20).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_10_21 : ((e757_10.drop 21).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_10_22 : ((e757_10.drop 22).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_10_23 : ((e757_10.drop 23).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_10_24 : ((e757_10.drop 24).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma u757_10 : (e757_10.drop 25).all (f757 10) = true := by decide +kernel
lemma u757_10_24 : (e757_10.drop 24).all (f757 10) = true := catAll _ _ 24 1 t757_10_24 u757_10
lemma u757_10_23 : (e757_10.drop 23).all (f757 10) = true := catAll _ _ 23 1 t757_10_23 u757_10_24
lemma u757_10_22 : (e757_10.drop 22).all (f757 10) = true := catAll _ _ 22 1 t757_10_22 u757_10_23
lemma u757_10_21 : (e757_10.drop 21).all (f757 10) = true := catAll _ _ 21 1 t757_10_21 u757_10_22
lemma u757_10_20 : (e757_10.drop 20).all (f757 10) = true := catAll _ _ 20 1 t757_10_20 u757_10_21
lemma u757_10_19 : (e757_10.drop 19).all (f757 10) = true := catAll _ _ 19 1 t757_10_19 u757_10_20
lemma u757_10_18 : (e757_10.drop 18).all (f757 10) = true := catAll _ _ 18 1 t757_10_18 u757_10_19
lemma u757_10_17 : (e757_10.drop 17).all (f757 10) = true := catAll _ _ 17 1 t757_10_17 u757_10_18
lemma u757_10_16 : (e757_10.drop 16).all (f757 10) = true := catAll _ _ 16 1 t757_10_16 u757_10_17
lemma u757_10_15 : (e757_10.drop 15).all (f757 10) = true := catAll _ _ 15 1 t757_10_15 u757_10_16
lemma u757_10_14 : (e757_10.drop 14).all (f757 10) = true := catAll _ _ 14 1 t757_10_14 u757_10_15
lemma u757_10_13 : (e757_10.drop 13).all (f757 10) = true := catAll _ _ 13 1 t757_10_13 u757_10_14
lemma u757_10_12 : (e757_10.drop 12).all (f757 10) = true := catAll _ _ 12 1 t757_10_12 u757_10_13
lemma u757_10_11 : (e757_10.drop 11).all (f757 10) = true := catAll _ _ 11 1 t757_10_11 u757_10_12
lemma u757_10_10 : (e757_10.drop 10).all (f757 10) = true := catAll _ _ 10 1 t757_10_10 u757_10_11
lemma u757_10_9 : (e757_10.drop 9).all (f757 10) = true := catAll _ _ 9 1 t757_10_9 u757_10_10
lemma u757_10_8 : (e757_10.drop 8).all (f757 10) = true := catAll _ _ 8 1 t757_10_8 u757_10_9
lemma u757_10_7 : (e757_10.drop 7).all (f757 10) = true := catAll _ _ 7 1 t757_10_7 u757_10_8
lemma u757_10_6 : (e757_10.drop 6).all (f757 10) = true := catAll _ _ 6 1 t757_10_6 u757_10_7
lemma u757_10_5 : (e757_10.drop 5).all (f757 10) = true := catAll _ _ 5 1 t757_10_5 u757_10_6
lemma u757_10_4 : (e757_10.drop 4).all (f757 10) = true := catAll _ _ 4 1 t757_10_4 u757_10_5
lemma u757_10_3 : (e757_10.drop 3).all (f757 10) = true := catAll _ _ 3 1 t757_10_3 u757_10_4
lemma u757_10_2 : (e757_10.drop 2).all (f757 10) = true := catAll _ _ 2 1 t757_10_2 u757_10_3
lemma u757_10_1 : (e757_10.drop 1).all (f757 10) = true := catAll _ _ 1 1 t757_10_1 u757_10_2
lemma u757_10_0 : (e757_10.drop 0).all (f757 10) = true := catAll _ _ 0 1 t757_10_0 u757_10_1
set_option maxRecDepth 100000 in
lemma b757_10 : d757_10.all (f757 11) = true := across d757_10 (by decide +kernel) u757_10_0
abbrev d757_12 := (a757.drop 12).take 2
abbrev e757_12 := d757_12.flatMap (c757 10)
set_option maxRecDepth 100000 in
lemma t757_12_0 : ((e757_12.drop 0).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_12_1 : ((e757_12.drop 1).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_12_2 : ((e757_12.drop 2).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_12_3 : ((e757_12.drop 3).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_12_4 : ((e757_12.drop 4).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_12_5 : ((e757_12.drop 5).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_12_6 : ((e757_12.drop 6).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_12_7 : ((e757_12.drop 7).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_12_8 : ((e757_12.drop 8).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_12_9 : ((e757_12.drop 9).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_12_10 : ((e757_12.drop 10).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_12_11 : ((e757_12.drop 11).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma u757_12 : (e757_12.drop 12).all (f757 10) = true := by decide +kernel
lemma u757_12_11 : (e757_12.drop 11).all (f757 10) = true := catAll _ _ 11 1 t757_12_11 u757_12
lemma u757_12_10 : (e757_12.drop 10).all (f757 10) = true := catAll _ _ 10 1 t757_12_10 u757_12_11
lemma u757_12_9 : (e757_12.drop 9).all (f757 10) = true := catAll _ _ 9 1 t757_12_9 u757_12_10
lemma u757_12_8 : (e757_12.drop 8).all (f757 10) = true := catAll _ _ 8 1 t757_12_8 u757_12_9
lemma u757_12_7 : (e757_12.drop 7).all (f757 10) = true := catAll _ _ 7 1 t757_12_7 u757_12_8
lemma u757_12_6 : (e757_12.drop 6).all (f757 10) = true := catAll _ _ 6 1 t757_12_6 u757_12_7
lemma u757_12_5 : (e757_12.drop 5).all (f757 10) = true := catAll _ _ 5 1 t757_12_5 u757_12_6
lemma u757_12_4 : (e757_12.drop 4).all (f757 10) = true := catAll _ _ 4 1 t757_12_4 u757_12_5
lemma u757_12_3 : (e757_12.drop 3).all (f757 10) = true := catAll _ _ 3 1 t757_12_3 u757_12_4
lemma u757_12_2 : (e757_12.drop 2).all (f757 10) = true := catAll _ _ 2 1 t757_12_2 u757_12_3
lemma u757_12_1 : (e757_12.drop 1).all (f757 10) = true := catAll _ _ 1 1 t757_12_1 u757_12_2
lemma u757_12_0 : (e757_12.drop 0).all (f757 10) = true := catAll _ _ 0 1 t757_12_0 u757_12_1
set_option maxRecDepth 100000 in
lemma b757_12 : d757_12.all (f757 11) = true := across d757_12 (by decide +kernel) u757_12_0
abbrev d757_14 := (a757.drop 14).take 2
abbrev e757_14 := d757_14.flatMap (c757 10)
set_option maxRecDepth 100000 in
lemma t757_14_0 : ((e757_14.drop 0).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_14_1 : ((e757_14.drop 1).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t757_14_2 : ((e757_14.drop 2).take 1).all (f757 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma u757_14 : (e757_14.drop 3).all (f757 10) = true := by decide +kernel
lemma u757_14_2 : (e757_14.drop 2).all (f757 10) = true := catAll _ _ 2 1 t757_14_2 u757_14
lemma u757_14_1 : (e757_14.drop 1).all (f757 10) = true := catAll _ _ 1 1 t757_14_1 u757_14_2
lemma u757_14_0 : (e757_14.drop 0).all (f757 10) = true := catAll _ _ 0 1 t757_14_0 u757_14_1
set_option maxRecDepth 100000 in
lemma b757_14 : d757_14.all (f757 11) = true := across d757_14 (by decide +kernel) u757_14_0
set_option maxRecDepth 100000 in
lemma v757 : (a757.drop 16).all (f757 11) = true := by decide +kernel
lemma v757_14 : (a757.drop 14).all (f757 11) = true := catAll _ _ 14 2 b757_14 v757
lemma v757_12 : (a757.drop 12).all (f757 11) = true := catAll _ _ 12 2 b757_12 v757_14
lemma v757_10 : (a757.drop 10).all (f757 11) = true := catAll _ _ 10 2 b757_10 v757_12
lemma v757_8 : (a757.drop 8).all (f757 11) = true := catAll _ _ 8 2 b757_8 v757_10
lemma v757_6 : (a757.drop 6).all (f757 11) = true := catAll _ _ 6 2 b757_6 v757_8
lemma v757_4 : (a757.drop 4).all (f757 11) = true := catAll _ _ 4 2 b757_4 v757_6
lemma v757_2 : (a757.drop 2).all (f757 11) = true := catAll _ _ 2 2 b757_2 v757_4
lemma v757_0 : (a757.drop 0).all (f757 11) = true := catAll _ _ 0 2 b757_0 v757_2
set_option maxRecDepth 100000 in
lemma checked757 : audit 3727 67628691390 12 [(58902408630,11),(32723560350,11),(67628691328,11),(67628687422,11),(67628437438,11),(66588503998,12),(1056698302,12),(56720834560,8),(30541987868,9),(58902408576,10),(32723560320,10),(58902405174,10),(67628687360,10),(58902187446,10),(65446871100,9),(65447116860,10),(32723558430,10),(32723558400,9),(56720834612,9),(65447116800,9),(58902405120,9),(56720621620,8),(63265550010,11),(50176125870,10)] [] = true := assembleAudit (by decide +kernel) (across r757 (by decide +kernel) (by change (r757.flatMap (c757 11)).all (f757 11) = true; rw [eq757]; exact v757_0))
abbrev r775 := starting 3983 67628691390 12 [(67628691328,11),(67628687422,11),(67628437438,11),(66588503998,12),(1056698302,12),(32723560350,11),(63265550010,11),(58902408630,11),(32723558400,9),(65447116860,10),(58902408576,10),(63265546298,10),(58902405174,10),(58902187446,10),(67628687360,10),(32723560320,10),(32723558430,10),(56720834612,9),(67612438462,10),(50176125870,10),(67628433470,9),(63265312442,9),(63250345658,9),(58888252854,9)] [1935, 2959, 3471, 3727, 3855]
abbrev f775 := testF 67628691390 (packedGuard 24)
abbrev c775 := kidsL 67628691390 (pairsMask 67628691390) (packedGuard 24)
namespace P775
def w0 : W := wire 0x3e 0x3fffffff (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1c0038007 60) 0xe001c0038007) 60) 0xe001c0038007) 60) 0xe001c0038007) (Nat.lor (Nat.shiftLeft 0x41000001 60) 0x1000000000001) 0x0
def w1 : W := wire 0xf80 0xfffffffc0000000 (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe001c0038 60) 0x7000e001c0038) 60) 0x7000e001c0038) 60) 0x7000e001c0038) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0x41001001040) 60) 0x41000000000040) 0x0
def w2 : W := wire 0x3e000 (Nat.lor (Nat.shiftLeft 0x3fffffff 60) 0x0) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7000e001c0 60) 0x38007000e001c0) 60) 0x38007000e001c0) 60) 0x38007000e001c0) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x41 60) 0x40000) 60) 0x1000) 0x0
def w3 : W := wire 0xf80000 (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fff 60) 0xfffffffc0000000) 60) 0x0) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18003000600 60) 0xc0018003000600) 60) 0xc0018003000600) 60) 0xc0018003000600) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x41000 60) 0x1000000000000) 60) 0x0) 0x0
def w4 : W := wire 0x82082082 (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fff 60) 0x3fff8000) 60) 0x7fff) 60) 0x0) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8241048209 60) 0x41208241048209) 60) 0x41208241048209) 60) 0x41208241048209) (Nat.lor (Nat.shiftLeft 0x40000000000 60) 0x40000000000000) 0x0
def w5 : W := wire 0x104104104 (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3fff8000 60) 0x1fffc0000000) 60) 0x0) 60) 0x1fffc0000000) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x11082210442 60) 0x88411082210442) 60) 0x88411082210442) 60) 0x88411082210442) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1040 60) 0x40) 60) 0x1000000000) 0x0
def w6 : W := wire 0x208208208 (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1fffc0000000 60) 0xfffe00000000000) 60) 0x1fffc0000000) 60) 0xfffe00000007fff) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2000400080 60) 0x10002000400080) 60) 0x10002000400080) 60) 0x10002000400080) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40000 60) 0x40000041001) 60) 0x40000000000) 0x0
def w7 : W := wire 0x410410410 (Nat.lor (Nat.shiftLeft 0xfffe0003fff8000 60) 0x0) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa05140a2814 60) 0x5028a05140a2814) 60) 0x5028a05140a2814) 60) 0x5028a05140a2814) (Nat.lor (Nat.shiftLeft 0x40000000000000 60) 0x0) 0x0
def w8 : W := wire 0x820820820 (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fff 60) 0x0) 60) 0x3fff8000) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x144828905120 60) 0xa24144828905120) 60) 0xa24144828905120) 60) 0xa24144828905120) (Nat.lor (Nat.shiftLeft 0x1040000000 60) 0x1000040000000) 0x0
def w9 : W := orW w3 w0
def w10 : W := orW w6 w0
def w11 : W := orW w7 w0
def w12 : W := orW w3 w1
def w13 : W := orW w5 w1
def w14 : W := orW w6 w1
def w15 : W := orW w7 w1
def w16 : W := orW w8 w1
def w17 : W := orW w3 w2
def w18 : W := orW w4 w2
def w19 : W := orW w8 w2
def w20 : W := orW w4 w3
def w21 : W := orW w5 w3
def w22 : W := orW w6 w3
def w23 : W := orW w7 w3
def w24 : W := orW w8 w3
def w25 : W := orW w7 w4
def w26 : W := orW w7 w5
def w27 : W := orW w7 w6
def w28 : W := orW w8 w7
def w29 : W := notW 67628691390 (pairsMask 67628691390) w3
def w30 : W := notW 67628691390 (pairsMask 67628691390) w7
def z0 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x820861 60) 0x860820820820820) 60) 0x820820820820820)
def z1 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x861861 60) 0x861820820820820) 60) 0x820820820820820)
def z2 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x861861 60) 0x821820820820820) 60) 0x820820820820820)
def z3 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x820861 60) 0x820820820820820) 60) 0x820820820820820)
def states : List St := [⟨16252990,z0,[w9,w3,w1,w2,w4,w5,w6,w7,w8]⟩,⟨8726282814,z1,[w10,w1,w2,w3,w4,w5,w7,w8]⟩,⟨17452565566,z1,[w11,w1,w2,w3,w4,w5,w6,w8]⟩,⟨17452565566,z2,[w11,w7,w1,w2,w3,w4,w5,w6,w8]⟩,⟨16256896,z0,[w12,w3,w0,w2,w4,w5,w6,w7,w8]⟩,⟨4363145092,z1,[w13,w0,w2,w3,w4,w6,w7,w8]⟩,⟨8726286216,z1,[w14,w0,w2,w3,w4,w5,w7,w8]⟩,⟨17452568464,z1,[w15,w0,w2,w3,w4,w5,w6,w8]⟩,⟨17452568464,z2,[w15,w7,w0,w2,w3,w4,w5,w6,w8]⟩,⟨34905132960,z1,[w16,w0,w2,w3,w4,w5,w6,w7]⟩,⟨16506880,z0,[w17,w3,w0,w1,w4,w5,w6,w7,w8]⟩,⟨2181816450,z1,[w18,w0,w1,w3,w5,w6,w7,w8]⟩,⟨34905253920,z1,[w19,w0,w1,w3,w4,w5,w6,w7]⟩,⟨2197299330,z0,[w20,w3,w0,w1,w2,w5,w6,w7,w8]⟩,⟨4378345732,z0,[w21,w3,w0,w1,w2,w4,w6,w7,w8]⟩,⟨8740438536,z1,[w22,w0,w1,w2,w4,w5,w7,w8]⟩,⟨8740438536,z0,[w22,w3,w0,w1,w2,w4,w5,w7,w8]⟩,⟨17464624144,z0,[w23,w3,w0,w1,w2,w4,w5,w6,w8]⟩,⟨17464624144,z3,[w23,w3,w7,w0,w1,w2,w4,w5,w6,w8]⟩,⟨34912995360,z0,[w24,w3,w0,w1,w2,w4,w5,w6,w7]⟩,⟨19634136210,z2,[w25,w7,w0,w1,w2,w3,w5,w6,w8]⟩,⟨21815706900,z2,[w26,w7,w0,w1,w2,w3,w4,w6,w8]⟩,⟨26178848280,z2,[w27,w7,w0,w1,w2,w3,w4,w5,w8]⟩,⟨52357696560,z2,[w28,w7,w0,w1,w2,w3,w4,w5,w6]⟩,⟨67612438462,z0,[w29,w0,w1,w2,w4,w5,w6,w7,w8]⟩,⟨50176125870,z2,[w30,w0,w1,w2,w3,w4,w5,w6,w8]⟩]
end P775
abbrev a775 := P775.states
set_option maxRecDepth 100000 in
lemma eq775 : r775.flatMap (c775 11) = a775 := by decide +kernel
abbrev d775_0 := (a775.drop 0).take 2
abbrev e775_0 := d775_0.flatMap (c775 10)
set_option maxRecDepth 100000 in
lemma t775_0_0 : ((e775_0.drop 0).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_0_3 : ((e775_0.drop 3).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_0_6 : ((e775_0.drop 6).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_0_9 : ((e775_0.drop 9).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_0_12 : ((e775_0.drop 12).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_0_15 : ((e775_0.drop 15).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_0_18 : ((e775_0.drop 18).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_0_21 : ((e775_0.drop 21).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_0_24 : ((e775_0.drop 24).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_0_27 : ((e775_0.drop 27).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_0_30 : ((e775_0.drop 30).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_0_33 : ((e775_0.drop 33).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_0_36 : ((e775_0.drop 36).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_0_39 : ((e775_0.drop 39).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma u775_0 : (e775_0.drop 42).all (f775 10) = true := by decide +kernel
lemma u775_0_39 : (e775_0.drop 39).all (f775 10) = true := catAll _ _ 39 3 t775_0_39 u775_0
lemma u775_0_36 : (e775_0.drop 36).all (f775 10) = true := catAll _ _ 36 3 t775_0_36 u775_0_39
lemma u775_0_33 : (e775_0.drop 33).all (f775 10) = true := catAll _ _ 33 3 t775_0_33 u775_0_36
lemma u775_0_30 : (e775_0.drop 30).all (f775 10) = true := catAll _ _ 30 3 t775_0_30 u775_0_33
lemma u775_0_27 : (e775_0.drop 27).all (f775 10) = true := catAll _ _ 27 3 t775_0_27 u775_0_30
lemma u775_0_24 : (e775_0.drop 24).all (f775 10) = true := catAll _ _ 24 3 t775_0_24 u775_0_27
lemma u775_0_21 : (e775_0.drop 21).all (f775 10) = true := catAll _ _ 21 3 t775_0_21 u775_0_24
lemma u775_0_18 : (e775_0.drop 18).all (f775 10) = true := catAll _ _ 18 3 t775_0_18 u775_0_21
lemma u775_0_15 : (e775_0.drop 15).all (f775 10) = true := catAll _ _ 15 3 t775_0_15 u775_0_18
lemma u775_0_12 : (e775_0.drop 12).all (f775 10) = true := catAll _ _ 12 3 t775_0_12 u775_0_15
lemma u775_0_9 : (e775_0.drop 9).all (f775 10) = true := catAll _ _ 9 3 t775_0_9 u775_0_12
lemma u775_0_6 : (e775_0.drop 6).all (f775 10) = true := catAll _ _ 6 3 t775_0_6 u775_0_9
lemma u775_0_3 : (e775_0.drop 3).all (f775 10) = true := catAll _ _ 3 3 t775_0_3 u775_0_6
lemma u775_0_0 : (e775_0.drop 0).all (f775 10) = true := catAll _ _ 0 3 t775_0_0 u775_0_3
set_option maxRecDepth 100000 in
lemma b775_0 : d775_0.all (f775 11) = true := across d775_0 (by decide +kernel) u775_0_0
abbrev d775_2 := (a775.drop 2).take 2
abbrev e775_2 := d775_2.flatMap (c775 10)
set_option maxRecDepth 100000 in
lemma t775_2_0 : ((e775_2.drop 0).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_2_3 : ((e775_2.drop 3).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_2_6 : ((e775_2.drop 6).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_2_9 : ((e775_2.drop 9).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_2_12 : ((e775_2.drop 12).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_2_15 : ((e775_2.drop 15).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_2_18 : ((e775_2.drop 18).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_2_21 : ((e775_2.drop 21).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_2_24 : ((e775_2.drop 24).take 2).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma u775_2 : (e775_2.drop 26).all (f775 10) = true := by decide +kernel
lemma u775_2_24 : (e775_2.drop 24).all (f775 10) = true := catAll _ _ 24 2 t775_2_24 u775_2
lemma u775_2_21 : (e775_2.drop 21).all (f775 10) = true := catAll _ _ 21 3 t775_2_21 u775_2_24
lemma u775_2_18 : (e775_2.drop 18).all (f775 10) = true := catAll _ _ 18 3 t775_2_18 u775_2_21
lemma u775_2_15 : (e775_2.drop 15).all (f775 10) = true := catAll _ _ 15 3 t775_2_15 u775_2_18
lemma u775_2_12 : (e775_2.drop 12).all (f775 10) = true := catAll _ _ 12 3 t775_2_12 u775_2_15
lemma u775_2_9 : (e775_2.drop 9).all (f775 10) = true := catAll _ _ 9 3 t775_2_9 u775_2_12
lemma u775_2_6 : (e775_2.drop 6).all (f775 10) = true := catAll _ _ 6 3 t775_2_6 u775_2_9
lemma u775_2_3 : (e775_2.drop 3).all (f775 10) = true := catAll _ _ 3 3 t775_2_3 u775_2_6
lemma u775_2_0 : (e775_2.drop 0).all (f775 10) = true := catAll _ _ 0 3 t775_2_0 u775_2_3
set_option maxRecDepth 100000 in
lemma b775_2 : d775_2.all (f775 11) = true := across d775_2 (by decide +kernel) u775_2_0
abbrev d775_4 := (a775.drop 4).take 2
abbrev e775_4 := d775_4.flatMap (c775 10)
set_option maxRecDepth 100000 in
lemma t775_4_0 : ((e775_4.drop 0).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_4_3 : ((e775_4.drop 3).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_4_6 : ((e775_4.drop 6).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_4_9 : ((e775_4.drop 9).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_4_12 : ((e775_4.drop 12).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_4_15 : ((e775_4.drop 15).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_4_18 : ((e775_4.drop 18).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_4_21 : ((e775_4.drop 21).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_4_24 : ((e775_4.drop 24).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_4_27 : ((e775_4.drop 27).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_4_30 : ((e775_4.drop 30).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_4_33 : ((e775_4.drop 33).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_4_36 : ((e775_4.drop 36).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_4_39 : ((e775_4.drop 39).take 2).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma u775_4 : (e775_4.drop 41).all (f775 10) = true := by decide +kernel
lemma u775_4_39 : (e775_4.drop 39).all (f775 10) = true := catAll _ _ 39 2 t775_4_39 u775_4
lemma u775_4_36 : (e775_4.drop 36).all (f775 10) = true := catAll _ _ 36 3 t775_4_36 u775_4_39
lemma u775_4_33 : (e775_4.drop 33).all (f775 10) = true := catAll _ _ 33 3 t775_4_33 u775_4_36
lemma u775_4_30 : (e775_4.drop 30).all (f775 10) = true := catAll _ _ 30 3 t775_4_30 u775_4_33
lemma u775_4_27 : (e775_4.drop 27).all (f775 10) = true := catAll _ _ 27 3 t775_4_27 u775_4_30
lemma u775_4_24 : (e775_4.drop 24).all (f775 10) = true := catAll _ _ 24 3 t775_4_24 u775_4_27
lemma u775_4_21 : (e775_4.drop 21).all (f775 10) = true := catAll _ _ 21 3 t775_4_21 u775_4_24
lemma u775_4_18 : (e775_4.drop 18).all (f775 10) = true := catAll _ _ 18 3 t775_4_18 u775_4_21
lemma u775_4_15 : (e775_4.drop 15).all (f775 10) = true := catAll _ _ 15 3 t775_4_15 u775_4_18
lemma u775_4_12 : (e775_4.drop 12).all (f775 10) = true := catAll _ _ 12 3 t775_4_12 u775_4_15
lemma u775_4_9 : (e775_4.drop 9).all (f775 10) = true := catAll _ _ 9 3 t775_4_9 u775_4_12
lemma u775_4_6 : (e775_4.drop 6).all (f775 10) = true := catAll _ _ 6 3 t775_4_6 u775_4_9
lemma u775_4_3 : (e775_4.drop 3).all (f775 10) = true := catAll _ _ 3 3 t775_4_3 u775_4_6
lemma u775_4_0 : (e775_4.drop 0).all (f775 10) = true := catAll _ _ 0 3 t775_4_0 u775_4_3
set_option maxRecDepth 100000 in
lemma b775_4 : d775_4.all (f775 11) = true := across d775_4 (by decide +kernel) u775_4_0
abbrev d775_6 := (a775.drop 6).take 2
abbrev e775_6 := d775_6.flatMap (c775 10)
set_option maxRecDepth 100000 in
lemma t775_6_0 : ((e775_6.drop 0).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_6_3 : ((e775_6.drop 3).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_6_6 : ((e775_6.drop 6).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_6_9 : ((e775_6.drop 9).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_6_12 : ((e775_6.drop 12).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_6_15 : ((e775_6.drop 15).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_6_18 : ((e775_6.drop 18).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma u775_6 : (e775_6.drop 21).all (f775 10) = true := by decide +kernel
lemma u775_6_18 : (e775_6.drop 18).all (f775 10) = true := catAll _ _ 18 3 t775_6_18 u775_6
lemma u775_6_15 : (e775_6.drop 15).all (f775 10) = true := catAll _ _ 15 3 t775_6_15 u775_6_18
lemma u775_6_12 : (e775_6.drop 12).all (f775 10) = true := catAll _ _ 12 3 t775_6_12 u775_6_15
lemma u775_6_9 : (e775_6.drop 9).all (f775 10) = true := catAll _ _ 9 3 t775_6_9 u775_6_12
lemma u775_6_6 : (e775_6.drop 6).all (f775 10) = true := catAll _ _ 6 3 t775_6_6 u775_6_9
lemma u775_6_3 : (e775_6.drop 3).all (f775 10) = true := catAll _ _ 3 3 t775_6_3 u775_6_6
lemma u775_6_0 : (e775_6.drop 0).all (f775 10) = true := catAll _ _ 0 3 t775_6_0 u775_6_3
set_option maxRecDepth 100000 in
lemma b775_6 : d775_6.all (f775 11) = true := across d775_6 (by decide +kernel) u775_6_0
abbrev d775_8 := (a775.drop 8).take 2
abbrev e775_8 := d775_8.flatMap (c775 10)
set_option maxRecDepth 100000 in
lemma t775_8_0 : ((e775_8.drop 0).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_8_3 : ((e775_8.drop 3).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_8_6 : ((e775_8.drop 6).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_8_9 : ((e775_8.drop 9).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_8_12 : ((e775_8.drop 12).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_8_15 : ((e775_8.drop 15).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_8_18 : ((e775_8.drop 18).take 2).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma u775_8 : (e775_8.drop 20).all (f775 10) = true := by decide +kernel
lemma u775_8_18 : (e775_8.drop 18).all (f775 10) = true := catAll _ _ 18 2 t775_8_18 u775_8
lemma u775_8_15 : (e775_8.drop 15).all (f775 10) = true := catAll _ _ 15 3 t775_8_15 u775_8_18
lemma u775_8_12 : (e775_8.drop 12).all (f775 10) = true := catAll _ _ 12 3 t775_8_12 u775_8_15
lemma u775_8_9 : (e775_8.drop 9).all (f775 10) = true := catAll _ _ 9 3 t775_8_9 u775_8_12
lemma u775_8_6 : (e775_8.drop 6).all (f775 10) = true := catAll _ _ 6 3 t775_8_6 u775_8_9
lemma u775_8_3 : (e775_8.drop 3).all (f775 10) = true := catAll _ _ 3 3 t775_8_3 u775_8_6
lemma u775_8_0 : (e775_8.drop 0).all (f775 10) = true := catAll _ _ 0 3 t775_8_0 u775_8_3
set_option maxRecDepth 100000 in
lemma b775_8 : d775_8.all (f775 11) = true := across d775_8 (by decide +kernel) u775_8_0
abbrev d775_10 := (a775.drop 10).take 2
abbrev e775_10 := d775_10.flatMap (c775 10)
set_option maxRecDepth 100000 in
lemma t775_10_0 : ((e775_10.drop 0).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_10_3 : ((e775_10.drop 3).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_10_6 : ((e775_10.drop 6).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_10_9 : ((e775_10.drop 9).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_10_12 : ((e775_10.drop 12).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_10_15 : ((e775_10.drop 15).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_10_18 : ((e775_10.drop 18).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_10_21 : ((e775_10.drop 21).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_10_24 : ((e775_10.drop 24).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_10_27 : ((e775_10.drop 27).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_10_30 : ((e775_10.drop 30).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_10_33 : ((e775_10.drop 33).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_10_36 : ((e775_10.drop 36).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_10_39 : ((e775_10.drop 39).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_10_42 : ((e775_10.drop 42).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_10_45 : ((e775_10.drop 45).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_10_48 : ((e775_10.drop 48).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma u775_10 : (e775_10.drop 51).all (f775 10) = true := by decide +kernel
lemma u775_10_48 : (e775_10.drop 48).all (f775 10) = true := catAll _ _ 48 3 t775_10_48 u775_10
lemma u775_10_45 : (e775_10.drop 45).all (f775 10) = true := catAll _ _ 45 3 t775_10_45 u775_10_48
lemma u775_10_42 : (e775_10.drop 42).all (f775 10) = true := catAll _ _ 42 3 t775_10_42 u775_10_45
lemma u775_10_39 : (e775_10.drop 39).all (f775 10) = true := catAll _ _ 39 3 t775_10_39 u775_10_42
lemma u775_10_36 : (e775_10.drop 36).all (f775 10) = true := catAll _ _ 36 3 t775_10_36 u775_10_39
lemma u775_10_33 : (e775_10.drop 33).all (f775 10) = true := catAll _ _ 33 3 t775_10_33 u775_10_36
lemma u775_10_30 : (e775_10.drop 30).all (f775 10) = true := catAll _ _ 30 3 t775_10_30 u775_10_33
lemma u775_10_27 : (e775_10.drop 27).all (f775 10) = true := catAll _ _ 27 3 t775_10_27 u775_10_30
lemma u775_10_24 : (e775_10.drop 24).all (f775 10) = true := catAll _ _ 24 3 t775_10_24 u775_10_27
lemma u775_10_21 : (e775_10.drop 21).all (f775 10) = true := catAll _ _ 21 3 t775_10_21 u775_10_24
lemma u775_10_18 : (e775_10.drop 18).all (f775 10) = true := catAll _ _ 18 3 t775_10_18 u775_10_21
lemma u775_10_15 : (e775_10.drop 15).all (f775 10) = true := catAll _ _ 15 3 t775_10_15 u775_10_18
lemma u775_10_12 : (e775_10.drop 12).all (f775 10) = true := catAll _ _ 12 3 t775_10_12 u775_10_15
lemma u775_10_9 : (e775_10.drop 9).all (f775 10) = true := catAll _ _ 9 3 t775_10_9 u775_10_12
lemma u775_10_6 : (e775_10.drop 6).all (f775 10) = true := catAll _ _ 6 3 t775_10_6 u775_10_9
lemma u775_10_3 : (e775_10.drop 3).all (f775 10) = true := catAll _ _ 3 3 t775_10_3 u775_10_6
lemma u775_10_0 : (e775_10.drop 0).all (f775 10) = true := catAll _ _ 0 3 t775_10_0 u775_10_3
set_option maxRecDepth 100000 in
lemma b775_10 : d775_10.all (f775 11) = true := across d775_10 (by decide +kernel) u775_10_0
abbrev d775_12 := (a775.drop 12).take 2
abbrev e775_12 := d775_12.flatMap (c775 10)
set_option maxRecDepth 100000 in
lemma t775_12_0 : ((e775_12.drop 0).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_12_3 : ((e775_12.drop 3).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_12_6 : ((e775_12.drop 6).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_12_9 : ((e775_12.drop 9).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_12_12 : ((e775_12.drop 12).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_12_15 : ((e775_12.drop 15).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_12_18 : ((e775_12.drop 18).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_12_21 : ((e775_12.drop 21).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_12_24 : ((e775_12.drop 24).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_12_27 : ((e775_12.drop 27).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_12_30 : ((e775_12.drop 30).take 2).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma u775_12 : (e775_12.drop 32).all (f775 10) = true := by decide +kernel
lemma u775_12_30 : (e775_12.drop 30).all (f775 10) = true := catAll _ _ 30 2 t775_12_30 u775_12
lemma u775_12_27 : (e775_12.drop 27).all (f775 10) = true := catAll _ _ 27 3 t775_12_27 u775_12_30
lemma u775_12_24 : (e775_12.drop 24).all (f775 10) = true := catAll _ _ 24 3 t775_12_24 u775_12_27
lemma u775_12_21 : (e775_12.drop 21).all (f775 10) = true := catAll _ _ 21 3 t775_12_21 u775_12_24
lemma u775_12_18 : (e775_12.drop 18).all (f775 10) = true := catAll _ _ 18 3 t775_12_18 u775_12_21
lemma u775_12_15 : (e775_12.drop 15).all (f775 10) = true := catAll _ _ 15 3 t775_12_15 u775_12_18
lemma u775_12_12 : (e775_12.drop 12).all (f775 10) = true := catAll _ _ 12 3 t775_12_12 u775_12_15
lemma u775_12_9 : (e775_12.drop 9).all (f775 10) = true := catAll _ _ 9 3 t775_12_9 u775_12_12
lemma u775_12_6 : (e775_12.drop 6).all (f775 10) = true := catAll _ _ 6 3 t775_12_6 u775_12_9
lemma u775_12_3 : (e775_12.drop 3).all (f775 10) = true := catAll _ _ 3 3 t775_12_3 u775_12_6
lemma u775_12_0 : (e775_12.drop 0).all (f775 10) = true := catAll _ _ 0 3 t775_12_0 u775_12_3
set_option maxRecDepth 100000 in
lemma b775_12 : d775_12.all (f775 11) = true := across d775_12 (by decide +kernel) u775_12_0
abbrev d775_14 := (a775.drop 14).take 2
abbrev e775_14 := d775_14.flatMap (c775 10)
set_option maxRecDepth 100000 in
lemma t775_14_0 : ((e775_14.drop 0).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_14_3 : ((e775_14.drop 3).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_14_6 : ((e775_14.drop 6).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_14_9 : ((e775_14.drop 9).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_14_12 : ((e775_14.drop 12).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_14_15 : ((e775_14.drop 15).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_14_18 : ((e775_14.drop 18).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_14_21 : ((e775_14.drop 21).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_14_24 : ((e775_14.drop 24).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_14_27 : ((e775_14.drop 27).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma u775_14 : (e775_14.drop 30).all (f775 10) = true := by decide +kernel
lemma u775_14_27 : (e775_14.drop 27).all (f775 10) = true := catAll _ _ 27 3 t775_14_27 u775_14
lemma u775_14_24 : (e775_14.drop 24).all (f775 10) = true := catAll _ _ 24 3 t775_14_24 u775_14_27
lemma u775_14_21 : (e775_14.drop 21).all (f775 10) = true := catAll _ _ 21 3 t775_14_21 u775_14_24
lemma u775_14_18 : (e775_14.drop 18).all (f775 10) = true := catAll _ _ 18 3 t775_14_18 u775_14_21
lemma u775_14_15 : (e775_14.drop 15).all (f775 10) = true := catAll _ _ 15 3 t775_14_15 u775_14_18
lemma u775_14_12 : (e775_14.drop 12).all (f775 10) = true := catAll _ _ 12 3 t775_14_12 u775_14_15
lemma u775_14_9 : (e775_14.drop 9).all (f775 10) = true := catAll _ _ 9 3 t775_14_9 u775_14_12
lemma u775_14_6 : (e775_14.drop 6).all (f775 10) = true := catAll _ _ 6 3 t775_14_6 u775_14_9
lemma u775_14_3 : (e775_14.drop 3).all (f775 10) = true := catAll _ _ 3 3 t775_14_3 u775_14_6
lemma u775_14_0 : (e775_14.drop 0).all (f775 10) = true := catAll _ _ 0 3 t775_14_0 u775_14_3
set_option maxRecDepth 100000 in
lemma b775_14 : d775_14.all (f775 11) = true := across d775_14 (by decide +kernel) u775_14_0
abbrev d775_16 := (a775.drop 16).take 2
abbrev e775_16 := d775_16.flatMap (c775 10)
set_option maxRecDepth 100000 in
lemma t775_16_0 : ((e775_16.drop 0).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_16_3 : ((e775_16.drop 3).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_16_6 : ((e775_16.drop 6).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_16_9 : ((e775_16.drop 9).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_16_12 : ((e775_16.drop 12).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_16_15 : ((e775_16.drop 15).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_16_18 : ((e775_16.drop 18).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_16_21 : ((e775_16.drop 21).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_16_24 : ((e775_16.drop 24).take 2).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma u775_16 : (e775_16.drop 26).all (f775 10) = true := by decide +kernel
lemma u775_16_24 : (e775_16.drop 24).all (f775 10) = true := catAll _ _ 24 2 t775_16_24 u775_16
lemma u775_16_21 : (e775_16.drop 21).all (f775 10) = true := catAll _ _ 21 3 t775_16_21 u775_16_24
lemma u775_16_18 : (e775_16.drop 18).all (f775 10) = true := catAll _ _ 18 3 t775_16_18 u775_16_21
lemma u775_16_15 : (e775_16.drop 15).all (f775 10) = true := catAll _ _ 15 3 t775_16_15 u775_16_18
lemma u775_16_12 : (e775_16.drop 12).all (f775 10) = true := catAll _ _ 12 3 t775_16_12 u775_16_15
lemma u775_16_9 : (e775_16.drop 9).all (f775 10) = true := catAll _ _ 9 3 t775_16_9 u775_16_12
lemma u775_16_6 : (e775_16.drop 6).all (f775 10) = true := catAll _ _ 6 3 t775_16_6 u775_16_9
lemma u775_16_3 : (e775_16.drop 3).all (f775 10) = true := catAll _ _ 3 3 t775_16_3 u775_16_6
lemma u775_16_0 : (e775_16.drop 0).all (f775 10) = true := catAll _ _ 0 3 t775_16_0 u775_16_3
set_option maxRecDepth 100000 in
lemma b775_16 : d775_16.all (f775 11) = true := across d775_16 (by decide +kernel) u775_16_0
abbrev d775_18 := (a775.drop 18).take 2
abbrev e775_18 := d775_18.flatMap (c775 10)
set_option maxRecDepth 100000 in
lemma t775_18_0 : ((e775_18.drop 0).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_18_3 : ((e775_18.drop 3).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_18_6 : ((e775_18.drop 6).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_18_9 : ((e775_18.drop 9).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_18_12 : ((e775_18.drop 12).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_18_15 : ((e775_18.drop 15).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_18_18 : ((e775_18.drop 18).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma u775_18 : (e775_18.drop 21).all (f775 10) = true := by decide +kernel
lemma u775_18_18 : (e775_18.drop 18).all (f775 10) = true := catAll _ _ 18 3 t775_18_18 u775_18
lemma u775_18_15 : (e775_18.drop 15).all (f775 10) = true := catAll _ _ 15 3 t775_18_15 u775_18_18
lemma u775_18_12 : (e775_18.drop 12).all (f775 10) = true := catAll _ _ 12 3 t775_18_12 u775_18_15
lemma u775_18_9 : (e775_18.drop 9).all (f775 10) = true := catAll _ _ 9 3 t775_18_9 u775_18_12
lemma u775_18_6 : (e775_18.drop 6).all (f775 10) = true := catAll _ _ 6 3 t775_18_6 u775_18_9
lemma u775_18_3 : (e775_18.drop 3).all (f775 10) = true := catAll _ _ 3 3 t775_18_3 u775_18_6
lemma u775_18_0 : (e775_18.drop 0).all (f775 10) = true := catAll _ _ 0 3 t775_18_0 u775_18_3
set_option maxRecDepth 100000 in
lemma b775_18 : d775_18.all (f775 11) = true := across d775_18 (by decide +kernel) u775_18_0
abbrev d775_20 := (a775.drop 20).take 2
abbrev e775_20 := d775_20.flatMap (c775 10)
set_option maxRecDepth 100000 in
lemma t775_20_0 : ((e775_20.drop 0).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_20_3 : ((e775_20.drop 3).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_20_6 : ((e775_20.drop 6).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_20_9 : ((e775_20.drop 9).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_20_12 : ((e775_20.drop 12).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_20_15 : ((e775_20.drop 15).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_20_18 : ((e775_20.drop 18).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_20_21 : ((e775_20.drop 21).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_20_24 : ((e775_20.drop 24).take 1).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma u775_20 : (e775_20.drop 25).all (f775 10) = true := by decide +kernel
lemma u775_20_24 : (e775_20.drop 24).all (f775 10) = true := catAll _ _ 24 1 t775_20_24 u775_20
lemma u775_20_21 : (e775_20.drop 21).all (f775 10) = true := catAll _ _ 21 3 t775_20_21 u775_20_24
lemma u775_20_18 : (e775_20.drop 18).all (f775 10) = true := catAll _ _ 18 3 t775_20_18 u775_20_21
lemma u775_20_15 : (e775_20.drop 15).all (f775 10) = true := catAll _ _ 15 3 t775_20_15 u775_20_18
lemma u775_20_12 : (e775_20.drop 12).all (f775 10) = true := catAll _ _ 12 3 t775_20_12 u775_20_15
lemma u775_20_9 : (e775_20.drop 9).all (f775 10) = true := catAll _ _ 9 3 t775_20_9 u775_20_12
lemma u775_20_6 : (e775_20.drop 6).all (f775 10) = true := catAll _ _ 6 3 t775_20_6 u775_20_9
lemma u775_20_3 : (e775_20.drop 3).all (f775 10) = true := catAll _ _ 3 3 t775_20_3 u775_20_6
lemma u775_20_0 : (e775_20.drop 0).all (f775 10) = true := catAll _ _ 0 3 t775_20_0 u775_20_3
set_option maxRecDepth 100000 in
lemma b775_20 : d775_20.all (f775 11) = true := across d775_20 (by decide +kernel) u775_20_0
abbrev d775_22 := (a775.drop 22).take 2
abbrev e775_22 := d775_22.flatMap (c775 10)
set_option maxRecDepth 100000 in
lemma t775_22_0 : ((e775_22.drop 0).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_22_3 : ((e775_22.drop 3).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_22_6 : ((e775_22.drop 6).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_22_9 : ((e775_22.drop 9).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_22_12 : ((e775_22.drop 12).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_22_15 : ((e775_22.drop 15).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_22_18 : ((e775_22.drop 18).take 3).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma t775_22_21 : ((e775_22.drop 21).take 1).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma u775_22 : (e775_22.drop 22).all (f775 10) = true := by decide +kernel
lemma u775_22_21 : (e775_22.drop 21).all (f775 10) = true := catAll _ _ 21 1 t775_22_21 u775_22
lemma u775_22_18 : (e775_22.drop 18).all (f775 10) = true := catAll _ _ 18 3 t775_22_18 u775_22_21
lemma u775_22_15 : (e775_22.drop 15).all (f775 10) = true := catAll _ _ 15 3 t775_22_15 u775_22_18
lemma u775_22_12 : (e775_22.drop 12).all (f775 10) = true := catAll _ _ 12 3 t775_22_12 u775_22_15
lemma u775_22_9 : (e775_22.drop 9).all (f775 10) = true := catAll _ _ 9 3 t775_22_9 u775_22_12
lemma u775_22_6 : (e775_22.drop 6).all (f775 10) = true := catAll _ _ 6 3 t775_22_6 u775_22_9
lemma u775_22_3 : (e775_22.drop 3).all (f775 10) = true := catAll _ _ 3 3 t775_22_3 u775_22_6
lemma u775_22_0 : (e775_22.drop 0).all (f775 10) = true := catAll _ _ 0 3 t775_22_0 u775_22_3
set_option maxRecDepth 100000 in
lemma b775_22 : d775_22.all (f775 11) = true := across d775_22 (by decide +kernel) u775_22_0
abbrev d775_24 := (a775.drop 24).take 2
abbrev e775_24 := d775_24.flatMap (c775 10)
set_option maxRecDepth 100000 in
lemma t775_24_0 : ((e775_24.drop 0).take 1).all (f775 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma u775_24 : (e775_24.drop 1).all (f775 10) = true := by decide +kernel
lemma u775_24_0 : (e775_24.drop 0).all (f775 10) = true := catAll _ _ 0 1 t775_24_0 u775_24
set_option maxRecDepth 100000 in
lemma b775_24 : d775_24.all (f775 11) = true := across d775_24 (by decide +kernel) u775_24_0
set_option maxRecDepth 100000 in
lemma v775 : (a775.drop 26).all (f775 11) = true := by decide +kernel
lemma v775_24 : (a775.drop 24).all (f775 11) = true := catAll _ _ 24 2 b775_24 v775
lemma v775_22 : (a775.drop 22).all (f775 11) = true := catAll _ _ 22 2 b775_22 v775_24
lemma v775_20 : (a775.drop 20).all (f775 11) = true := catAll _ _ 20 2 b775_20 v775_22
lemma v775_18 : (a775.drop 18).all (f775 11) = true := catAll _ _ 18 2 b775_18 v775_20
lemma v775_16 : (a775.drop 16).all (f775 11) = true := catAll _ _ 16 2 b775_16 v775_18
lemma v775_14 : (a775.drop 14).all (f775 11) = true := catAll _ _ 14 2 b775_14 v775_16
lemma v775_12 : (a775.drop 12).all (f775 11) = true := catAll _ _ 12 2 b775_12 v775_14
lemma v775_10 : (a775.drop 10).all (f775 11) = true := catAll _ _ 10 2 b775_10 v775_12
lemma v775_8 : (a775.drop 8).all (f775 11) = true := catAll _ _ 8 2 b775_8 v775_10
lemma v775_6 : (a775.drop 6).all (f775 11) = true := catAll _ _ 6 2 b775_6 v775_8
lemma v775_4 : (a775.drop 4).all (f775 11) = true := catAll _ _ 4 2 b775_4 v775_6
lemma v775_2 : (a775.drop 2).all (f775 11) = true := catAll _ _ 2 2 b775_2 v775_4
lemma v775_0 : (a775.drop 0).all (f775 11) = true := catAll _ _ 0 2 b775_0 v775_2
set_option maxRecDepth 100000 in
lemma checked775 : audit 3983 67628691390 12 [(67628691328,11),(67628687422,11),(67628437438,11),(66588503998,12),(1056698302,12),(32723560350,11),(63265550010,11),(58902408630,11),(32723558400,9),(65447116860,10),(58902408576,10),(63265546298,10),(58902405174,10),(58902187446,10),(67628687360,10),(32723560320,10),(32723558430,10),(56720834612,9),(67612438462,10),(50176125870,10),(67628433470,9),(63265312442,9),(63250345658,9),(58888252854,9)] [1935, 2959, 3471, 3727, 3855] = true := assembleAudit (by decide +kernel) (across r775 (by decide +kernel) (by change (r775.flatMap (c775 11)).all (f775 11) = true; rw [eq775]; exact v775_0))
abbrev r233 := starting 4095 1056698302 11 [(920350134,10),(1040445374,10),(16510910,10),(511305630,10),(1056698240,10),(1056694334,10),(988524218,10),(920350080,9),(920346678,9),(906194358,9),(503441310,9),(14380470,9),(7989150,9),(511305600,9),(988520506,9),(973319866,9),(15445690,9),(852172850,8),(920346624,8),(973316154,8),(374957440,8),(7989120,8),(1056444350,9),(1022611260,9)] [1951, 2975, 3487, 3743, 3871, 3983, 3991, 3995, 3997, 3998]
abbrev f233 := testF 1056698302 (packedGuard 24)
abbrev c233 := kidsL 1056698302 (pairsMask 1056698302) (packedGuard 24)
abbrev a233 := r233.flatMap (c233 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t233a_0 : ((a233.drop 0).take 2).all (f233 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t233a_2 : ((a233.drop 2).take 2).all (f233 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t233a_4 : ((a233.drop 4).take 2).all (f233 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t233a_6 : ((a233.drop 6).take 2).all (f233 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t233a_8 : ((a233.drop 8).take 2).all (f233 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t233a_10 : ((a233.drop 10).take 2).all (f233 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t233a_12 : ((a233.drop 12).take 2).all (f233 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t233a_14 : ((a233.drop 14).take 2).all (f233 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t233a_16 : ((a233.drop 16).take 2).all (f233 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t233a_18 : ((a233.drop 18).take 2).all (f233 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t233a_20 : ((a233.drop 20).take 2).all (f233 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t233a_22 : ((a233.drop 22).take 2).all (f233 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t233a_24 : ((a233.drop 24).take 2).all (f233 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t233a_26 : ((a233.drop 26).take 2).all (f233 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t233a_28 : ((a233.drop 28).take 2).all (f233 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t233a_30 : ((a233.drop 30).take 2).all (f233 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t233a_32 : ((a233.drop 32).take 2).all (f233 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t233a_34 : ((a233.drop 34).take 2).all (f233 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t233a_36 : ((a233.drop 36).take 2).all (f233 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t233a_38 : ((a233.drop 38).take 2).all (f233 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t233a_40 : ((a233.drop 40).take 2).all (f233 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t233a_42 : ((a233.drop 42).take 2).all (f233 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t233a_44 : ((a233.drop 44).take 2).all (f233 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t233a_46 : ((a233.drop 46).take 2).all (f233 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t233a_48 : ((a233.drop 48).take 1).all (f233 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u233a : (a233.drop 49).all (f233 10) = true := by decide +kernel
lemma u233a_48 : (a233.drop 48).all (f233 10) = true := catAll _ _ 48 1 t233a_48 u233a
lemma u233a_46 : (a233.drop 46).all (f233 10) = true := catAll _ _ 46 2 t233a_46 u233a_48
lemma u233a_44 : (a233.drop 44).all (f233 10) = true := catAll _ _ 44 2 t233a_44 u233a_46
lemma u233a_42 : (a233.drop 42).all (f233 10) = true := catAll _ _ 42 2 t233a_42 u233a_44
lemma u233a_40 : (a233.drop 40).all (f233 10) = true := catAll _ _ 40 2 t233a_40 u233a_42
lemma u233a_38 : (a233.drop 38).all (f233 10) = true := catAll _ _ 38 2 t233a_38 u233a_40
lemma u233a_36 : (a233.drop 36).all (f233 10) = true := catAll _ _ 36 2 t233a_36 u233a_38
lemma u233a_34 : (a233.drop 34).all (f233 10) = true := catAll _ _ 34 2 t233a_34 u233a_36
lemma u233a_32 : (a233.drop 32).all (f233 10) = true := catAll _ _ 32 2 t233a_32 u233a_34
lemma u233a_30 : (a233.drop 30).all (f233 10) = true := catAll _ _ 30 2 t233a_30 u233a_32
lemma u233a_28 : (a233.drop 28).all (f233 10) = true := catAll _ _ 28 2 t233a_28 u233a_30
lemma u233a_26 : (a233.drop 26).all (f233 10) = true := catAll _ _ 26 2 t233a_26 u233a_28
lemma u233a_24 : (a233.drop 24).all (f233 10) = true := catAll _ _ 24 2 t233a_24 u233a_26
lemma u233a_22 : (a233.drop 22).all (f233 10) = true := catAll _ _ 22 2 t233a_22 u233a_24
lemma u233a_20 : (a233.drop 20).all (f233 10) = true := catAll _ _ 20 2 t233a_20 u233a_22
lemma u233a_18 : (a233.drop 18).all (f233 10) = true := catAll _ _ 18 2 t233a_18 u233a_20
lemma u233a_16 : (a233.drop 16).all (f233 10) = true := catAll _ _ 16 2 t233a_16 u233a_18
lemma u233a_14 : (a233.drop 14).all (f233 10) = true := catAll _ _ 14 2 t233a_14 u233a_16
lemma u233a_12 : (a233.drop 12).all (f233 10) = true := catAll _ _ 12 2 t233a_12 u233a_14
lemma u233a_10 : (a233.drop 10).all (f233 10) = true := catAll _ _ 10 2 t233a_10 u233a_12
lemma u233a_8 : (a233.drop 8).all (f233 10) = true := catAll _ _ 8 2 t233a_8 u233a_10
lemma u233a_6 : (a233.drop 6).all (f233 10) = true := catAll _ _ 6 2 t233a_6 u233a_8
lemma u233a_4 : (a233.drop 4).all (f233 10) = true := catAll _ _ 4 2 t233a_4 u233a_6
lemma u233a_2 : (a233.drop 2).all (f233 10) = true := catAll _ _ 2 2 t233a_2 u233a_4
lemma u233a_0 : (a233.drop 0).all (f233 10) = true := catAll _ _ 0 2 t233a_0 u233a_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checked233 : audit 4095 1056698302 11 [(920350134,10),(1040445374,10),(16510910,10),(511305630,10),(1056698240,10),(1056694334,10),(988524218,10),(920350080,9),(920346678,9),(906194358,9),(503441310,9),(14380470,9),(7989150,9),(511305600,9),(988520506,9),(973319866,9),(15445690,9),(852172850,8),(920346624,8),(973316154,8),(374957440,8),(7989120,8),(1056444350,9),(1022611260,9)] [1951, 2975, 3487, 3743, 3871, 3983, 3991, 3995, 3997, 3998] = true := assembleAudit (by decide +kernel) (across r233 (by decide +kernel) u233a_0)
abbrev r520 := starting 4095 1005567739 11 [(988524218,10),(732871403,10),(869219571,10),(990101243,10),(15711995,10),(460175067,10),(1005567680,10),(1005563963,10),(971480697,10),(869219520,9),(732871360,9),(973319866,9),(721599211,9),(15445690,9),(13581555,9),(460175040,9),(971477049,9),(15179385,9),(988520506,9),(11451072,8),(178923,8),(237177,8),(835129393,8),(973316154,8)] [1759, 2783, 3295, 3679, 3743, 3791, 3799, 3805, 3806]
abbrev f520 := testF 1005567739 (packedGuard 24)
abbrev c520 := kidsL 1005567739 (pairsMask 1005567739) (packedGuard 24)
abbrev a520 := r520.flatMap (c520 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t520a_0 : ((a520.drop 0).take 2).all (f520 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t520a_2 : ((a520.drop 2).take 2).all (f520 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t520a_4 : ((a520.drop 4).take 2).all (f520 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t520a_6 : ((a520.drop 6).take 2).all (f520 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t520a_8 : ((a520.drop 8).take 2).all (f520 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t520a_10 : ((a520.drop 10).take 2).all (f520 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t520a_12 : ((a520.drop 12).take 2).all (f520 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t520a_14 : ((a520.drop 14).take 2).all (f520 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t520a_16 : ((a520.drop 16).take 2).all (f520 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t520a_18 : ((a520.drop 18).take 2).all (f520 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t520a_20 : ((a520.drop 20).take 2).all (f520 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t520a_22 : ((a520.drop 22).take 2).all (f520 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t520a_24 : ((a520.drop 24).take 2).all (f520 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t520a_26 : ((a520.drop 26).take 2).all (f520 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t520a_28 : ((a520.drop 28).take 2).all (f520 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t520a_30 : ((a520.drop 30).take 2).all (f520 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t520a_32 : ((a520.drop 32).take 2).all (f520 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t520a_34 : ((a520.drop 34).take 2).all (f520 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t520a_36 : ((a520.drop 36).take 2).all (f520 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u520a : (a520.drop 38).all (f520 10) = true := by decide +kernel
lemma u520a_36 : (a520.drop 36).all (f520 10) = true := catAll _ _ 36 2 t520a_36 u520a
lemma u520a_34 : (a520.drop 34).all (f520 10) = true := catAll _ _ 34 2 t520a_34 u520a_36
lemma u520a_32 : (a520.drop 32).all (f520 10) = true := catAll _ _ 32 2 t520a_32 u520a_34
lemma u520a_30 : (a520.drop 30).all (f520 10) = true := catAll _ _ 30 2 t520a_30 u520a_32
lemma u520a_28 : (a520.drop 28).all (f520 10) = true := catAll _ _ 28 2 t520a_28 u520a_30
lemma u520a_26 : (a520.drop 26).all (f520 10) = true := catAll _ _ 26 2 t520a_26 u520a_28
lemma u520a_24 : (a520.drop 24).all (f520 10) = true := catAll _ _ 24 2 t520a_24 u520a_26
lemma u520a_22 : (a520.drop 22).all (f520 10) = true := catAll _ _ 22 2 t520a_22 u520a_24
lemma u520a_20 : (a520.drop 20).all (f520 10) = true := catAll _ _ 20 2 t520a_20 u520a_22
lemma u520a_18 : (a520.drop 18).all (f520 10) = true := catAll _ _ 18 2 t520a_18 u520a_20
lemma u520a_16 : (a520.drop 16).all (f520 10) = true := catAll _ _ 16 2 t520a_16 u520a_18
lemma u520a_14 : (a520.drop 14).all (f520 10) = true := catAll _ _ 14 2 t520a_14 u520a_16
lemma u520a_12 : (a520.drop 12).all (f520 10) = true := catAll _ _ 12 2 t520a_12 u520a_14
lemma u520a_10 : (a520.drop 10).all (f520 10) = true := catAll _ _ 10 2 t520a_10 u520a_12
lemma u520a_8 : (a520.drop 8).all (f520 10) = true := catAll _ _ 8 2 t520a_8 u520a_10
lemma u520a_6 : (a520.drop 6).all (f520 10) = true := catAll _ _ 6 2 t520a_6 u520a_8
lemma u520a_4 : (a520.drop 4).all (f520 10) = true := catAll _ _ 4 2 t520a_4 u520a_6
lemma u520a_2 : (a520.drop 2).all (f520 10) = true := catAll _ _ 2 2 t520a_2 u520a_4
lemma u520a_0 : (a520.drop 0).all (f520 10) = true := catAll _ _ 0 2 t520a_0 u520a_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checked520 : audit 4095 1005567739 11 [(988524218,10),(732871403,10),(869219571,10),(990101243,10),(15711995,10),(460175067,10),(1005567680,10),(1005563963,10),(971480697,10),(869219520,9),(732871360,9),(973319866,9),(721599211,9),(15445690,9),(13581555,9),(460175040,9),(971477049,9),(15179385,9),(988520506,9),(11451072,8),(178923,8),(237177,8),(835129393,8),(973316154,8)] [1759, 2783, 3295, 3679, 3743, 3791, 3799, 3805, 3806] = true := assembleAudit (by decide +kernel) (across r520 (by decide +kernel) u520a_0)
abbrev r410 := starting 2733 62292471482 10 [(62292471424,9),(62277267130,9),(15445690,9),(233016,7),(27924211328,8),(14913080,8),(53700406450,8),(62292467770,9),(60144455224,8),(27924211354,8),(53700406400,7),(62277267072,7),(13315250,7),(15445632,7),(6391296,5),(60129775160,7),(27917395584,6),(241338,7),(14913024,6),(6923904,6),(232960,5),(99840,4),(45108341418,8),(62292233914,7)] []
abbrev f410 := testF 62292471482 (packedGuard 24)
abbrev c410 := kidsL 62292471482 (pairsMask 62292471482) (packedGuard 24)
abbrev a410 := r410.flatMap (c410 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t410a_0 : ((a410.drop 0).take 1).all (f410 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t410a_1 : ((a410.drop 1).take 1).all (f410 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t410a_2 : ((a410.drop 2).take 1).all (f410 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t410a_3 : ((a410.drop 3).take 1).all (f410 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t410a_4 : ((a410.drop 4).take 1).all (f410 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t410a_5 : ((a410.drop 5).take 1).all (f410 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t410a_6 : ((a410.drop 6).take 1).all (f410 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t410a_7 : ((a410.drop 7).take 1).all (f410 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t410a_8 : ((a410.drop 8).take 1).all (f410 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t410a_9 : ((a410.drop 9).take 1).all (f410 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t410a_10 : ((a410.drop 10).take 1).all (f410 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t410a_11 : ((a410.drop 11).take 1).all (f410 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t410a_12 : ((a410.drop 12).take 1).all (f410 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t410a_13 : ((a410.drop 13).take 1).all (f410 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t410a_14 : ((a410.drop 14).take 1).all (f410 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t410a_15 : ((a410.drop 15).take 1).all (f410 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u410a : (a410.drop 16).all (f410 9) = true := by decide +kernel
lemma u410a_15 : (a410.drop 15).all (f410 9) = true := catAll _ _ 15 1 t410a_15 u410a
lemma u410a_14 : (a410.drop 14).all (f410 9) = true := catAll _ _ 14 1 t410a_14 u410a_15
lemma u410a_13 : (a410.drop 13).all (f410 9) = true := catAll _ _ 13 1 t410a_13 u410a_14
lemma u410a_12 : (a410.drop 12).all (f410 9) = true := catAll _ _ 12 1 t410a_12 u410a_13
lemma u410a_11 : (a410.drop 11).all (f410 9) = true := catAll _ _ 11 1 t410a_11 u410a_12
lemma u410a_10 : (a410.drop 10).all (f410 9) = true := catAll _ _ 10 1 t410a_10 u410a_11
lemma u410a_9 : (a410.drop 9).all (f410 9) = true := catAll _ _ 9 1 t410a_9 u410a_10
lemma u410a_8 : (a410.drop 8).all (f410 9) = true := catAll _ _ 8 1 t410a_8 u410a_9
lemma u410a_7 : (a410.drop 7).all (f410 9) = true := catAll _ _ 7 1 t410a_7 u410a_8
lemma u410a_6 : (a410.drop 6).all (f410 9) = true := catAll _ _ 6 1 t410a_6 u410a_7
lemma u410a_5 : (a410.drop 5).all (f410 9) = true := catAll _ _ 5 1 t410a_5 u410a_6
lemma u410a_4 : (a410.drop 4).all (f410 9) = true := catAll _ _ 4 1 t410a_4 u410a_5
lemma u410a_3 : (a410.drop 3).all (f410 9) = true := catAll _ _ 3 1 t410a_3 u410a_4
lemma u410a_2 : (a410.drop 2).all (f410 9) = true := catAll _ _ 2 1 t410a_2 u410a_3
lemma u410a_1 : (a410.drop 1).all (f410 9) = true := catAll _ _ 1 1 t410a_1 u410a_2
lemma u410a_0 : (a410.drop 0).all (f410 9) = true := catAll _ _ 0 1 t410a_0 u410a_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checked410 : audit 2733 62292471482 10 [(62292471424,9),(62277267130,9),(15445690,9),(233016,7),(27924211328,8),(14913080,8),(53700406450,8),(62292467770,9),(60144455224,8),(27924211354,8),(53700406400,7),(62277267072,7),(13315250,7),(15445632,7),(6391296,5),(60129775160,7),(27917395584,6),(241338,7),(14913024,6),(6923904,6),(232960,5),(99840,4),(45108341418,8),(62292233914,7)] [] = true := assembleAudit (by decide +kernel) (across r410 (by decide +kernel) u410a_0)
set_option maxRecDepth 100000 in
theorem s0 : No 4095 852172800 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s1 : No 4095 851968050 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s2 : No 4095 839065650 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s3 : No 4095 13312050 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s4 : No 4095 852172850 7 :=
  fromAudit (cuts := [(852172800,6),(851968050,6),(839065650,6),(13312050,6)]) (others := []) (by decide +kernel) (ball_cons s0 (ball_cons s1 (ball_cons s2 (ball_cons s3 ball_nil)))) ball_nil
set_option maxRecDepth 100000 in
theorem s5 : No 4095 920346624 7 :=
  transported [(23,25),(17,28),(1,4),(13,22),(5,26),(4,20),(1,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s4
set_option maxRecDepth 100000 in
theorem s6 : No 4095 374957440 7 :=
  transported [(22,26),(16,25),(14,19),(10,29),(8,23),(7,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s5
set_option maxRecDepth 100000 in
theorem s7 : No 4095 920350080 8 :=
  fromAudit (cuts := [(374957440,8),(920346624,8)]) (others := []) (by decide +kernel) (ball_cons s6 (ball_cons s5 ball_nil)) ball_nil
set_option maxRecDepth 100000 in
theorem s8 : No 4095 920346678 8 :=
  fromAudit (cuts := [(852172850,8),(920346624,8)]) (others := []) (by decide +kernel) (ball_cons s4 (ball_cons s5 ball_nil)) ball_nil
set_option maxRecDepth 100000 in
theorem s9 : No 4095 920350134 9 :=
  fromAudit (cuts := [(920350080,9),(920346678,9)]) (others := []) (by decide +kernel) (ball_cons s7 (ball_cons s8 ball_nil)) ball_nil
set_option maxRecDepth 100000 in
theorem s10 : No 4095 45097331370 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s11 : No 4095 27917395584 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s12 : No 4095 233016 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s13 : No 4095 53687296050 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s14 : No 4095 62277267130 8 :=
  fromAudit (cuts := [(45097331370,7),(27917395584,6),(233016,6),(53687296050,6)]) (others := []) (by decide +kernel) (ball_cons s10 (ball_cons s11 (ball_cons s12 (ball_cons s13 ball_nil)))) ball_nil
set_option maxRecDepth 100000 in
theorem s15 : No 4095 973319866 8 :=
  transported [(29,35),(28,34),(27,33),(25,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s14
set_option maxRecDepth 100000 in
theorem s16 : No 4095 637692326 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s17 : No 4095 369190294 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s18 : No 4095 906194304 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s19 : No 4095 906190902 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s20 : No 4095 637536678 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s21 : No 4095 369190272 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s22 : No 4095 637689894 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s23 : No 4095 224694 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s24 : No 4095 872631604 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s25 : No 4095 839068850 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s26 : No 4095 905973174 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s27 : No 4095 158118 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s28 : No 4095 637692288 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s29 : No 4095 369188886 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s30 : No 4095 872628276 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s31 : No 4095 216372 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s32 : No 4095 196656 2 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s33 : No 4095 2340 2 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s34 : No 4095 83200 2 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s35 : No 4095 570425378 2 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s36 : No 4095 100688256 3 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s37 : No 4095 369188864 3 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s38 : No 4095 139298 2 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s39 : No 4095 906194358 8 :=
  fromAudit (cuts := [(637692326,7),(369190294,7),(906194304,7),(906190902,7),(637536678,6),(369190272,6),(637689894,6),(839065650,6),(224694,6),(872631604,6),(839068850,6),(905973174,6),(158118,5),(637692288,5),(369188886,5),(872628276,5),(216372,5),(196656,3),(2340,3),(83200,3),(570425378,3),(100688256,4),(369188864,4),(139298,3)]) (others := []) (by decide +kernel) (ball_cons s16 (ball_cons s17 (ball_cons s18 (ball_cons s19 (ball_cons s20 (ball_cons s21 (ball_cons s22 (ball_cons s2 (ball_cons s23 (ball_cons s24 (ball_cons s25 (ball_cons s26 (ball_cons s27 (ball_cons s28 (ball_cons s29 (ball_cons s30 (ball_cons s31 (ball_cons s32 (ball_cons s33 (ball_cons s34 (ball_cons s35 (ball_cons s36 (ball_cons s37 (ball_cons s38 ball_nil)))))))))))))))))))))))) ball_nil
set_option maxRecDepth 100000 in
theorem s40 : No 4095 1040445374 9 :=
  fromAudit (cuts := [(973319866,9),(906194358,9)]) (others := []) (by decide +kernel) (ball_cons s15 (ball_cons s39 ball_nil)) ball_nil
set_option maxRecDepth 100000 in
theorem s41 : No 4095 16510910 9 :=
  transported [(23,20),(22,19),(23,26),(22,25),(21,27),(20,29),(19,28),(14,17),(13,16),(5,8),(4,7),(3,9),(2,11),(1,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s40
set_option maxRecDepth 100000 in
theorem s42 : No 4095 45108338730 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s43 : No 4095 53700403250 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s44 : No 4095 27924209690 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s45 : No 4095 62292467712 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s46 : No 4095 15441978 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s47 : No 4095 62292230202 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s48 : No 4095 62277263418 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s49 : No 4095 60144451640 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s50 : No 4095 62292467770 8 :=
  fromAudit (cuts := [(45108338730,7),(53700403250,7),(27924209690,7),(62292467712,7),(15441978,7),(62292230202,7),(62277263418,7),(60144451640,7)]) (others := []) (by decide +kernel) (ball_cons s42 (ball_cons s43 (ball_cons s44 (ball_cons s45 (ball_cons s46 (ball_cons s47 (ball_cons s48 (ball_cons s49 ball_nil)))))))) ball_nil
set_option maxRecDepth 100000 in
theorem s51 : No 4095 988520506 8 :=
  transported [(29,35),(28,34),(27,33),(25,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s50
set_option maxRecDepth 100000 in
theorem s52 : No 4095 988524218 9 :=
  fromAudit (cuts := [(988520506,9),(973319866,9)]) (others := []) (by decide +kernel) (ball_cons s51 (ball_cons s15 ball_nil)) ball_nil
set_option maxRecDepth 100000 in
theorem s53 : No 4095 511305630 9 :=
  transported [(26,23),(23,20),(22,25),(21,27),(20,29),(19,28),(14,17),(13,16),(8,5),(5,2),(4,7),(3,9),(2,11),(1,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s52
set_option maxRecDepth 100000 in
theorem s54 : No 4095 511305600 8 :=
  transported [(28,27),(27,26),(28,19),(27,21),(26,23),(25,22),(23,20),(22,31),(21,33),(20,35),(19,34),(14,17),(13,16),(1,3),(3,5),(1,4),(5,10),(4,9),(3,8),(1,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s50
set_option maxRecDepth 100000 in
theorem s55 : No 4095 1056698240 9 :=
  fromAudit (cuts := [(920350080,9),(511305600,9)]) (others := []) (by decide +kernel) (ball_cons s7 (ball_cons s54 ball_nil)) ball_nil
set_option maxRecDepth 100000 in
theorem s56 : No 4095 1056694334 9 :=
  fromAudit (cuts := [(988520506,9),(920346678,9)]) (others := []) (by decide +kernel) (ball_cons s51 (ball_cons s8 ball_nil)) ball_nil
set_option maxRecDepth 100000 in
theorem s57 : No 4095 234939278 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s58 : No 4095 503439390 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s59 : No 4095 436315776 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s60 : No 4095 116508 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s61 : No 4095 503441310 8 :=
  fromAudit (cuts := [(369190294,7),(234939278,7),(503439390,7),(436315776,6),(116508,6)]) (others := []) (by decide +kernel) (ball_cons s17 (ball_cons s57 (ball_cons s58 (ball_cons s59 (ball_cons s60 ball_nil))))) ball_nil
set_option maxRecDepth 100000 in
theorem s62 : No 4095 14380470 8 :=
  transported [(23,20),(22,19),(23,26),(22,25),(20,29),(19,28),(14,17),(13,16),(5,8),(4,7),(2,11),(1,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s39
set_option maxRecDepth 100000 in
theorem s63 : No 4095 7989150 8 :=
  transported [(22,21),(21,20),(22,19),(22,31),(21,33),(20,35),(19,34),(14,17),(13,16),(8,5),(5,2),(4,7),(3,9),(2,11),(1,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s14
set_option maxRecDepth 100000 in
theorem s64 : No 4095 15445690 8 :=
  transported [(23,22),(23,21),(22,19),(23,26),(22,25),(21,27),(19,28),(14,17),(13,16),(2,11),(2,8),(4,7),(3,9),(2,5),(1,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s61
set_option maxRecDepth 100000 in
theorem s65 : No 4095 973316154 7 :=
  transported [(16,27),(14,15),(14,5),(14,3),(17,29),(16,26),(15,28),(14,1),(13,25),(5,23),(4,20),(3,22),(1,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s5
set_option maxRecDepth 100000 in
theorem s66 : No 4095 7989120 7 :=
  transported [(21,15),(21,9),(21,25),(15,28),(13,22),(10,14),(9,26),(7,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s6
set_option maxRecDepth 100000 in
theorem s67 : No 4095 886050100 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s68 : No 4095 1022365500 7 :=
  fromAudit (cuts := [(886050100,7)]) (others := []) (by decide +kernel) (ball_cons s67 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s69 : No 4095 1056444350 8 :=
  fromAudit (cuts := [(1022365500,8)]) (others := []) (by decide +kernel) (ball_cons s68 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s70 : No 4095 886263040 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s71 : No 4095 1022611200 7 :=
  fromAudit (cuts := [(886263040,7)]) (others := []) (by decide +kernel) (ball_cons s70 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s72 : No 4095 1022611260 8 :=
  fromAudit (cuts := [(1022611200,8)]) (others := []) (by decide +kernel) (ball_cons s71 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s73 : No 1951 839065650 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s74 : No 1951 852172850 7 :=
  fromAudit (cuts := [(839065650,7)]) (others := []) (by decide +kernel) (ball_cons s73 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s75 : No 1951 852176050 8 :=
  fromAudit (cuts := [(852172850,8)]) (others := []) (by decide +kernel) (ball_cons s74 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s76 : No 1951 988524218 9 :=
  fromAudit (cuts := [(852176050,9)]) (others := []) (by decide +kernel) (ball_cons s75 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s77 : No 1951 920350134 9 :=
  fromAudit (cuts := [(852176050,9)]) (others := []) (by decide +kernel) (ball_cons s75 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s78 : No 3743 886259764 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s79 : No 3743 1022607420 8 :=
  fromAudit (cuts := [(886259764,8)]) (others := []) (by decide +kernel) (ball_cons s78 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s80 : No 3743 1056694334 9 :=
  fromAudit (cuts := [(1022607420,9)]) (others := []) (by decide +kernel) (ball_cons s79 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s81 : No 1951 1056698240 9 :=
  transported [(23,26),(22,25),(21,27),(20,29),(19,28),(14,17),(13,16),(2,5),(1,4),(5,11),(4,10),(3,9),(2,8),(1,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s80
set_option maxRecDepth 100000 in
theorem s82 : No 1951 16510910 9 :=
  weaken (by decide +kernel) (by decide) s41
set_option maxRecDepth 100000 in
theorem s83 : No 1951 988520506 8 :=
  fromAudit (cuts := [(852172850,8)]) (others := []) (by decide +kernel) (ball_cons s74 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s84 : No 1951 1056694334 9 :=
  fromAudit (cuts := [(988520506,9)]) (others := []) (by decide +kernel) (ball_cons s83 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s85 : No 1951 637692326 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s86 : No 1951 771943342 8 :=
  fromAudit (cuts := [(637692326,8)]) (others := []) (by decide +kernel) (ball_cons s85 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s87 : No 3983 30072225792 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s88 : No 3983 23628177408 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s89 : No 3983 23622410240 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s90 : No 3983 30072111104 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s91 : No 3983 27924103168 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s92 : No 3983 27917393920 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s93 : No 3983 32220241920 8 :=
  fromAudit (cuts := [(30072225792,7),(23628177408,7),(23622410240,5),(30072111104,5),(27924103168,5),(27917393920,5)]) (others := []) (by decide +kernel) (ball_cons s87 (ball_cons s88 (ball_cons s89 (ball_cons s90 (ball_cons s91 (ball_cons s92 ball_nil)))))) ball_nil
set_option maxRecDepth 100000 in
theorem s94 : No 1932 40812306432 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s95 : No 1932 47256354816 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s96 : No 1932 45108338688 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s97 : No 1932 49404182528 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s98 : No 1932 38664142848 3 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s99 : No 1932 45108166656 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s100 : No 1932 38664290304 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s101 : No 1932 47256174592 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s102 : No 1932 40812150784 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s103 : No 1932 36516134912 3 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s104 : No 1932 36516274176 3 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s105 : No 1932 10117120 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s106 : No 1932 9052160 3 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s107 : No 1932 49404370944 8 :=
  fromAudit (cuts := [(40812306432,7),(47256354816,6),(45108338688,6),(49404182528,6),(38664142848,4),(45108166656,5),(38664290304,5),(47256174592,5),(40812150784,5),(36516134912,4),(36516274176,4),(10117120,5),(9052160,4)]) (others := []) (by decide +kernel) (ball_cons s94 (ball_cons s95 (ball_cons s96 (ball_cons s97 (ball_cons s98 (ball_cons s99 (ball_cons s100 (ball_cons s101 (ball_cons s102 (ball_cons s103 (ball_cons s104 (ball_cons s105 (ball_cons s106 ball_nil))))))))))))) ball_nil
set_option maxRecDepth 100000 in
theorem s108 : No 1932 66588499968 9 :=
  fromAudit (cuts := [(49404370944,9)]) (others := []) (by decide +kernel) (ball_cons s107 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s109 : No 3983 66588499968 9 :=
  fromAudit (cuts := [(32220241920,9)]) (others := [1932]) (by decide +kernel) (ball_cons s93 ball_nil) (ball_cons s108 ball_nil)
set_option maxRecDepth 100000 in
theorem s110 : No 3983 66588503936 10 :=
  fromAudit (cuts := [(66588499968,10)]) (others := []) (by decide +kernel) (ball_cons s109 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s111 : No 3983 66588503998 11 :=
  fromAudit (cuts := [(66588503936,11)]) (others := []) (by decide +kernel) (ball_cons s110 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s112 : No 3983 1056698302 11 :=
  transported [(29,35),(28,34),(27,33),(26,32),(25,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s111
set_option maxRecDepth 100000 in
theorem s113 : No 1935 1056698302 11 :=
  weaken (by decide +kernel) (by decide) s112
set_option maxRecDepth 100000 in
theorem s114 : No 3991 1056698302 11 :=
  transported [(23,26),(22,25),(21,27),(20,29),(19,28),(14,17),(13,16),(5,8),(4,7),(3,9),(2,11),(1,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s112
set_option maxRecDepth 100000 in
theorem s115 : No 1943 1056698302 11 :=
  weaken (by decide +kernel) (by decide) s114
set_option maxRecDepth 100000 in
theorem s116 : No 3805 12848241 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s117 : No 3805 869010675 8 :=
  fromAudit (cuts := [(12848241,7)]) (others := []) (by decide +kernel) (ball_cons s116 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s118 : No 3805 14945913 7 :=
  fromAudit (cuts := [(12848241,7)]) (others := []) (by decide +kernel) (ball_cons s116 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s119 : No 3805 1005326075 9 :=
  fromAudit (cuts := [(869010675,9),(14945913,8)]) (others := []) (by decide +kernel) (ball_cons s117 (ball_cons s118 ball_nil)) ball_nil
set_option maxRecDepth 100000 in
theorem s120 : No 3806 1005326075 9 :=
  transported [(23,24),(22,25),(21,27),(19,28),(18,29),(5,6),(4,7),(3,9),(1,10),(0,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s119
set_option maxRecDepth 100000 in
theorem s121 : No 3998 1056444350 9 :=
  transported [(24,26),(18,20),(6,8),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s120
set_option maxRecDepth 100000 in
theorem s122 : No 3998 16510910 9 :=
  weaken (by decide +kernel) (by decide) s41
set_option maxRecDepth 100000 in
theorem s123 : No 3743 511303680 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s124 : No 3743 477216796 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s125 : No 3743 374956054 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s126 : No 3743 511303710 8 :=
  fromAudit (cuts := [(511303680,8),(477216796,7),(374956054,7)]) (others := []) (by decide +kernel) (ball_cons s123 (ball_cons s124 (ball_cons s125 ball_nil))) ball_nil
set_option maxRecDepth 100000 in
theorem s127 : No 3998 511303710 8 :=
  transported [(21,25),(15,28),(13,22),(4,14),(3,26),(1,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s126
set_option maxRecDepth 100000 in
theorem s128 : No 3998 511305630 9 :=
  fromAudit (cuts := [(511303710,9)]) (others := []) (by decide +kernel) (ball_cons s127 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s129 : No 3998 839065650 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s130 : No 3998 973316154 7 :=
  fromAudit (cuts := [(839065650,7)]) (others := []) (by decide +kernel) (ball_cons s129 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s131 : No 3998 988520506 8 :=
  fromAudit (cuts := [(973316154,8)]) (others := []) (by decide +kernel) (ball_cons s130 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s132 : No 3998 988524218 9 :=
  fromAudit (cuts := [(988520506,9)]) (others := []) (by decide +kernel) (ball_cons s131 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s133 : No 3998 906190902 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s134 : No 3998 920346678 8 :=
  fromAudit (cuts := [(906190902,8)]) (others := []) (by decide +kernel) (ball_cons s133 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s135 : No 3998 920350134 9 :=
  fromAudit (cuts := [(920346678,9)]) (others := []) (by decide +kernel) (ball_cons s134 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s136 : No 3998 704815146 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s137 : No 3998 771940398 7 :=
  fromAudit (cuts := [(704815146,7)]) (others := []) (by decide +kernel) (ball_cons s136 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s138 : No 1950 805503024 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s139 : No 1950 570564642 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s140 : No 1950 839065650 7 :=
  fromAudit (cuts := [(805503024,5),(570564642,5)]) (others := []) (by decide +kernel) (ball_cons s138 (ball_cons s139 ball_nil)) ball_nil
set_option maxRecDepth 100000 in
theorem s141 : No 1950 852172850 8 :=
  fromAudit (cuts := [(839065650,8)]) (others := []) (by decide +kernel) (ball_cons s140 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s142 : No 1950 852176050 9 :=
  fromAudit (cuts := [(852172850,9)]) (others := []) (by decide +kernel) (ball_cons s141 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s143 : No 1950 988524218 10 :=
  fromAudit (cuts := [(852176050,10)]) (others := []) (by decide +kernel) (ball_cons s142 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s144 : No 1950 1056698302 11 :=
  fromAudit (cuts := [(988524218,11)]) (others := []) (by decide +kernel) (ball_cons s143 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s145 : No 3871 920350134 9 :=
  weaken (by decide +kernel) (by decide) s9
set_option maxRecDepth 100000 in
theorem s146 : No 3871 511305630 9 :=
  weaken (by decide +kernel) (by decide) s53
set_option maxRecDepth 100000 in
theorem s147 : No 3871 851968050 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s148 : No 3871 920128950 8 :=
  fromAudit (cuts := [(851968050,7)]) (others := []) (by decide +kernel) (ball_cons s147 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s149 : No 3871 1056444350 9 :=
  fromAudit (cuts := [(920128950,9)]) (others := []) (by decide +kernel) (ball_cons s148 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s150 : No 3871 852172800 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s151 : No 3871 852176000 7 :=
  fromAudit (cuts := [(852172800,7)]) (others := []) (by decide +kernel) (ball_cons s150 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s152 : No 3871 3728256 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s153 : No 3871 238609280 7 :=
  fromAudit (cuts := [(3728256,7)]) (others := []) (by decide +kernel) (ball_cons s152 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s154 : No 3871 704815146 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s155 : No 3871 704817834 7 :=
  fromAudit (cuts := [(704815146,7)]) (others := []) (by decide +kernel) (ball_cons s154 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s156 : No 3871 174762 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s157 : No 3871 15445690 8 :=
  fromAudit (cuts := [(174762,7)]) (others := []) (by decide +kernel) (ball_cons s156 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s158 : No 3799 852172800 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s159 : No 3799 596520960 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s160 : No 3799 323825664 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s161 : No 3799 869216256 7 :=
  fromAudit (cuts := [(852172800,7),(596520960,5),(323825664,5)]) (others := []) (by decide +kernel) (ball_cons s158 (ball_cons s159 (ball_cons s160 ball_nil))) ball_nil
set_option maxRecDepth 100000 in
theorem s162 : No 3871 715825194 7 :=
  transported [(28,27),(27,16),(16,22),(16,21),(21,25),(22,15),(21,13),(16,5),(15,29),(16,3),(15,17),(13,23),(3,1),(5,24),(3,12),(1,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s161
set_option maxRecDepth 100000 in
theorem s163 : No 3871 783999022 8 :=
  fromAudit (cuts := [(715825194,8)]) (others := []) (by decide +kernel) (ball_cons s162 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s164 : No 2959 340869120 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s165 : No 2959 374956032 7 :=
  fromAudit (cuts := [(340869120,5)]) (others := []) (by decide +kernel) (ball_cons s164 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s166 : No 3863 852172800 7 :=
  transported [(20,29),(20,26),(22,25),(20,23),(19,28),(14,17),(13,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s165
set_option maxRecDepth 100000 in
theorem s167 : No 3863 852176000 8 :=
  fromAudit (cuts := [(852172800,8)]) (others := []) (by decide +kernel) (ball_cons s166 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s168 : No 3863 852176050 9 :=
  fromAudit (cuts := [(852176000,9)]) (others := []) (by decide +kernel) (ball_cons s167 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s169 : No 3863 988524218 10 :=
  fromAudit (cuts := [(852176050,10)]) (others := []) (by decide +kernel) (ball_cons s168 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s170 : No 3863 1056698302 11 :=
  fromAudit (cuts := [(988524218,11)]) (others := []) (by decide +kernel) (ball_cons s169 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s171 : No 3871 1056698302 11 :=
  fromAudit (cuts := [(920350134,10),(511305630,10),(1056444350,10),(852176000,8),(238609280,8),(704817834,8),(15445690,9),(783999022,9)]) (others := [3863]) (by decide +kernel) (ball_cons s145 (ball_cons s146 (ball_cons s149 (ball_cons s151 (ball_cons s153 (ball_cons s155 (ball_cons s157 (ball_cons s163 ball_nil)))))))) (ball_cons s170 ball_nil)
set_option maxRecDepth 100000 in
theorem s172 : No 2975 1056698302 11 :=
  transported [(23,26),(22,25),(21,27),(20,29),(19,28),(14,17),(13,16),(5,8),(4,7),(3,9),(2,11),(1,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s171
set_option maxRecDepth 100000 in
theorem s173 : No 2974 1056698302 11 :=
  weaken (by decide +kernel) (by decide) s172
set_option maxRecDepth 100000 in
theorem s174 : No 3487 443131520 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s175 : No 3487 988524160 8 :=
  fromAudit (cuts := [(443131520,8)]) (others := []) (by decide +kernel) (ball_cons s174 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s176 : No 3487 988524218 9 :=
  fromAudit (cuts := [(988524160,9)]) (others := []) (by decide +kernel) (ball_cons s175 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s177 : No 3487 1022365500 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s178 : No 3487 988286650 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s179 : No 3487 783813550 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s180 : No 3487 511182750 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s181 : No 3487 1040191422 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s182 : No 3487 16256958 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s183 : No 3487 1056444288 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s184 : No 3487 1056440382 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s185 : No 3487 1056444350 9 :=
  fromAudit (cuts := [(1022365500,8),(988286650,8),(783813550,8),(511182750,8),(1040191422,8),(16256958,8),(1056444288,8),(1056440382,8)]) (others := []) (by decide +kernel) (ball_cons s177 (ball_cons s178 (ball_cons s179 (ball_cons s180 (ball_cons s181 (ball_cons s182 (ball_cons s183 (ball_cons s184 ball_nil)))))))) ball_nil
set_option maxRecDepth 100000 in
theorem s186 : No 3983 40812308864 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s187 : No 3983 49404373888 8 :=
  fromAudit (cuts := [(40812308864,8)]) (others := []) (by decide +kernel) (ball_cons s186 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s188 : No 3487 771943342 8 :=
  transported [(29,15),(27,33),(26,9),(25,21),(21,3),(15,35),(5,23),(11,14),(9,32),(2,20),(5,13),(3,31),(2,7),(1,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s187
set_option maxRecDepth 100000 in
theorem s189 : No 3487 784001920 8 :=
  transported [(5,23),(3,21),(2,20),(1,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s188
set_option maxRecDepth 100000 in
theorem s190 : No 3487 436315776 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s191 : No 3487 503441310 8 :=
  fromAudit (cuts := [(436315776,7)]) (others := []) (by decide +kernel) (ball_cons s190 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s192 : No 3487 15978300 8 :=
  transported [(23,22),(23,21),(22,20),(23,26),(22,25),(21,27),(20,29),(14,17),(13,16),(1,10),(5,8),(1,7),(3,9),(2,11),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s188
set_option maxRecDepth 100000 in
theorem s193 : No 3487 1022607420 8 :=
  transported [(11,29),(10,28),(9,27),(8,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s192
set_option maxRecDepth 100000 in
theorem s194 : No 3487 1056698302 11 :=
  fromAudit (cuts := [(988524218,10),(1056444350,10),(443131520,8),(784001920,9),(771943342,9),(503441310,9),(15978300,9),(1022607420,9)]) (others := []) (by decide +kernel) (ball_cons s176 (ball_cons s185 (ball_cons s174 (ball_cons s189 (ball_cons s188 (ball_cons s191 (ball_cons s192 (ball_cons s193 ball_nil)))))))) ball_nil
set_option maxRecDepth 100000 in
theorem s195 : No 3486 1056698302 11 :=
  weaken (by decide +kernel) (by decide) s194
set_option maxRecDepth 100000 in
theorem s196 : No 3742 872628276 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s197 : No 3742 886259764 8 :=
  fromAudit (cuts := [(872628276,8)]) (others := []) (by decide +kernel) (ball_cons s196 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s198 : No 3742 886263092 9 :=
  fromAudit (cuts := [(886259764,9)]) (others := []) (by decide +kernel) (ball_cons s197 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s199 : No 3742 1022611260 10 :=
  fromAudit (cuts := [(886263092,10)]) (others := []) (by decide +kernel) (ball_cons s198 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s200 : No 3742 1056698302 11 :=
  fromAudit (cuts := [(1022611260,11)]) (others := []) (by decide +kernel) (ball_cons s199 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s201 : No 3998 1056698302 11 :=
  fromAudit (cuts := [(1056444350,10),(16510910,10),(511305630,10),(988524218,10),(920350134,10),(771940398,8)]) (others := [1950,2974,3486,3742]) (by decide +kernel) (ball_cons s121 (ball_cons s122 (ball_cons s128 (ball_cons s132 (ball_cons s135 (ball_cons s137 ball_nil)))))) (ball_cons s144 (ball_cons s173 (ball_cons s195 (ball_cons s200 ball_nil))))
set_option maxRecDepth 100000 in
theorem s202 : No 3997 1056698302 11 :=
  transported [(23,26),(22,25),(21,27),(20,29),(19,28),(14,17),(13,16),(5,8),(4,7),(3,9),(2,11),(1,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s201
set_option maxRecDepth 100000 in
theorem s203 : No 1949 1056698302 11 :=
  weaken (by decide +kernel) (by decide) s202
set_option maxRecDepth 100000 in
theorem s204 : No 1951 1056698302 11 :=
  fromAudit (cuts := [(988524218,10),(920350134,10),(1056698240,10),(16510910,10),(1056694334,10),(771943342,9)]) (others := [1935,1943,1949,1950]) (by decide +kernel) (ball_cons s76 (ball_cons s77 (ball_cons s81 (ball_cons s82 (ball_cons s84 (ball_cons s86 ball_nil)))))) (ball_cons s113 (ball_cons s115 (ball_cons s203 (ball_cons s144 ball_nil))))
set_option maxRecDepth 100000 in
theorem s205 : No 3743 1056698302 11 :=
  transported [(23,26),(22,25),(21,27),(20,29),(19,28),(14,17),(13,16),(5,8),(4,7),(3,9),(2,11),(1,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s204
set_option maxRecDepth 100000 in
theorem s206 : No 3799 596379840 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s207 : No 3799 851971200 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s208 : No 3799 834931776 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s209 : No 3799 869010624 7 :=
  fromAudit (cuts := [(596379840,7),(851971200,5),(834931776,5)]) (others := []) (by decide +kernel) (ball_cons s206 (ball_cons s207 (ball_cons s208 ball_nil))) ball_nil
set_option maxRecDepth 100000 in
theorem s210 : No 3799 13048896 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s211 : No 3799 13581504 7 :=
  fromAudit (cuts := [(13048896,7)]) (others := []) (by decide +kernel) (ball_cons s210 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s212 : No 3799 852176000 7 :=
  fromAudit (cuts := [(852172800,7)]) (others := []) (by decide +kernel) (ball_cons s158 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s213 : No 3799 835129344 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s214 : No 3799 835132480 7 :=
  fromAudit (cuts := [(835129344,7)]) (others := []) (by decide +kernel) (ball_cons s213 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s215 : No 3799 596523200 7 :=
  fromAudit (cuts := [(596379840,7)]) (others := []) (by decide +kernel) (ball_cons s206 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s216 : No 3799 323749056 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s217 : No 3799 323826880 7 :=
  fromAudit (cuts := [(323749056,7)]) (others := []) (by decide +kernel) (ball_cons s216 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s218 : No 3799 869219520 9 :=
  fromAudit (cuts := [(869216256,8),(869010624,8),(13581504,8),(852176000,8),(835132480,8),(596523200,8),(323826880,8)]) (others := []) (by decide +kernel) (ball_cons s161 (ball_cons s209 (ball_cons s211 (ball_cons s212 (ball_cons s214 (ball_cons s215 (ball_cons s217 ball_nil))))))) ball_nil
set_option maxRecDepth 100000 in
theorem s219 : No 3995 503441310 9 :=
  transported [(27,12),(13,26),(16,15),(13,14),(14,9),(15,8),(17,4),(16,23),(15,18),(14,19),(13,22),(12,3),(4,2),(3,29),(9,24),(8,25),(2,28),(3,1),(4,11),(3,6),(2,7),(1,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s218
set_option maxRecDepth 100000 in
theorem s220 : No 3995 1006878780 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s221 : No 3995 1006882620 8 :=
  fromAudit (cuts := [(1006878780,8)]) (others := []) (by decide +kernel) (ball_cons s220 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s222 : No 3995 436315776 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s223 : No 3995 973319808 7 :=
  fromAudit (cuts := [(436315776,7)]) (others := []) (by decide +kernel) (ball_cons s222 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s224 : No 3995 973319866 8 :=
  fromAudit (cuts := [(973319808,8)]) (others := []) (by decide +kernel) (ball_cons s223 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s225 : No 3995 369190272 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s226 : No 3995 906194304 7 :=
  fromAudit (cuts := [(369190272,7)]) (others := []) (by decide +kernel) (ball_cons s225 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s227 : No 3995 906194358 8 :=
  fromAudit (cuts := [(906194304,8)]) (others := []) (by decide +kernel) (ball_cons s226 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s228 : No 3995 191406 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s229 : No 3995 771943342 8 :=
  fromAudit (cuts := [(191406,8)]) (others := []) (by decide +kernel) (ball_cons s228 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s230 : No 3995 1040441406 8 :=
  fromAudit (cuts := [(1006878780,8)]) (others := []) (by decide +kernel) (ball_cons s220 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s231 : No 3995 1040445374 10 :=
  fromAudit (cuts := [(503441310,10),(1006882620,9),(973319866,9),(906194358,9),(771943342,9),(1040441406,9)]) (others := []) (by decide +kernel) (ball_cons s219 (ball_cons s221 (ball_cons s224 (ball_cons s227 (ball_cons s229 (ball_cons s230 ball_nil)))))) ball_nil
set_option maxRecDepth 100000 in
theorem s232 : No 3995 1056698302 11 :=
  fromAudit (cuts := [(1040445374,11)]) (others := []) (by decide +kernel) (ball_cons s231 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s233 : No 4095 1056698302 11 :=
  fromAudit (cuts := [(920350134,10),(1040445374,10),(16510910,10),(511305630,10),(1056698240,10),(1056694334,10),(988524218,10),(920350080,9),(920346678,9),(906194358,9),(503441310,9),(14380470,9),(7989150,9),(511305600,9),(988520506,9),(973319866,9),(15445690,9),(852172850,8),(920346624,8),(973316154,8),(374957440,8),(7989120,8),(1056444350,9),(1022611260,9)]) (others := [1951,2975,3487,3743,3871,3983,3991,3995,3997,3998]) checked233 (ball_cons s9 (ball_cons s40 (ball_cons s41 (ball_cons s53 (ball_cons s55 (ball_cons s56 (ball_cons s52 (ball_cons s7 (ball_cons s8 (ball_cons s39 (ball_cons s61 (ball_cons s62 (ball_cons s63 (ball_cons s54 (ball_cons s51 (ball_cons s15 (ball_cons s64 (ball_cons s4 (ball_cons s5 (ball_cons s65 (ball_cons s6 (ball_cons s66 (ball_cons s69 (ball_cons s72 ball_nil)))))))))))))))))))))))) (ball_cons s204 (ball_cons s172 (ball_cons s194 (ball_cons s205 (ball_cons s171 (ball_cons s112 (ball_cons s114 (ball_cons s232 (ball_cons s202 (ball_cons s201 ball_nil))))))))))
set_option maxRecDepth 100000 in
theorem s234 : No 4095 237177 7 :=
  transported [(12,11),(12,10),(12,9),(12,6),(12,13),(11,29),(10,28),(9,27),(6,25),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s65
set_option maxRecDepth 100000 in
theorem s235 : No 4095 178923 7 :=
  transported [(13,16),(7,10),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s234
set_option maxRecDepth 100000 in
theorem s236 : No 4095 721596459 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s237 : No 4095 721423083 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s238 : No 4095 721599211 8 :=
  fromAudit (cuts := [(178923,8),(721596459,7),(721423083,7)]) (others := []) (by decide +kernel) (ball_cons s235 (ball_cons s236 (ball_cons s237 ball_nil))) ball_nil
set_option maxRecDepth 100000 in
theorem s239 : No 4095 732871360 8 :=
  transported [(5,23),(3,21),(1,19),(0,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s238
set_option maxRecDepth 100000 in
theorem s240 : No 4095 715825194 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s241 : No 4095 732868608 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s242 : No 4095 596520995 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s243 : No 4095 187478027 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s244 : No 4095 732868651 7 :=
  fromAudit (cuts := [(715825194,7),(732868608,7),(596520995,5),(187478027,5)]) (others := []) (by decide +kernel) (ball_cons s240 (ball_cons s241 (ball_cons s242 (ball_cons s243 ball_nil)))) ball_nil
set_option maxRecDepth 100000 in
theorem s245 : No 4095 596379875 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s246 : No 4095 732695275 7 :=
  fromAudit (cuts := [(596379875,7)]) (others := []) (by decide +kernel) (ball_cons s245 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s247 : No 4095 10918505 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s248 : No 4095 11451115 7 :=
  fromAudit (cuts := [(10918505,7)]) (others := []) (by decide +kernel) (ball_cons s247 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s249 : No 4095 715827882 7 :=
  fromAudit (cuts := [(715825194,7)]) (others := []) (by decide +kernel) (ball_cons s240 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s250 : No 4095 698781737 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s251 : No 4095 9320675 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s252 : No 4095 732871403 9 :=
  fromAudit (cuts := [(732871360,9),(721599211,9),(732868651,8),(732695275,8),(11451115,8),(715827882,8),(698781737,7),(9320675,7)]) (others := []) (by decide +kernel) (ball_cons s239 (ball_cons s238 (ball_cons s244 (ball_cons s246 (ball_cons s248 (ball_cons s249 (ball_cons s250 (ball_cons s251 ball_nil)))))))) ball_nil
set_option maxRecDepth 100000 in
theorem s253 : No 4095 869219520 8 :=
  transported [(10,29),(24,9),(8,16),(9,13),(9,14),(8,15),(7,28),(16,25),(15,23),(14,22),(13,26),(10,27),(7,4),(10,1),(9,19),(8,18),(7,2),(1,3),(4,17),(3,12),(2,11),(1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s61
set_option maxRecDepth 100000 in
theorem s254 : No 4095 13581555 8 :=
  transported [(23,22),(23,19),(22,18),(23,13),(22,31),(19,7),(18,1),(7,15),(13,33),(15,12),(13,9),(12,3),(7,17),(1,35),(9,6),(7,11),(6,5),(5,16),(3,34),(3,0),(1,10),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s14
set_option maxRecDepth 100000 in
theorem s255 : No 4095 869219571 9 :=
  fromAudit (cuts := [(869219520,9),(13581555,9)]) (others := []) (by decide +kernel) (ball_cons s253 (ball_cons s254 ball_nil)) ball_nil
set_option maxRecDepth 100000 in
theorem s256 : No 4095 990101243 9 :=
  fromAudit (cuts := [(973319866,9),(721599211,9)]) (others := []) (by decide +kernel) (ball_cons s15 (ball_cons s238 ball_nil)) ball_nil
set_option maxRecDepth 100000 in
theorem s257 : No 4095 15179385 8 :=
  transported [(18,11),(12,10),(18,9),(18,19),(12,6),(12,13),(11,35),(10,34),(9,33),(6,31),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s50
set_option maxRecDepth 100000 in
theorem s258 : No 4095 15711995 9 :=
  fromAudit (cuts := [(15445690,9),(15179385,9)]) (others := []) (by decide +kernel) (ball_cons s64 (ball_cons s257 ball_nil)) ball_nil
set_option maxRecDepth 100000 in
theorem s259 : No 4095 323826880 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s260 : No 4095 187478720 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s261 : No 4095 7190208 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s262 : No 4095 460064448 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s263 : No 4095 453097152 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s264 : No 4095 443131520 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s265 : No 4095 426086400 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s266 : No 4095 460175040 8 :=
  fromAudit (cuts := [(323826880,7),(187478720,7),(7190208,7),(460064448,7),(453097152,7),(443131520,7),(426086400,6)]) (others := []) (by decide +kernel) (ball_cons s259 (ball_cons s260 (ball_cons s261 (ball_cons s262 (ball_cons s263 (ball_cons s264 (ball_cons s265 ball_nil))))))) ball_nil
set_option maxRecDepth 100000 in
theorem s267 : No 4095 453097179 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s268 : No 4095 7190235 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s269 : No 4095 426086425 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s270 : No 1630 443129882 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s271 : No 1630 460175067 9 :=
  fromAudit (cuts := [(443129882,8)]) (others := []) (by decide +kernel) (ball_cons s270 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s272 : No 4095 460175067 9 :=
  fromAudit (cuts := [(460175040,9),(453097179,8),(7190235,8),(426086425,7)]) (others := [1630]) (by decide +kernel) (ball_cons s266 (ball_cons s267 (ball_cons s268 (ball_cons s269 ball_nil)))) (ball_cons s271 ball_nil)
set_option maxRecDepth 100000 in
theorem s273 : No 4095 1005567680 9 :=
  fromAudit (cuts := [(869219520,9),(732871360,9)]) (others := []) (by decide +kernel) (ball_cons s253 (ball_cons s239 ball_nil)) ball_nil
set_option maxRecDepth 100000 in
theorem s274 : No 4095 971477049 8 :=
  transported [(29,35),(28,34),(27,33),(24,31),(18,19),(12,13),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s50
set_option maxRecDepth 100000 in
theorem s275 : No 4095 869216256 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s276 : No 4095 869216307 7 :=
  fromAudit (cuts := [(869216256,7)]) (others := []) (by decide +kernel) (ball_cons s275 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s277 : No 4095 990097467 7 :=
  fromAudit (cuts := [(721596459,7)]) (others := []) (by decide +kernel) (ball_cons s236 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s278 : No 4095 869007411 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s279 : No 4095 1005322299 7 :=
  fromAudit (cuts := [(869007411,7)]) (others := []) (by decide +kernel) (ball_cons s278 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s280 : No 4095 460173339 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s281 : No 3605 852172800 7 :=
  transported [(20,29),(20,26),(22,25),(20,23),(19,28),(14,17),(13,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s165
set_option maxRecDepth 100000 in
theorem s282 : No 3605 852172850 8 :=
  fromAudit (cuts := [(852172800,8)]) (others := []) (by decide +kernel) (ball_cons s281 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s283 : No 3605 988520506 9 :=
  fromAudit (cuts := [(852172850,9)]) (others := []) (by decide +kernel) (ball_cons s282 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s284 : No 3605 1005563963 9 :=
  fromAudit (cuts := [(988520506,10)]) (others := []) (by decide +kernel) (ball_cons s283 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s285 : No 3612 704815146 7 :=
  transported [(14,29),(13,27),(13,17),(17,15),(15,5),(17,20),(16,3),(15,19),(14,1),(13,22),(5,26),(3,25),(1,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s165
set_option maxRecDepth 100000 in
theorem s286 : No 3612 973316154 8 :=
  fromAudit (cuts := [(704815146,8)]) (others := []) (by decide +kernel) (ball_cons s285 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s287 : No 3612 988520506 9 :=
  fromAudit (cuts := [(973316154,9)]) (others := []) (by decide +kernel) (ball_cons s286 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s288 : No 3612 1005563963 9 :=
  fromAudit (cuts := [(988520506,10)]) (others := []) (by decide +kernel) (ball_cons s287 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s289 : No 4095 1005563963 9 :=
  fromAudit (cuts := [(988520506,9),(971477049,9),(869216307,8),(990097467,8),(1005322299,8),(732868608,7),(460173339,7)]) (others := [3605,3612]) (by decide +kernel) (ball_cons s51 (ball_cons s274 (ball_cons s276 (ball_cons s277 (ball_cons s279 (ball_cons s241 (ball_cons s280 ball_nil))))))) (ball_cons s284 (ball_cons s288 ball_nil))
set_option maxRecDepth 100000 in
theorem s290 : No 3661 834928689 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s291 : No 3661 971243577 7 :=
  fromAudit (cuts := [(834928689,7)]) (others := []) (by decide +kernel) (ball_cons s290 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s292 : No 3661 971247225 7 :=
  fromAudit (cuts := [(971243577,8)]) (others := []) (by decide +kernel) (ball_cons s291 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s293 : No 3661 956534841 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s294 : No 3661 956538489 7 :=
  fromAudit (cuts := [(956534841,8)]) (others := []) (by decide +kernel) (ball_cons s293 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s295 : No 3661 835132529 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s296 : No 3661 426088025 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s297 : No 3661 698616384 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s298 : No 2716 954433592 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s299 : No 2716 443129882 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s300 : No 2716 839065650 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s301 : No 2716 988282938 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s302 : No 2716 98328 3 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s303 : No 2716 988520506 9 :=
  fromAudit (cuts := [(954433592,8),(443129882,8),(839065650,7),(988282938,7),(98328,4)]) (others := []) (by decide +kernel) (ball_cons s298 (ball_cons s299 (ball_cons s300 (ball_cons s301 (ball_cons s302 ball_nil))))) ball_nil
set_option maxRecDepth 100000 in
theorem s304 : No 1613 971477049 9 :=
  transported [(24,16),(22,27),(18,15),(16,25),(15,19),(12,13),(4,29),(3,23),(1,0),(0,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s303
set_option maxRecDepth 100000 in
theorem s305 : No 1613 971480697 9 :=
  fromAudit (cuts := [(971477049,10)]) (others := []) (by decide +kernel) (ball_cons s304 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s306 : No 2637 834928689 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s307 : No 2637 289738769 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s308 : No 2637 835129344 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s309 : No 2637 822284337 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s310 : No 2637 289669120 3 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s311 : No 2637 289738752 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s312 : No 2637 289669137 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s313 : No 2637 818085936 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s314 : No 2637 13045809 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s315 : No 2637 805503024 3 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s316 : No 2637 822083633 3 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s317 : No 2637 834928640 3 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s318 : No 2637 562298913 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s319 : No 2637 562298880 3 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s320 : No 2637 553648161 3 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s321 : No 2637 12779568 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s322 : No 2637 196656 3 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s323 : No 2637 835129393 8 :=
  fromAudit (cuts := [(834928689,7),(289738769,6),(835129344,6),(822284337,6),(289669120,4),(289738752,5),(289669137,5),(818085936,5),(13045809,6),(805503024,4),(822083633,4),(834928640,4),(562298913,5),(562298880,4),(553648161,4),(12779568,5),(196656,4)]) (others := []) (by decide +kernel) (ball_cons s306 (ball_cons s307 (ball_cons s308 (ball_cons s309 (ball_cons s310 (ball_cons s311 (ball_cons s312 (ball_cons s313 (ball_cons s314 (ball_cons s315 (ball_cons s316 (ball_cons s317 (ball_cons s318 (ball_cons s319 (ball_cons s320 (ball_cons s321 (ball_cons s322 ball_nil))))))))))))))))) ball_nil
set_option maxRecDepth 100000 in
theorem s324 : No 2637 835132529 8 :=
  fromAudit (cuts := [(835129393,9)]) (others := []) (by decide +kernel) (ball_cons s323 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s325 : No 2637 971480697 9 :=
  fromAudit (cuts := [(835132529,9)]) (others := []) (by decide +kernel) (ball_cons s324 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s326 : No 3149 426088000 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s327 : No 3149 426088025 8 :=
  fromAudit (cuts := [(426088000,8)]) (others := []) (by decide +kernel) (ball_cons s326 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s328 : No 3149 971480697 9 :=
  fromAudit (cuts := [(426088025,9)]) (others := []) (by decide +kernel) (ball_cons s327 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s329 : No 3661 971480697 9 :=
  fromAudit (cuts := [(971247225,8),(956538489,8),(835132529,8),(426088025,7),(698616384,5)]) (others := [1613,2637,3149]) (by decide +kernel) (ball_cons s292 (ball_cons s294 (ball_cons s295 (ball_cons s296 (ball_cons s297 ball_nil))))) (ball_cons s305 (ball_cons s325 (ball_cons s328 ball_nil)))
set_option maxRecDepth 100000 in
theorem s330 : No 4095 971480697 9 :=
  fromAudit (cuts := [(971477049,9),(15179385,9)]) (others := [3661]) (by decide +kernel) (ball_cons s274 (ball_cons s257 ball_nil)) (ball_cons s329 ball_nil)
set_option maxRecDepth 100000 in
theorem s331 : No 4095 11451072 7 :=
  transported [(17,1),(15,0),(13,5),(12,3),(7,11),(6,9),(5,23),(3,21),(1,19),(0,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s235
set_option maxRecDepth 100000 in
theorem s332 : No 4095 835129393 7 :=
  transported [(24,25),(18,19),(12,13),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s4
set_option maxRecDepth 100000 in
theorem s333 : No 1759 839065650 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s334 : No 1759 852172850 7 :=
  fromAudit (cuts := [(839065650,7)]) (others := []) (by decide +kernel) (ball_cons s333 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s335 : No 1759 852176050 8 :=
  fromAudit (cuts := [(852172850,8)]) (others := []) (by decide +kernel) (ball_cons s334 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s336 : No 1759 988524218 9 :=
  fromAudit (cuts := [(852176050,9)]) (others := []) (by decide +kernel) (ball_cons s335 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s337 : No 1759 971480697 9 :=
  weaken (by decide +kernel) (by decide) s330
set_option maxRecDepth 100000 in
theorem s338 : No 1759 869219571 9 :=
  fromAudit (cuts := [(852176050,9)]) (others := []) (by decide +kernel) (ball_cons s335 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s339 : No 3743 834931825 7 :=
  transported [(23,24),(11,28),(4,0),(6,22),(5,25),(4,7),(0,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s209
set_option maxRecDepth 100000 in
theorem s340 : No 1759 9320675 7 :=
  transported [(19,17),(13,24),(13,12),(19,28),(17,29),(17,18),(13,22),(12,23),(7,4),(5,6),(4,1),(1,10),(0,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s339
set_option maxRecDepth 100000 in
theorem s341 : No 1759 596379875 7 :=
  transported [(17,29),(13,25),(12,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s340
set_option maxRecDepth 100000 in
theorem s342 : No 1759 732695275 8 :=
  fromAudit (cuts := [(596379875,8)]) (others := []) (by decide +kernel) (ball_cons s341 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s343 : No 1759 732871403 9 :=
  fromAudit (cuts := [(732695275,9)]) (others := []) (by decide +kernel) (ball_cons s342 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s344 : No 1759 1005567680 9 :=
  weaken (by decide +kernel) (by decide) s273
set_option maxRecDepth 100000 in
theorem s345 : No 1759 988520506 8 :=
  fromAudit (cuts := [(852172850,8)]) (others := []) (by decide +kernel) (ball_cons s334 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s346 : No 1759 1005563963 9 :=
  fromAudit (cuts := [(988520506,9)]) (others := []) (by decide +kernel) (ball_cons s345 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s347 : No 1759 869010675 8 :=
  fromAudit (cuts := [(596379875,8)]) (others := []) (by decide +kernel) (ball_cons s341 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s348 : No 1759 1005326075 9 :=
  fromAudit (cuts := [(869010675,9)]) (others := []) (by decide +kernel) (ball_cons s347 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s349 : No 3806 839065650 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s350 : No 3806 839068850 7 :=
  fromAudit (cuts := [(839065650,7)]) (others := []) (by decide +kernel) (ball_cons s349 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s351 : No 3806 855850227 8 :=
  fromAudit (cuts := [(839068850,8)]) (others := []) (by decide +kernel) (ball_cons s350 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s352 : No 1759 855850227 8 :=
  transported [(13,24),(7,28),(6,16),(4,11),(1,29),(0,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s351
set_option maxRecDepth 100000 in
theorem s353 : No 1759 11451115 8 :=
  fromAudit (cuts := [(9320675,8)]) (others := []) (by decide +kernel) (ball_cons s340 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s354 : No 1759 1005567739 11 :=
  fromAudit (cuts := [(988524218,10),(971480697,10),(869219571,10),(732871403,10),(1005567680,10),(1005563963,10),(1005326075,10),(855850227,9),(11451115,9)]) (others := []) (by decide +kernel) (ball_cons s336 (ball_cons s337 (ball_cons s338 (ball_cons s343 (ball_cons s344 (ball_cons s346 (ball_cons s348 (ball_cons s352 (ball_cons s353 ball_nil))))))))) ball_nil
set_option maxRecDepth 100000 in
theorem s355 : No 2783 939753528 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s356 : No 2783 954433592 7 :=
  fromAudit (cuts := [(939753528,7)]) (others := []) (by decide +kernel) (ball_cons s355 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s357 : No 2783 988520506 8 :=
  fromAudit (cuts := [(954433592,8)]) (others := []) (by decide +kernel) (ball_cons s356 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s358 : No 2783 233016 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s359 : No 2783 973319866 8 :=
  fromAudit (cuts := [(233016,7)]) (others := []) (by decide +kernel) (ball_cons s358 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s360 : No 2783 988524218 9 :=
  fromAudit (cuts := [(988520506,9),(973319866,9)]) (others := []) (by decide +kernel) (ball_cons s357 (ball_cons s359 ball_nil)) ball_nil
set_option maxRecDepth 100000 in
theorem s361 : No 2783 971477049 8 :=
  fromAudit (cuts := [(954433592,8)]) (others := []) (by decide +kernel) (ball_cons s356 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s362 : No 2783 14913080 7 :=
  fromAudit (cuts := [(233016,7)]) (others := []) (by decide +kernel) (ball_cons s358 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s363 : No 2783 15179385 8 :=
  fromAudit (cuts := [(14913080,8)]) (others := []) (by decide +kernel) (ball_cons s362 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s364 : No 2783 971480697 9 :=
  fromAudit (cuts := [(971477049,9),(15179385,9)]) (others := [2637]) (by decide +kernel) (ball_cons s361 (ball_cons s363 ball_nil)) (ball_cons s325 ball_nil)
set_option maxRecDepth 100000 in
theorem s365 : No 2783 869219571 9 :=
  weaken (by decide +kernel) (by decide) s255
set_option maxRecDepth 100000 in
theorem s366 : No 2783 460175067 9 :=
  weaken (by decide +kernel) (by decide) s272
set_option maxRecDepth 100000 in
theorem s367 : No 2783 323749056 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s368 : No 2783 323826880 7 :=
  fromAudit (cuts := [(323749056,7)]) (others := []) (by decide +kernel) (ball_cons s367 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s369 : No 2783 869219520 8 :=
  fromAudit (cuts := [(323826880,8)]) (others := []) (by decide +kernel) (ball_cons s368 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s370 : No 2783 1005567680 9 :=
  fromAudit (cuts := [(869219520,9)]) (others := []) (by decide +kernel) (ball_cons s369 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s371 : No 2783 990101243 9 :=
  fromAudit (cuts := [(973319866,9)]) (others := []) (by decide +kernel) (ball_cons s359 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s372 : No 2783 15445690 8 :=
  fromAudit (cuts := [(14913080,8)]) (others := []) (by decide +kernel) (ball_cons s362 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s373 : No 2783 15711995 9 :=
  fromAudit (cuts := [(15445690,9)]) (others := []) (by decide +kernel) (ball_cons s372 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s374 : No 2783 1005563963 9 :=
  fromAudit (cuts := [(988520506,9)]) (others := []) (by decide +kernel) (ball_cons s357 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s375 : No 2783 869010675 8 :=
  fromAudit (cuts := [(323749056,7)]) (others := []) (by decide +kernel) (ball_cons s367 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s376 : No 2783 1005326075 9 :=
  fromAudit (cuts := [(869010675,9)]) (others := []) (by decide +kernel) (ball_cons s375 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s377 : No 2443 53700201650 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s378 : No 2443 23628088704 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s379 : No 2443 55848206388 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s380 : No 2443 57996217782 9 :=
  fromAudit (cuts := [(53700201650,8),(23628088704,7),(55848206388,7)]) (others := []) (by decide +kernel) (ball_cons s377 (ball_cons s378 (ball_cons s379 ball_nil))) ball_nil
set_option maxRecDepth 100000 in
theorem s381 : No 2767 869010675 9 :=
  transported [(25,24),(29,35),(28,34),(25,31),(24,32),(18,20),(6,8),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s380
set_option maxRecDepth 100000 in
theorem s382 : No 2767 869219571 10 :=
  fromAudit (cuts := [(869010675,10)]) (others := []) (by decide +kernel) (ball_cons s381 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s383 : No 2767 1005567739 11 :=
  fromAudit (cuts := [(869219571,11)]) (others := []) (by decide +kernel) (ball_cons s382 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s384 : No 2733 62292471424 8 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s385 : No 2733 233016 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s386 : No 2733 62277267130 8 :=
  fromAudit (cuts := [(233016,7)]) (others := []) (by decide +kernel) (ball_cons s385 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s387 : No 2733 15445690 8 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s388 : No 2733 27924211328 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s389 : No 2733 14913080 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s390 : No 2733 53700406450 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s391 : No 2733 60129771576 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s392 : No 2733 60144451640 7 :=
  fromAudit (cuts := [(60129771576,7)]) (others := []) (by decide +kernel) (ball_cons s391 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s393 : No 2733 62292467770 8 :=
  fromAudit (cuts := [(60144451640,8)]) (others := []) (by decide +kernel) (ball_cons s392 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s394 : No 2733 60144455224 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s395 : No 2733 27924211354 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s396 : No 2733 53700406400 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s397 : No 2733 62277267072 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s398 : No 2733 13315250 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s399 : No 2733 15445632 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s400 : No 2733 6391296 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s401 : No 2733 60129775160 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s402 : No 2733 27917395584 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s403 : No 2733 241338 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s404 : No 2733 14913024 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s405 : No 2733 6923904 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s406 : No 2733 232960 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s407 : No 2733 99840 3 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s408 : No 2733 45108341418 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s409 : No 2733 62292233914 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s410 : No 2733 62292471482 10 :=
  fromAudit (cuts := [(62292471424,9),(62277267130,9),(15445690,9),(233016,7),(27924211328,8),(14913080,8),(53700406450,8),(62292467770,9),(60144455224,8),(27924211354,8),(53700406400,7),(62277267072,7),(13315250,7),(15445632,7),(6391296,5),(60129775160,7),(27917395584,6),(241338,7),(14913024,6),(6923904,6),(232960,5),(99840,4),(45108341418,8),(62292233914,7)]) (others := []) checked410 (ball_cons s384 (ball_cons s386 (ball_cons s387 (ball_cons s385 (ball_cons s388 (ball_cons s389 (ball_cons s390 (ball_cons s393 (ball_cons s394 (ball_cons s395 (ball_cons s396 (ball_cons s397 (ball_cons s398 (ball_cons s399 (ball_cons s400 (ball_cons s401 (ball_cons s402 (ball_cons s403 (ball_cons s404 (ball_cons s405 (ball_cons s406 (ball_cons s407 (ball_cons s408 (ball_cons s409 ball_nil)))))))))))))))))))))))) ball_nil
set_option maxRecDepth 100000 in
theorem s411 : No 2781 988524218 10 :=
  transported [(29,35),(28,34),(27,33),(25,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s410
set_option maxRecDepth 100000 in
theorem s412 : No 2781 1005567739 11 :=
  fromAudit (cuts := [(988524218,11)]) (others := []) (by decide +kernel) (ball_cons s411 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s413 : No 2783 1005567739 11 :=
  fromAudit (cuts := [(988524218,10),(971480697,10),(869219571,10),(460175067,10),(1005567680,10),(990101243,10),(15711995,10),(1005563963,10),(1005326075,10)]) (others := [2767,2781]) (by decide +kernel) (ball_cons s360 (ball_cons s364 (ball_cons s365 (ball_cons s366 (ball_cons s370 (ball_cons s371 (ball_cons s373 (ball_cons s374 (ball_cons s376 ball_nil))))))))) (ball_cons s383 (ball_cons s412 ball_nil))
set_option maxRecDepth 100000 in
theorem s414 : No 3295 6657625 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s415 : No 3295 7190208 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s416 : No 3295 45771 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s417 : No 3295 6922266 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s418 : No 3295 7190235 9 :=
  fromAudit (cuts := [(6657625,8),(7190208,8),(45771,7),(6922266,7)]) (others := []) (by decide +kernel) (ball_cons s414 (ball_cons s415 (ball_cons s416 (ball_cons s417 ball_nil)))) ball_nil
set_option maxRecDepth 100000 in
theorem s419 : No 3295 426086425 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s420 : No 3295 426088000 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s421 : No 3295 419534425 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s422 : No 3295 426088025 8 :=
  fromAudit (cuts := [(426086425,8),(6657625,8),(426088000,7),(419534425,7)]) (others := []) (by decide +kernel) (ball_cons s419 (ball_cons s414 (ball_cons s420 (ball_cons s421 ball_nil)))) ball_nil
set_option maxRecDepth 100000 in
theorem s423 : No 3295 443129882 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s424 : No 3295 460173339 8 :=
  fromAudit (cuts := [(443129882,8)]) (others := []) (by decide +kernel) (ball_cons s423 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s425 : No 3295 436315776 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s426 : No 3295 2929344 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s427 : No 3295 187478720 7 :=
  fromAudit (cuts := [(2929344,7)]) (others := []) (by decide +kernel) (ball_cons s426 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s428 : No 3295 460175067 10 :=
  fromAudit (cuts := [(7190235,10),(426088025,9),(460173339,9),(436315776,7),(187478720,8)]) (others := []) (by decide +kernel) (ball_cons s418 (ball_cons s422 (ball_cons s424 (ball_cons s425 (ball_cons s427 ball_nil))))) ball_nil
set_option maxRecDepth 100000 in
theorem s429 : No 3295 1005567739 11 :=
  fromAudit (cuts := [(460175067,11)]) (others := []) (by decide +kernel) (ball_cons s428 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s430 : No 3679 460175040 8 :=
  weaken (by decide +kernel) (by decide) s266
set_option maxRecDepth 100000 in
theorem s431 : No 3679 460175067 9 :=
  fromAudit (cuts := [(460175040,9)]) (others := [1630]) (by decide +kernel) (ball_cons s430 ball_nil) (ball_cons s271 ball_nil)
set_option maxRecDepth 100000 in
theorem s432 : No 3679 1005563963 9 :=
  weaken (by decide +kernel) (by decide) s289
set_option maxRecDepth 100000 in
theorem s433 : No 3679 851968050 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s434 : No 3679 869010675 8 :=
  fromAudit (cuts := [(851968050,7)]) (others := []) (by decide +kernel) (ball_cons s433 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s435 : No 3679 1005326075 9 :=
  fromAudit (cuts := [(869010675,9)]) (others := []) (by decide +kernel) (ball_cons s434 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s436 : No 3679 852172800 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s437 : No 3679 852176000 7 :=
  fromAudit (cuts := [(852172800,7)]) (others := []) (by decide +kernel) (ball_cons s436 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s438 : No 3679 704815146 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s439 : No 3679 704817834 7 :=
  fromAudit (cuts := [(704815146,7)]) (others := []) (by decide +kernel) (ball_cons s438 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s440 : No 3679 715825152 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s441 : No 3679 715827840 7 :=
  fromAudit (cuts := [(715825152,7)]) (others := []) (by decide +kernel) (ball_cons s440 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s442 : No 3679 732871360 8 :=
  fromAudit (cuts := [(715827840,8)]) (others := []) (by decide +kernel) (ball_cons s441 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s443 : No 3679 174762 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s444 : No 3679 15445690 8 :=
  fromAudit (cuts := [(174762,7)]) (others := []) (by decide +kernel) (ball_cons s443 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s445 : No 3679 13581555 8 :=
  weaken (by decide +kernel) (by decide) s254
set_option maxRecDepth 100000 in
theorem s446 : No 3679 1005567739 11 :=
  fromAudit (cuts := [(460175067,10),(1005563963,10),(1005326075,10),(852176000,8),(704817834,8),(732871360,9),(15445690,9),(13581555,9)]) (others := []) (by decide +kernel) (ball_cons s431 (ball_cons s432 (ball_cons s435 (ball_cons s437 (ball_cons s439 (ball_cons s442 (ball_cons s444 (ball_cons s445 ball_nil)))))))) ball_nil
set_option maxRecDepth 100000 in
theorem s447 : No 3743 835132529 8 :=
  fromAudit (cuts := [(834931825,8)]) (others := []) (by decide +kernel) (ball_cons s339 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s448 : No 3743 971480697 9 :=
  fromAudit (cuts := [(835132529,9)]) (others := []) (by decide +kernel) (ball_cons s447 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s449 : No 3743 732871403 9 :=
  weaken (by decide +kernel) (by decide) s252
set_option maxRecDepth 100000 in
theorem s450 : No 3743 460175067 9 :=
  weaken (by decide +kernel) (by decide) s272
set_option maxRecDepth 100000 in
theorem s451 : No 3743 1005567680 9 :=
  weaken (by decide +kernel) (by decide) s273
set_option maxRecDepth 100000 in
theorem s452 : No 3743 688033833 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s453 : No 3743 721599211 8 :=
  fromAudit (cuts := [(688033833,7)]) (others := []) (by decide +kernel) (ball_cons s452 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s454 : No 3743 990101243 9 :=
  fromAudit (cuts := [(721599211,9)]) (others := []) (by decide +kernel) (ball_cons s453 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s455 : No 3743 971247225 8 :=
  fromAudit (cuts := [(834931825,8)]) (others := []) (by decide +kernel) (ball_cons s339 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s456 : No 3743 1005326075 9 :=
  fromAudit (cuts := [(971247225,9)]) (others := []) (by decide +kernel) (ball_cons s455 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s457 : No 3743 13048896 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s458 : No 3743 13048945 7 :=
  fromAudit (cuts := [(13048896,7)]) (others := []) (by decide +kernel) (ball_cons s457 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s459 : No 3743 835129344 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s460 : No 3743 835129393 7 :=
  fromAudit (cuts := [(835129344,7)]) (others := []) (by decide +kernel) (ball_cons s459 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s461 : No 3743 1005567739 11 :=
  fromAudit (cuts := [(971480697,10),(732871403,10),(460175067,10),(1005567680,10),(990101243,10),(1005326075,10),(13048945,8),(835129393,8)]) (others := []) (by decide +kernel) (ball_cons s448 (ball_cons s449 (ball_cons s450 (ball_cons s451 (ball_cons s454 (ball_cons s456 (ball_cons s458 (ball_cons s460 ball_nil)))))))) ball_nil
set_option maxRecDepth 100000 in
theorem s462 : No 3791 869219520 8 :=
  weaken (by decide +kernel) (by decide) s253
set_option maxRecDepth 100000 in
theorem s463 : No 3791 732871360 8 :=
  weaken (by decide +kernel) (by decide) s239
set_option maxRecDepth 100000 in
theorem s464 : No 3791 1005567680 9 :=
  fromAudit (cuts := [(869219520,9),(732871360,9)]) (others := []) (by decide +kernel) (ball_cons s462 (ball_cons s463 ball_nil)) ball_nil
set_option maxRecDepth 100000 in
theorem s465 : No 3983 55848206388 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s466 : No 3983 40812150822 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s467 : No 3983 23628087318 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s468 : No 3983 57996214326 7 :=
  fromAudit (cuts := [(55848206388,7),(40812150822,5),(23628087318,5)]) (others := []) (by decide +kernel) (ball_cons s465 (ball_cons s466 (ball_cons s467 ball_nil))) ball_nil
set_option maxRecDepth 100000 in
theorem s469 : No 3983 66588246078 8 :=
  fromAudit (cuts := [(57996214326,8)]) (others := []) (by decide +kernel) (ball_cons s468 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s470 : No 3791 1005322299 8 :=
  transported [(29,35),(28,34),(27,33),(25,32),(24,31),(18,20),(18,19),(0,2),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s469
set_option maxRecDepth 100000 in
theorem s471 : No 3791 1005563963 9 :=
  fromAudit (cuts := [(1005322299,9)]) (others := []) (by decide +kernel) (ball_cons s470 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s472 : No 3791 1005326075 9 :=
  fromAudit (cuts := [(1005322299,9)]) (others := []) (by decide +kernel) (ball_cons s470 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s473 : No 3791 990101243 9 :=
  weaken (by decide +kernel) (by decide) s256
set_option maxRecDepth 100000 in
theorem s474 : No 3791 851968050 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s475 : No 3791 988282938 7 :=
  fromAudit (cuts := [(851968050,7)]) (others := []) (by decide +kernel) (ball_cons s474 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s476 : No 3791 988520506 8 :=
  fromAudit (cuts := [(988282938,8)]) (others := []) (by decide +kernel) (ball_cons s475 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s477 : No 3791 988524218 9 :=
  fromAudit (cuts := [(988520506,9)]) (others := []) (by decide +kernel) (ball_cons s476 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s478 : No 3791 732871403 9 :=
  fromAudit (cuts := [(732871360,9)]) (others := []) (by decide +kernel) (ball_cons s463 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s479 : No 3791 460175067 9 :=
  weaken (by decide +kernel) (by decide) s272
set_option maxRecDepth 100000 in
theorem s480 : No 3791 834928689 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s481 : No 3791 971243577 7 :=
  fromAudit (cuts := [(834928689,7)]) (others := []) (by decide +kernel) (ball_cons s480 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s482 : No 3791 971477049 8 :=
  fromAudit (cuts := [(971243577,8)]) (others := []) (by decide +kernel) (ball_cons s481 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s483 : No 3791 971480697 9 :=
  fromAudit (cuts := [(971477049,9)]) (others := [3661]) (by decide +kernel) (ball_cons s482 ball_nil) (ball_cons s329 ball_nil)
set_option maxRecDepth 100000 in
theorem s484 : No 3791 869219571 9 :=
  fromAudit (cuts := [(869219520,9)]) (others := []) (by decide +kernel) (ball_cons s462 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s485 : No 3791 1005567739 11 :=
  fromAudit (cuts := [(1005567680,10),(1005563963,10),(1005326075,10),(990101243,10),(988524218,10),(732871403,10),(460175067,10),(971480697,10),(869219571,10)]) (others := [2767]) (by decide +kernel) (ball_cons s464 (ball_cons s471 (ball_cons s472 (ball_cons s473 (ball_cons s477 (ball_cons s478 (ball_cons s479 (ball_cons s483 (ball_cons s484 ball_nil))))))))) (ball_cons s383 ball_nil)
set_option maxRecDepth 100000 in
theorem s486 : No 3799 988520448 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s487 : No 3799 988524160 8 :=
  fromAudit (cuts := [(988520448,8)]) (others := []) (by decide +kernel) (ball_cons s486 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s488 : No 3799 971476992 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s489 : No 3799 971480640 8 :=
  fromAudit (cuts := [(971476992,8)]) (others := []) (by decide +kernel) (ball_cons s488 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s490 : No 3799 732871360 8 :=
  weaken (by decide +kernel) (by decide) s239
set_option maxRecDepth 100000 in
theorem s491 : No 3799 460064448 7 :=
  fromAudit (cuts := [(323749056,7)]) (others := []) (by decide +kernel) (ball_cons s216 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s492 : No 3799 460175040 8 :=
  fromAudit (cuts := [(460064448,8)]) (others := []) (by decide +kernel) (ball_cons s491 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s493 : No 3799 1005563904 8 :=
  fromAudit (cuts := [(869216256,8)]) (others := []) (by decide +kernel) (ball_cons s161 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s494 : No 3799 1005567680 10 :=
  fromAudit (cuts := [(869219520,10),(988524160,9),(971480640,9),(732871360,9),(460175040,9),(1005563904,9)]) (others := []) (by decide +kernel) (ball_cons s218 (ball_cons s487 (ball_cons s489 (ball_cons s490 (ball_cons s492 (ball_cons s493 ball_nil)))))) ball_nil
set_option maxRecDepth 100000 in
theorem s495 : No 3799 1005567739 11 :=
  fromAudit (cuts := [(1005567680,11)]) (others := []) (by decide +kernel) (ball_cons s494 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s496 : No 3805 990101243 9 :=
  weaken (by decide +kernel) (by decide) s256
set_option maxRecDepth 100000 in
theorem s497 : No 3805 988524160 8 :=
  transported [(1,29),(25,13),(13,21),(21,27),(3,23),(19,15),(1,4),(13,22),(15,28),(1,17),(13,16),(4,2),(3,20),(2,26),(1,14),(4,11),(3,10),(2,9),(1,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s126
set_option maxRecDepth 100000 in
theorem s498 : No 3805 988524218 9 :=
  fromAudit (cuts := [(988524160,9)]) (others := []) (by decide +kernel) (ball_cons s497 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s499 : No 3805 460175040 8 :=
  transported [(18,28),(16,21),(12,27),(10,19),(9,13),(6,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s430
set_option maxRecDepth 100000 in
theorem s500 : No 3805 460175067 9 :=
  fromAudit (cuts := [(460175040,9)]) (others := []) (by decide +kernel) (ball_cons s499 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s501 : No 3805 15179385 8 :=
  fromAudit (cuts := [(14945913,8)]) (others := []) (by decide +kernel) (ball_cons s118 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s502 : No 3805 971480697 9 :=
  fromAudit (cuts := [(15179385,9)]) (others := [3661]) (by decide +kernel) (ball_cons s501 ball_nil) (ball_cons s329 ball_nil)
set_option maxRecDepth 100000 in
theorem s503 : No 3805 11451072 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s504 : No 3805 13048945 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s505 : No 3805 13581555 8 :=
  fromAudit (cuts := [(13048945,8)]) (others := []) (by decide +kernel) (ball_cons s504 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s506 : No 3805 1005567739 11 :=
  fromAudit (cuts := [(1005326075,10),(990101243,10),(988524218,10),(460175067,10),(971480697,10),(11451072,8),(13581555,9)]) (others := [2781]) (by decide +kernel) (ball_cons s119 (ball_cons s496 (ball_cons s498 (ball_cons s500 (ball_cons s502 (ball_cons s503 (ball_cons s505 ball_nil))))))) (ball_cons s412 ball_nil)
set_option maxRecDepth 100000 in
theorem s507 : No 3806 973316154 7 :=
  fromAudit (cuts := [(839065650,7)]) (others := []) (by decide +kernel) (ball_cons s349 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s508 : No 3806 988520506 8 :=
  fromAudit (cuts := [(973316154,8)]) (others := []) (by decide +kernel) (ball_cons s507 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s509 : No 3806 988524218 9 :=
  fromAudit (cuts := [(988520506,9)]) (others := []) (by decide +kernel) (ball_cons s508 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s510 : No 3806 460175067 9 :=
  weaken (by decide +kernel) (by decide) s272
set_option maxRecDepth 100000 in
theorem s511 : No 3806 721596459 7 :=
  transported [(21,3),(21,24),(21,12),(15,29),(12,23),(12,5),(5,13),(3,25),(0,19),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s162
set_option maxRecDepth 100000 in
theorem s512 : No 3806 170601 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s513 : No 3806 178923 7 :=
  fromAudit (cuts := [(170601,7)]) (others := []) (by decide +kernel) (ball_cons s512 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s514 : No 3806 822284337 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s515 : No 3806 956534841 7 :=
  fromAudit (cuts := [(822284337,7)]) (others := []) (by decide +kernel) (ball_cons s514 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s516 : No 3806 971477049 8 :=
  fromAudit (cuts := [(956534841,8)]) (others := []) (by decide +kernel) (ball_cons s515 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s517 : No 3806 145635 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s518 : No 3806 13581555 8 :=
  fromAudit (cuts := [(145635,7)]) (others := []) (by decide +kernel) (ball_cons s517 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s519 : No 3806 1005567739 11 :=
  fromAudit (cuts := [(1005326075,10),(988524218,10),(460175067,10),(721596459,8),(178923,8),(971477049,9),(855850227,9),(13581555,9)]) (others := []) (by decide +kernel) (ball_cons s120 (ball_cons s509 (ball_cons s510 (ball_cons s511 (ball_cons s513 (ball_cons s516 (ball_cons s351 (ball_cons s518 ball_nil)))))))) ball_nil
set_option maxRecDepth 100000 in
theorem s520 : No 4095 1005567739 11 :=
  fromAudit (cuts := [(988524218,10),(732871403,10),(869219571,10),(990101243,10),(15711995,10),(460175067,10),(1005567680,10),(1005563963,10),(971480697,10),(869219520,9),(732871360,9),(973319866,9),(721599211,9),(15445690,9),(13581555,9),(460175040,9),(971477049,9),(15179385,9),(988520506,9),(11451072,8),(178923,8),(237177,8),(835129393,8),(973316154,8)]) (others := [1759,2783,3295,3679,3743,3791,3799,3805,3806]) checked520 (ball_cons s52 (ball_cons s252 (ball_cons s255 (ball_cons s256 (ball_cons s258 (ball_cons s272 (ball_cons s273 (ball_cons s289 (ball_cons s330 (ball_cons s253 (ball_cons s239 (ball_cons s15 (ball_cons s238 (ball_cons s64 (ball_cons s254 (ball_cons s266 (ball_cons s274 (ball_cons s257 (ball_cons s51 (ball_cons s331 (ball_cons s235 (ball_cons s234 (ball_cons s332 (ball_cons s65 ball_nil)))))))))))))))))))))))) (ball_cons s354 (ball_cons s413 (ball_cons s429 (ball_cons s446 (ball_cons s461 (ball_cons s485 (ball_cons s495 (ball_cons s506 (ball_cons s519 ball_nil)))))))))
set_option maxRecDepth 100000 in
theorem s521 : No 4095 1073741823 12 :=
  fromAudit (cuts := [(1056698302,12),(1005567739,12)]) (others := []) (by decide +kernel) (ball_cons s233 (ball_cons s520 ball_nil)) ball_nil
set_option maxRecDepth 100000 in
theorem s522 : No 4095 67662512127 12 :=
  transported [(29,35),(28,34),(27,33),(26,32),(25,31),(24,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s521
set_option maxRecDepth 100000 in
theorem s523 : No 3983 67628687360 9 :=
  fromAudit (cuts := [(66588499968,10)]) (others := []) (by decide +kernel) (ball_cons s109 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s524 : No 3983 67628691328 10 :=
  fromAudit (cuts := [(67628687360,10)]) (others := []) (by decide +kernel) (ball_cons s523 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s525 : No 3983 67628687422 10 :=
  fromAudit (cuts := [(67628687360,10)]) (others := []) (by decide +kernel) (ball_cons s523 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s526 : No 3983 53700198450 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s527 : No 3983 53700201650 7 :=
  fromAudit (cuts := [(53700198450,7)]) (others := []) (by decide +kernel) (ball_cons s526 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s528 : No 3983 57996217728 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s529 : No 3983 57982062006 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s530 : No 3983 40812153254 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s531 : No 3983 23628088726 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s532 : No 3983 40812153216 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s533 : No 3983 23628088704 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s534 : No 3983 40802191782 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s535 : No 3983 55848209716 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s536 : No 3983 36516137122 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s537 : No 3983 19332072594 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s538 : No 3983 36516134912 3 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s539 : No 3983 21480079360 3 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s540 : No 3983 38654705700 3 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s541 : No 3983 19332071424 3 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s542 : No 3983 36507222050 3 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s543 : No 3983 38664142848 3 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s544 : No 3983 36516137088 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s545 : No 3983 19332072576 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s546 : No 3983 36516134946 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s547 : No 3983 19332071442 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s548 : No 3211 38664142884 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s549 : No 3211 21480079380 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s550 : No 3211 55848206388 7 :=
  fromAudit (cuts := [(38664142884,5),(21480079380,5)]) (others := []) (by decide +kernel) (ball_cons s548 (ball_cons s549 ball_nil)) ball_nil
set_option maxRecDepth 100000 in
theorem s551 : No 3211 57996217782 9 :=
  fromAudit (cuts := [(55848206388,8)]) (others := []) (by decide +kernel) (ball_cons s550 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s552 : No 3339 36516134946 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s553 : No 3339 19332071442 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s554 : No 3339 53700198450 7 :=
  fromAudit (cuts := [(36516134946,5),(19332071442,5)]) (others := []) (by decide +kernel) (ball_cons s552 (ball_cons s553 ball_nil)) ball_nil
set_option maxRecDepth 100000 in
theorem s555 : No 3339 53700201650 8 :=
  fromAudit (cuts := [(53700198450,8)]) (others := []) (by decide +kernel) (ball_cons s554 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s556 : No 3339 57996217782 9 :=
  fromAudit (cuts := [(53700201650,9)]) (others := []) (by decide +kernel) (ball_cons s555 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s557 : No 3983 57996217782 9 :=
  fromAudit (cuts := [(57996214326,8),(53700201650,8),(55848206388,7),(53700198450,7),(57996217728,7),(57982062006,7),(40812153254,7),(23628088726,7),(40812153216,6),(23628088704,6),(40802191782,6),(55848209716,7),(36516137122,6),(19332072594,6),(36516134912,4),(21480079360,4),(38654705700,4),(19332071424,4),(36507222050,4),(38664142848,4),(36516137088,5),(19332072576,5),(36516134946,5),(19332071442,5)]) (others := [2443,3211,3339]) (by decide +kernel) (ball_cons s468 (ball_cons s527 (ball_cons s465 (ball_cons s526 (ball_cons s528 (ball_cons s529 (ball_cons s530 (ball_cons s531 (ball_cons s532 (ball_cons s533 (ball_cons s534 (ball_cons s535 (ball_cons s536 (ball_cons s537 (ball_cons s538 (ball_cons s539 (ball_cons s540 (ball_cons s541 (ball_cons s542 (ball_cons s543 (ball_cons s544 (ball_cons s545 (ball_cons s546 (ball_cons s547 ball_nil)))))))))))))))))))))))) (ball_cons s380 (ball_cons s551 (ball_cons s556 ball_nil)))
set_option maxRecDepth 100000 in
theorem s558 : No 3471 53700198450 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s559 : No 3471 45108166698 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s560 : No 3471 27924103194 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s561 : No 3471 62292230144 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s562 : No 3471 62277025850 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s563 : No 3471 45108166656 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s564 : No 3471 27924103168 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s565 : No 3471 45097156650 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s566 : No 3471 60144222264 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s567 : No 3471 60129542200 3 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s568 : No 3471 36516134946 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s569 : No 3471 19332071442 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s570 : No 3471 36516134912 3 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s571 : No 3471 19332071424 3 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s572 : No 3471 36507222050 3 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s573 : No 3471 62292230202 8 :=
  fromAudit (cuts := [(53700198450,7),(45108166698,6),(27924103194,6),(62292230144,6),(62277025850,6),(45108166656,5),(27924103168,5),(45097156650,5),(60144222264,5),(60129542200,4),(36516134946,5),(19332071442,5),(36516134912,4),(19332071424,4),(36507222050,4)]) (others := []) (by decide +kernel) (ball_cons s558 (ball_cons s559 (ball_cons s560 (ball_cons s561 (ball_cons s562 (ball_cons s563 (ball_cons s564 (ball_cons s565 (ball_cons s566 (ball_cons s567 (ball_cons s568 (ball_cons s569 (ball_cons s570 (ball_cons s571 (ball_cons s572 ball_nil))))))))))))))) ball_nil
set_option maxRecDepth 100000 in
theorem s574 : No 3467 62292230202 8 :=
  weaken (by decide +kernel) (by decide) s573
set_option maxRecDepth 100000 in
theorem s575 : No 3467 62292233914 9 :=
  fromAudit (cuts := [(62292230202,9)]) (others := []) (by decide +kernel) (ball_cons s574 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s576 : No 3467 66588250046 10 :=
  fromAudit (cuts := [(62292233914,10)]) (others := []) (by decide +kernel) (ball_cons s575 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s577 : No 3983 66588250046 10 :=
  fromAudit (cuts := [(57996217782,10)]) (others := [3467]) (by decide +kernel) (ball_cons s557 ball_nil) (ball_cons s576 ball_nil)
set_option maxRecDepth 100000 in
theorem s578 : No 3983 67628437438 10 :=
  fromAudit (cuts := [(66588250046,11)]) (others := []) (by decide +kernel) (ball_cons s577 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s579 : No 3983 32723558400 8 :=
  fromAudit (cuts := [(32220241920,9)]) (others := []) (by decide +kernel) (ball_cons s93 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s580 : No 3983 32723560320 9 :=
  fromAudit (cuts := [(32723558400,9)]) (others := []) (by decide +kernel) (ball_cons s579 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s581 : No 3983 32723560350 10 :=
  fromAudit (cuts := [(32723560320,10)]) (others := []) (by decide +kernel) (ball_cons s580 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s582 : No 3983 63265546298 9 :=
  transported [(28,27),(29,24),(29,11),(28,10),(27,9),(10,6),(24,35),(9,18),(18,34),(6,12),(12,33),(11,31),(10,25),(9,19),(6,13),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s329
set_option maxRecDepth 100000 in
theorem s583 : No 3983 63265550010 10 :=
  fromAudit (cuts := [(63265546298,10)]) (others := []) (by decide +kernel) (ball_cons s582 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s584 : No 3983 55848419328 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s585 : No 3983 57996435456 7 :=
  fromAudit (cuts := [(55848419328,7)]) (others := []) (by decide +kernel) (ball_cons s584 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s586 : No 3983 23628178816 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s587 : No 3983 57982283136 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s588 : No 3983 53700406400 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s589 : No 3983 53700403200 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s590 : No 3983 40812306432 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s591 : No 3983 23622411648 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s592 : No 3983 55848422656 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s593 : No 3983 19332146304 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s594 : No 3983 19332145152 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s595 : No 3983 38664290304 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s596 : No 1422 40812306432 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s597 : No 1422 40812153216 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s598 : No 1422 38664142848 3 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s599 : No 1422 40812308864 8 :=
  fromAudit (cuts := [(40812306432,7),(40812153216,7),(38664142848,4)]) (others := []) (by decide +kernel) (ball_cons s596 (ball_cons s597 (ball_cons s598 ball_nil))) ball_nil
set_option maxRecDepth 100000 in
theorem s600 : No 1422 57996438912 9 :=
  fromAudit (cuts := [(40812308864,9)]) (others := []) (by decide +kernel) (ball_cons s599 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s601 : No 2446 21480161280 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s602 : No 2446 23628177408 7 :=
  fromAudit (cuts := [(21480161280,5)]) (others := []) (by decide +kernel) (ball_cons s601 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s603 : No 2446 23628178816 8 :=
  fromAudit (cuts := [(23628177408,8)]) (others := []) (by decide +kernel) (ball_cons s602 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s604 : No 2446 57996438912 9 :=
  fromAudit (cuts := [(23628178816,9)]) (others := []) (by decide +kernel) (ball_cons s603 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s605 : No 3342 23622411648 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s606 : No 3342 19332071424 3 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s607 : No 3342 23628178816 8 :=
  fromAudit (cuts := [(23622411648,7),(19332071424,4)]) (others := []) (by decide +kernel) (ball_cons s605 (ball_cons s606 ball_nil)) ball_nil
set_option maxRecDepth 100000 in
theorem s608 : No 3342 57996438912 9 :=
  fromAudit (cuts := [(23628178816,9)]) (others := []) (by decide +kernel) (ball_cons s607 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s609 : No 3983 57996438912 9 :=
  fromAudit (cuts := [(57996435456,8),(40812308864,8),(23628178816,8),(55848419328,7),(23628177408,7),(57996217728,7),(57982283136,7),(53700406400,7),(53700403200,6),(40812306432,6),(40812153216,6),(23628088704,6),(23622411648,6),(55848422656,7),(19332146304,6),(36516134912,4),(21480079360,4),(23622410240,5),(19332071424,4),(38664142848,4),(19332145152,5),(36516137088,5),(19332072576,5),(38664290304,5)]) (others := [1422,2446,3342]) (by decide +kernel) (ball_cons s585 (ball_cons s186 (ball_cons s586 (ball_cons s584 (ball_cons s88 (ball_cons s528 (ball_cons s587 (ball_cons s588 (ball_cons s589 (ball_cons s590 (ball_cons s532 (ball_cons s533 (ball_cons s591 (ball_cons s592 (ball_cons s593 (ball_cons s538 (ball_cons s539 (ball_cons s89 (ball_cons s541 (ball_cons s543 (ball_cons s594 (ball_cons s544 (ball_cons s545 (ball_cons s595 ball_nil)))))))))))))))))))))))) (ball_cons s600 (ball_cons s604 (ball_cons s608 ball_nil)))
set_option maxRecDepth 100000 in
theorem s610 : No 3983 58902408576 9 :=
  fromAudit (cuts := [(57996438912,10)]) (others := []) (by decide +kernel) (ball_cons s609 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s611 : No 3983 58902408630 10 :=
  fromAudit (cuts := [(58902408576,10)]) (others := []) (by decide +kernel) (ball_cons s610 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s612 : No 3983 55834787892 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s613 : No 3983 21480161300 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s614 : No 3983 55848419380 8 :=
  fromAudit (cuts := [(55848419328,7),(55848206388,7),(55834787892,6),(21480161300,6),(38664142848,4)]) (others := []) (by decide +kernel) (ball_cons s584 (ball_cons s465 (ball_cons s612 (ball_cons s613 (ball_cons s543 ball_nil))))) ball_nil
set_option maxRecDepth 100000 in
theorem s615 : No 3983 30072225820 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s616 : No 3983 64440483840 7 :=
  fromAudit (cuts := [(55848419328,7)]) (others := []) (by decide +kernel) (ball_cons s584 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s617 : No 3983 64440238140 7 :=
  fromAudit (cuts := [(55848206388,7)]) (others := []) (by decide +kernel) (ball_cons s465 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s618 : No 3983 47256174592 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s619 : No 3983 30072111132 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s620 : No 3983 60129771576 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s621 : No 3983 47244820524 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s622 : No 3983 30064885788 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s623 : No 3983 64440483900 9 :=
  fromAudit (cuts := [(55848419380,9),(30072225820,8),(64440483840,8),(64440238140,8),(47256174592,5),(30072111132,6),(60129771576,6),(47244820524,6),(30064885788,6)]) (others := []) (by decide +kernel) (ball_cons s614 (ball_cons s615 (ball_cons s616 (ball_cons s617 (ball_cons s618 (ball_cons s619 (ball_cons s620 (ball_cons s621 (ball_cons s622 ball_nil))))))))) ball_nil
set_option maxRecDepth 100000 in
theorem s624 : No 3983 65447116860 9 :=
  fromAudit (cuts := [(64440483900,10)]) (others := []) (by decide +kernel) (ball_cons s623 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s625 : No 3983 53700403250 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s626 : No 3983 23628177430 7 :=
  fromAudit (cuts := [(23628177408,7)]) (others := []) (by decide +kernel) (ball_cons s88 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s627 : No 3983 57982279734 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s628 : No 3983 57996435510 9 :=
  fromAudit (cuts := [(55848419380,9),(53700403250,8),(23628177430,8),(57996435456,8),(57996214326,8),(57982279734,7),(36516134912,4)]) (others := []) (by decide +kernel) (ball_cons s614 (ball_cons s625 (ball_cons s626 (ball_cons s585 (ball_cons s468 (ball_cons s627 (ball_cons s538 ball_nil))))))) ball_nil
set_option maxRecDepth 100000 in
theorem s629 : No 3983 58902405174 9 :=
  fromAudit (cuts := [(57996435510,10)]) (others := []) (by decide +kernel) (ball_cons s628 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s630 : No 3983 58902187446 9 :=
  fromAudit (cuts := [(57996217782,10)]) (others := []) (by decide +kernel) (ball_cons s557 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s631 : No 3983 32723558430 9 :=
  fromAudit (cuts := [(32723558400,9)]) (others := []) (by decide +kernel) (ball_cons s579 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s632 : No 3983 56720834612 8 :=
  fromAudit (cuts := [(55848419380,9)]) (others := []) (by decide +kernel) (ball_cons s614 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s633 : No 3983 62277263418 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s634 : No 3983 62277267130 8 :=
  fromAudit (cuts := [(62277263418,8)]) (others := []) (by decide +kernel) (ball_cons s633 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s635 : No 3983 57982283190 8 :=
  transported [(29,35),(28,34),(26,32),(25,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s39
set_option maxRecDepth 100000 in
theorem s636 : No 3983 66572251070 9 :=
  fromAudit (cuts := [(62277267130,9),(57982283190,9)]) (others := []) (by decide +kernel) (ball_cons s634 (ball_cons s635 ball_nil)) ball_nil
set_option maxRecDepth 100000 in
theorem s637 : No 3983 67612438462 9 :=
  fromAudit (cuts := [(66572251070,10)]) (others := []) (by decide +kernel) (ball_cons s636 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s638 : No 3983 50176125824 8 :=
  fromAudit (cuts := [(49404373888,9)]) (others := []) (by decide +kernel) (ball_cons s187 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s639 : No 3983 50176125870 9 :=
  fromAudit (cuts := [(50176125824,9)]) (others := []) (by decide +kernel) (ball_cons s638 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s640 : No 3983 67628433470 8 :=
  fromAudit (cuts := [(66588246078,9)]) (others := []) (by decide +kernel) (ball_cons s469 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s641 : No 3983 62292230202 7 :=
  fromAudit (cuts := [(53700198450,7)]) (others := []) (by decide +kernel) (ball_cons s526 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s642 : No 3983 63265308730 7 :=
  fromAudit (cuts := [(62292230202,8)]) (others := []) (by decide +kernel) (ball_cons s641 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s643 : No 3983 63265312442 8 :=
  fromAudit (cuts := [(63265308730,8)]) (others := []) (by decide +kernel) (ball_cons s642 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s644 : No 3983 63250341946 7 :=
  fromAudit (cuts := [(62277263418,8)]) (others := []) (by decide +kernel) (ball_cons s633 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s645 : No 3983 63250345658 8 :=
  fromAudit (cuts := [(63250341946,8)]) (others := []) (by decide +kernel) (ball_cons s644 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s646 : No 3983 58888252854 8 :=
  fromAudit (cuts := [(57982283190,9)]) (others := []) (by decide +kernel) (ball_cons s635 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s647 : No 1935 55834787892 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s648 : No 1935 55848419380 8 :=
  fromAudit (cuts := [(55834787892,8)]) (others := []) (by decide +kernel) (ball_cons s647 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s649 : No 1935 57982279734 8 :=
  fromAudit (cuts := [(55834787892,8)]) (others := []) (by decide +kernel) (ball_cons s647 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s650 : No 1935 53700403250 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s651 : No 1935 40812306470 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s652 : No 1935 57996435456 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s653 : No 1935 57996214326 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s654 : No 1935 55848419328 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s655 : No 1935 40812306432 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s656 : No 1935 55848206388 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s657 : No 1935 53700198450 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s658 : No 1935 53687296050 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s659 : No 1935 40802344998 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s660 : No 1935 23628177408 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s661 : No 1935 23628177430 7 :=
  fromAudit (cuts := [(23628177408,7)]) (others := []) (by decide +kernel) (ball_cons s660 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s662 : No 1935 13312050 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s663 : No 1935 14377014 7 :=
  fromAudit (cuts := [(13312050,7)]) (others := []) (by decide +kernel) (ball_cons s662 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s664 : No 1935 38664290340 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s665 : No 1935 53700403200 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s666 : No 1935 40812150822 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s667 : No 1935 38664142848 3 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s668 : No 1935 57982058550 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s669 : No 1935 36507222050 3 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s670 : No 1935 36516134912 3 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s671 : No 1935 38654705700 3 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s672 : No 1935 38664290304 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s673 : No 1935 57996435510 10 :=
  fromAudit (cuts := [(55848419380,9),(57982279734,9),(55834787892,8),(53700403250,8),(40812306470,8),(57996435456,8),(57996214326,8),(55848419328,7),(40812306432,7),(55848206388,7),(53700198450,7),(53687296050,7),(40802344998,7),(23628177430,8),(14377014,8),(38664290340,6),(53700403200,6),(40812150822,6),(38664142848,4),(57982058550,6),(36507222050,4),(36516134912,4),(38654705700,4),(38664290304,5)]) (others := []) (by decide +kernel) (ball_cons s648 (ball_cons s649 (ball_cons s647 (ball_cons s650 (ball_cons s651 (ball_cons s652 (ball_cons s653 (ball_cons s654 (ball_cons s655 (ball_cons s656 (ball_cons s657 (ball_cons s658 (ball_cons s659 (ball_cons s661 (ball_cons s663 (ball_cons s664 (ball_cons s665 (ball_cons s666 (ball_cons s667 (ball_cons s668 (ball_cons s669 (ball_cons s670 (ball_cons s671 (ball_cons s672 ball_nil)))))))))))))))))))))))) ball_nil
set_option maxRecDepth 100000 in
theorem s674 : No 1935 58902405174 10 :=
  fromAudit (cuts := [(57996435510,11)]) (others := []) (by decide +kernel) (ball_cons s673 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s675 : No 1935 58902408630 11 :=
  fromAudit (cuts := [(58902405174,11)]) (others := []) (by decide +kernel) (ball_cons s674 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s676 : No 1935 67628691390 12 :=
  fromAudit (cuts := [(58902408630,12)]) (others := []) (by decide +kernel) (ball_cons s675 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s677 : No 2959 63265550010 10 :=
  weaken (by decide +kernel) (by decide) s583
set_option maxRecDepth 100000 in
theorem s678 : No 2959 67628437438 10 :=
  weaken (by decide +kernel) (by decide) s578
set_option maxRecDepth 100000 in
theorem s679 : No 2959 30072225792 7 :=
  transported [(31,33),(13,21),(16,22),(13,19),(14,20),(13,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s602
set_option maxRecDepth 100000 in
theorem s680 : No 2959 30541987840 7 :=
  fromAudit (cuts := [(30072225792,8)]) (others := []) (by decide +kernel) (ball_cons s679 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s681 : No 2959 56707203124 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s682 : No 2959 58888249398 8 :=
  fromAudit (cuts := [(56707203124,8)]) (others := []) (by decide +kernel) (ball_cons s681 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s683 : No 2959 67628691390 12 :=
  fromAudit (cuts := [(63265550010,11),(67628437438,11),(30541987840,8),(58888249398,9)]) (others := []) (by decide +kernel) (ball_cons s677 (ball_cons s678 (ball_cons s680 (ball_cons s682 ball_nil)))) ball_nil
set_option maxRecDepth 100000 in
theorem s684 : No 3471 27924209664 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s685 : No 3471 27924209690 8 :=
  fromAudit (cuts := [(27924209664,8)]) (others := []) (by decide +kernel) (ball_cons s684 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s686 : No 3471 62292467712 8 :=
  fromAudit (cuts := [(27924209664,8)]) (others := []) (by decide +kernel) (ball_cons s684 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s687 : No 3471 45097328682 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s688 : No 3471 25769902080 3 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s689 : No 3471 62277263418 8 :=
  fromAudit (cuts := [(45097328682,7),(25769902080,4)]) (others := []) (by decide +kernel) (ball_cons s687 (ball_cons s688 ball_nil)) ball_nil
set_option maxRecDepth 100000 in
theorem s690 : No 3471 45108338730 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s691 : No 3471 45108338688 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s692 : No 3471 27917393946 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s693 : No 3471 60144451640 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s694 : No 3471 53700403250 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s695 : No 3471 60129771520 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s696 : No 3471 10740080650 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s697 : No 3471 60144451584 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s698 : No 3471 25776193536 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s699 : No 3471 10740080640 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s700 : No 3471 60129771576 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s701 : No 3471 10737459210 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s702 : No 3471 62292467770 10 :=
  fromAudit (cuts := [(27924209690,9),(62292467712,9),(62292230202,9),(62277263418,9),(27924209664,8),(45108338730,8),(45108338688,7),(45097328682,7),(27917393946,7),(60144451640,7),(53700403250,8),(60129771520,5),(10740080650,6),(45108166698,6),(27924103194,6),(62292230144,6),(62277025850,6),(60144451584,6),(25776193536,5),(10740080640,5),(45108166656,5),(27924103168,5),(60129771576,6),(10737459210,5)]) (others := []) (by decide +kernel) (ball_cons s685 (ball_cons s686 (ball_cons s573 (ball_cons s689 (ball_cons s684 (ball_cons s690 (ball_cons s691 (ball_cons s687 (ball_cons s692 (ball_cons s693 (ball_cons s694 (ball_cons s695 (ball_cons s696 (ball_cons s559 (ball_cons s560 (ball_cons s561 (ball_cons s562 (ball_cons s697 (ball_cons s698 (ball_cons s699 (ball_cons s563 (ball_cons s564 (ball_cons s700 (ball_cons s701 ball_nil)))))))))))))))))))))))) ball_nil
set_option maxRecDepth 100000 in
theorem s703 : No 3471 63265546298 10 :=
  fromAudit (cuts := [(62292467770,11)]) (others := []) (by decide +kernel) (ball_cons s702 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s704 : No 3471 63265550010 11 :=
  fromAudit (cuts := [(63265546298,11)]) (others := []) (by decide +kernel) (ball_cons s703 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s705 : No 3471 67628691390 12 :=
  fromAudit (cuts := [(63265550010,12)]) (others := []) (by decide +kernel) (ball_cons s704 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s706 : No 3727 38664290304 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s707 : No 3727 21480161280 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s708 : No 3727 55848419328 7 :=
  fromAudit (cuts := [(38664290304,5),(21480161280,5)]) (others := []) (by decide +kernel) (ball_cons s706 (ball_cons s707 ball_nil)) ball_nil
set_option maxRecDepth 100000 in
theorem s709 : No 3727 56720834560 7 :=
  fromAudit (cuts := [(55848419328,8)]) (others := []) (by decide +kernel) (ball_cons s708 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s710 : No 3727 58902405120 8 :=
  fromAudit (cuts := [(56720834560,8)]) (others := []) (by decide +kernel) (ball_cons s709 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s711 : No 3727 58902408576 9 :=
  fromAudit (cuts := [(58902405120,9)]) (others := []) (by decide +kernel) (ball_cons s710 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s712 : No 3727 58902408630 10 :=
  fromAudit (cuts := [(58902408576,10)]) (others := []) (by decide +kernel) (ball_cons s711 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s713 : No 3727 32723558400 8 :=
  weaken (by decide +kernel) (by decide) s579
set_option maxRecDepth 100000 in
theorem s714 : No 3727 32723560320 9 :=
  fromAudit (cuts := [(32723558400,9)]) (others := []) (by decide +kernel) (ball_cons s713 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s715 : No 3727 32723560350 10 :=
  fromAudit (cuts := [(32723560320,10)]) (others := []) (by decide +kernel) (ball_cons s714 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s716 : No 3727 67628691328 10 :=
  fromAudit (cuts := [(58902408576,10)]) (others := []) (by decide +kernel) (ball_cons s711 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s717 : No 3727 56720834612 8 :=
  fromAudit (cuts := [(56720834560,8)]) (others := []) (by decide +kernel) (ball_cons s709 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s718 : No 3727 65447116860 9 :=
  fromAudit (cuts := [(56720834612,9)]) (others := []) (by decide +kernel) (ball_cons s717 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s719 : No 3727 67628687422 10 :=
  fromAudit (cuts := [(65447116860,10)]) (others := []) (by decide +kernel) (ball_cons s718 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s720 : No 3727 38664142884 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s721 : No 3727 21480079380 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s722 : No 3727 55848206388 7 :=
  fromAudit (cuts := [(38664142884,5),(21480079380,5)]) (others := []) (by decide +kernel) (ball_cons s720 (ball_cons s721 ball_nil)) ball_nil
set_option maxRecDepth 100000 in
theorem s723 : No 3727 56720621620 7 :=
  fromAudit (cuts := [(55848206388,8)]) (others := []) (by decide +kernel) (ball_cons s722 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s724 : No 3727 58902187446 9 :=
  fromAudit (cuts := [(56720621620,8)]) (others := []) (by decide +kernel) (ball_cons s723 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s725 : No 3727 67628437438 10 :=
  fromAudit (cuts := [(58902187446,10)]) (others := []) (by decide +kernel) (ball_cons s724 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s726 : No 3727 57996435456 8 :=
  fromAudit (cuts := [(55848419328,8)]) (others := []) (by decide +kernel) (ball_cons s708 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s727 : No 3727 57996438912 9 :=
  fromAudit (cuts := [(57996435456,9)]) (others := []) (by decide +kernel) (ball_cons s726 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s728 : No 3727 57996438966 10 :=
  fromAudit (cuts := [(57996438912,10)]) (others := []) (by decide +kernel) (ball_cons s727 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s729 : No 3727 66588503998 11 :=
  fromAudit (cuts := [(57996438966,11)]) (others := []) (by decide +kernel) (ball_cons s728 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s730 : No 3727 1056698302 11 :=
  weaken (by decide +kernel) (by decide) s205
set_option maxRecDepth 100000 in
theorem s731 : No 3727 30072225792 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s732 : No 3727 21480161300 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s733 : No 3727 30072111132 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s734 : No 3727 30064885788 5 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s735 : No 3727 21480079360 3 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s736 : No 3727 21474918420 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s737 : No 3727 30072111104 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s738 : No 3727 21474918400 3 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s739 : No 3727 12888096780 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s740 : No 3727 12888096768 3 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s741 : No 3727 12884951052 3 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s742 : No 3727 30064885760 3 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s743 : No 3727 25776193536 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s744 : No 3727 25769902080 3 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s745 : No 3727 30072225820 8 :=
  fromAudit (cuts := [(30072225792,7),(21480161300,6),(30072111132,6),(30064885788,6),(21480079360,4),(21474918420,5),(21480161280,5),(21480079380,5),(30072111104,5),(21474918400,4),(12888096780,5),(12888096768,4),(12884951052,4),(30064885760,4),(25776193536,5),(25769902080,4)]) (others := []) (by decide +kernel) (ball_cons s731 (ball_cons s732 (ball_cons s733 (ball_cons s734 (ball_cons s735 (ball_cons s736 (ball_cons s707 (ball_cons s721 (ball_cons s737 (ball_cons s738 (ball_cons s739 (ball_cons s740 (ball_cons s741 (ball_cons s742 (ball_cons s743 (ball_cons s744 ball_nil)))))))))))))))) ball_nil
set_option maxRecDepth 100000 in
theorem s746 : No 3727 30541987868 8 :=
  fromAudit (cuts := [(30072225820,9)]) (others := []) (by decide +kernel) (ball_cons s745 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s747 : No 3727 58902405174 9 :=
  fromAudit (cuts := [(56720834612,9)]) (others := []) (by decide +kernel) (ball_cons s717 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s748 : No 3727 65447116800 8 :=
  fromAudit (cuts := [(56720834560,8)]) (others := []) (by decide +kernel) (ball_cons s709 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s749 : No 3727 67628687360 9 :=
  fromAudit (cuts := [(65447116800,9)]) (others := []) (by decide +kernel) (ball_cons s748 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s750 : No 3727 65446871100 8 :=
  fromAudit (cuts := [(56720621620,8)]) (others := []) (by decide +kernel) (ball_cons s723 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s751 : No 3727 32723558430 9 :=
  weaken (by decide +kernel) (by decide) s631
set_option maxRecDepth 100000 in
theorem s752 : No 3727 63265546298 9 :=
  transported [(28,27),(29,24),(29,11),(28,10),(27,9),(10,6),(24,35),(9,18),(18,34),(6,12),(12,33),(11,31),(10,25),(9,19),(6,13),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s329
set_option maxRecDepth 100000 in
theorem s753 : No 3727 63265550010 10 :=
  fromAudit (cuts := [(63265546298,10)]) (others := []) (by decide +kernel) (ball_cons s752 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s754 : No 3727 41449843072 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s755 : No 3727 41449843110 8 :=
  fromAudit (cuts := [(41449843072,8)]) (others := []) (by decide +kernel) (ball_cons s754 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s756 : No 3727 50176125870 9 :=
  fromAudit (cuts := [(41449843110,9)]) (others := []) (by decide +kernel) (ball_cons s755 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s757 : No 3727 67628691390 12 :=
  fromAudit (cuts := [(58902408630,11),(32723560350,11),(67628691328,11),(67628687422,11),(67628437438,11),(66588503998,12),(1056698302,12),(56720834560,8),(30541987868,9),(58902408576,10),(32723560320,10),(58902405174,10),(67628687360,10),(58902187446,10),(65446871100,9),(65447116860,10),(32723558430,10),(32723558400,9),(56720834612,9),(65447116800,9),(58902405120,9),(56720621620,8),(63265550010,11),(50176125870,10)]) (others := []) checked757 (ball_cons s712 (ball_cons s715 (ball_cons s716 (ball_cons s719 (ball_cons s725 (ball_cons s729 (ball_cons s730 (ball_cons s709 (ball_cons s746 (ball_cons s711 (ball_cons s714 (ball_cons s747 (ball_cons s749 (ball_cons s724 (ball_cons s750 (ball_cons s718 (ball_cons s751 (ball_cons s713 (ball_cons s717 (ball_cons s748 (ball_cons s710 (ball_cons s723 (ball_cons s753 (ball_cons s756 ball_nil)))))))))))))))))))))))) ball_nil
set_option maxRecDepth 100000 in
theorem s758 : No 3855 36516134946 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s759 : No 3855 19332071442 4 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s760 : No 3855 53700198450 7 :=
  fromAudit (cuts := [(36516134946,5),(19332071442,5)]) (others := []) (by decide +kernel) (ball_cons s758 (ball_cons s759 ball_nil)) ball_nil
set_option maxRecDepth 100000 in
theorem s761 : No 3855 53700403250 8 :=
  fromAudit (cuts := [(53700198450,8)]) (others := []) (by decide +kernel) (ball_cons s760 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s762 : No 3855 27924209664 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s763 : No 3855 27924209690 8 :=
  fromAudit (cuts := [(27924209664,8)]) (others := []) (by decide +kernel) (ball_cons s762 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s764 : No 3855 62292467712 8 :=
  fromAudit (cuts := [(27924209664,8)]) (others := []) (by decide +kernel) (ball_cons s762 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s765 : No 3855 62292230202 8 :=
  fromAudit (cuts := [(53700198450,8)]) (others := []) (by decide +kernel) (ball_cons s760 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s766 : No 3271 45097328682 6 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s767 : No 3271 25769902080 3 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s768 : No 3271 62277263418 8 :=
  fromAudit (cuts := [(45097328682,7),(25769902080,4)]) (others := []) (by decide +kernel) (ball_cons s766 (ball_cons s767 ball_nil)) ball_nil
set_option maxRecDepth 100000 in
theorem s769 : No 3855 62277263418 8 :=
  transported [(34,35),(31,33),(5,16),(4,17),(3,13),(1,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s768
set_option maxRecDepth 100000 in
theorem s770 : No 3855 45108338730 7 :=
  fromAudit (cuts := []) (others := []) (by decide +kernel) ball_nil ball_nil
set_option maxRecDepth 100000 in
theorem s771 : No 3855 62292467770 10 :=
  fromAudit (cuts := [(53700403250,9),(27924209690,9),(62292467712,9),(62292230202,9),(62277263418,9),(45108338730,8)]) (others := []) (by decide +kernel) (ball_cons s761 (ball_cons s763 (ball_cons s764 (ball_cons s765 (ball_cons s769 (ball_cons s770 ball_nil)))))) ball_nil
set_option maxRecDepth 100000 in
theorem s772 : No 3855 63265546298 10 :=
  fromAudit (cuts := [(62292467770,11)]) (others := []) (by decide +kernel) (ball_cons s771 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s773 : No 3855 63265550010 11 :=
  fromAudit (cuts := [(63265546298,11)]) (others := []) (by decide +kernel) (ball_cons s772 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s774 : No 3855 67628691390 12 :=
  fromAudit (cuts := [(63265550010,12)]) (others := []) (by decide +kernel) (ball_cons s773 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s775 : No 3983 67628691390 12 :=
  fromAudit (cuts := [(67628691328,11),(67628687422,11),(67628437438,11),(66588503998,12),(1056698302,12),(32723560350,11),(63265550010,11),(58902408630,11),(32723558400,9),(65447116860,10),(58902408576,10),(63265546298,10),(58902405174,10),(58902187446,10),(67628687360,10),(32723560320,10),(32723558430,10),(56720834612,9),(67612438462,10),(50176125870,10),(67628433470,9),(63265312442,9),(63250345658,9),(58888252854,9)]) (others := [1935,2959,3471,3727,3855]) checked775 (ball_cons s524 (ball_cons s525 (ball_cons s578 (ball_cons s111 (ball_cons s112 (ball_cons s581 (ball_cons s583 (ball_cons s611 (ball_cons s579 (ball_cons s624 (ball_cons s610 (ball_cons s582 (ball_cons s629 (ball_cons s630 (ball_cons s523 (ball_cons s580 (ball_cons s631 (ball_cons s632 (ball_cons s637 (ball_cons s639 (ball_cons s640 (ball_cons s643 (ball_cons s645 (ball_cons s646 ball_nil)))))))))))))))))))))))) (ball_cons s676 (ball_cons s683 (ball_cons s705 (ball_cons s757 (ball_cons s774 ball_nil)))))
set_option maxRecDepth 100000 in
theorem s776 : No 4047 67628691390 12 :=
  weaken (by decide +kernel) (by decide) s775
set_option maxRecDepth 100000 in
theorem s777 : No 3983 62174761017 10 :=
  transported [(30,31),(24,25),(18,19),(12,13),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s772
set_option maxRecDepth 100000 in
theorem s778 : No 3983 64356335355 12 :=
  fromAudit (cuts := [(62174761017,11)]) (others := []) (by decide +kernel) (ball_cons s777 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s779 : No 3983 68719476735 13 :=
  fromAudit (cuts := [(64356335355,13)]) (others := []) (by decide +kernel) (ball_cons s778 ball_nil) ball_nil
set_option maxRecDepth 100000 in
theorem s780 : No 4047 68719476735 13 :=
  fromAudit (cuts := [(67628691390,13)]) (others := [3983]) (by decide +kernel) (ball_cons s776 ball_nil) (ball_cons s779 ball_nil)
set_option maxRecDepth 100000 in
theorem s781 : No 4095 68719476735 13 :=
  fromAudit (cuts := [(67662512127,13),(1073741823,13)]) (others := [4047]) (by decide +kernel) (ball_cons s522 (ball_cons s521 ball_nil)) (ball_cons s780 ball_nil)
end PEqualNP.Outside.V_meta_124934__k14_aux.Certificate
theorem PEqualNP.Outside.V_meta_124934__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 16372544360 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 16372544360 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  constructor
  · exact PEqualNP.Outside.V_meta_124934__k14_aux.Construction.upper
  · intro C hf _ _ rep
    by_contra! small
    apply PEqualNP.Outside.V_meta_124934__k14_aux.Lanes.refute_core
      (PEqualNP.Outside.V_meta_124934__k14_aux.Compact.finish PEqualNP.Outside.V_meta_124934__k14_aux.Certificate.s781) C _ (by omega) rep
    intro g hg
    exact hf g hg
