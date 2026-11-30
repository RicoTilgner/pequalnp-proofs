import Mathlib.Data.List.GetD
import Mathlib.Tactic.Convert
import PEqualNP.Defs



namespace PEqualNP.Outside.L_meta_100273

namespace Size4732

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

abbrev W := BitVec 126

def ops (x y : W) : List W := [x &&& y, x ||| y]

def sep (x : W) : BitVec 63 := ((x >>> 63) &&& ~~~x).setWidth 63

def cuts (ws : List W) : BitVec 63 := ws.foldr (fun w v => sep w ||| v) 0

def goal : W := (-1 : BitVec 63) ++ (0 : BitVec 63)

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

def rawInputs : List W :=
  [0x1ffff80c06030180c0603, 0xffffffe00000100804020100804, 0x1ff000000000000e070381c0e07038, 0x3fe000000000000070381c0e070381c0, 0x3fe0000003fe00000241209048241209, 0x1ff007fc0000001088442211088442, 0xff8000000ffa412090482412090, 0x1ff004924924924924924]

def inputs : List W := rawInputs

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 63) (w : W) : Prop :=
  w.getLsbD (63 + i.val) = true ∧ w.getLsbD i.val = false

theorem ops_differs (i : Fin 63) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  have h₁ : 63 + i.val < 126 := by omega
  have h₂ : i.val < 126 := by omega
  rcases hz with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, h₁, h₂, decide_true, Bool.true_and] <;>
    cases a.getLsbD (63 + i.val) <;> cases a.getLsbD i.val <;>
    cases b.getLsbD (63 + i.val) <;> cases b.getLsbD i.val <;> simp

theorem goal_differs : ∀ i : Fin 63, differs i goal := by
  unfold differs
  decide

theorem cuts_spec (ws : List W) (i : Fin 63) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hi : i.val < 126 := by omega
    simp [sep, i.isLt, differs, hi, Nat.add_comm]

theorem cuts_full {k : ℕ} {ws : List W} (h : live basicOps goal k ws.toFinset) :
    cuts ws = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (goal_differs ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 63)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp [basicOps, ops, BitVec.and_comm, BitVec.or_comm, or_comm, or_left_comm, or_assoc]

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def oldPossible (w : List W) (z : W) : Bool :=
  z == 0 || z == BitVec.allOnes 126 || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))

private def bit (k : Fin 126) (z : W) : Bool := z[k.val]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 126) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

private theorem read_wire (w : List W) (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ w := by
  by_cases h : i < w.length
  · exact Or.inr (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt h)]

private theorem oldAtom {ws : List W} {x : W} (hx : x = 0 ∨ x ∈ ws) : oldPossible ws x := by
  rcases hx with rfl | hx
  · simp [oldPossible]
  · simp only [oldPossible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    exact .inr ⟨x, hx, .inl rfl⟩

private theorem oldPair {ws : List W} {x y : W} (hx : x = 0 ∨ x ∈ ws) (hy : y = 0 ∨ y ∈ ws) :
    oldPossible ws (x &&& y) ∧ oldPossible ws (x ||| y) := by
  rcases hx with rfl | hx
  · simpa [oldPossible] using oldAtom hy
  rcases hy with rfl | hy
  · simpa [oldPossible] using oldAtom (.inr hx)
  · simp only [oldPossible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    constructor
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inl rfl⟩⟩
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inr rfl⟩⟩

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def legal (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

set_option maxRecDepth 2000 in
private theorem gate_table (w ws : List W) (hw : w ⊆ ws) (g : Gate) (hg : legal g) :
    ∃ z, oldPossible ws z ∧ ∀ k, step (w.map (bit k)) g = (w ++ [z]).map (bit k) := by
  have mem (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ ws :=
    (read_wire w i).imp_right (fun h => hw h)
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at hlen
  cases args with
  | nil =>
    rcases hop with rfl | rfl
    · exact ⟨BitVec.allOnes 126, by simp [oldPossible], by simp [step, GateOp.eval, bit]; decide⟩
    · exact ⟨0, by simp [oldPossible], by simp [step, GateOp.eval, bit]⟩
  | cons i tail =>
    cases tail with
    | nil =>
      rcases hop with rfl | rfl
      · exact ⟨_, oldAtom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
      · exact ⟨_, oldAtom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
    | cons j tail =>
      cases tail with
      | cons => simp at hlen
      | nil =>
        rcases hop with rfl | rfl
        · exact ⟨_, (oldPair (mem i) (mem j)).1,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩
        · exact ⟨_, (oldPair (mem i) (mem j)).2,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩


def represents (available : Finset W) (w : List W) : Prop :=
  ∀ u ∈ w, u = 0 ∨ u = BitVec.allOnes 126 ∨ u ∈ available

theorem classifyOld {available : Finset W} {ws : List W} (hw : represents available ws)
    {z : W} (hz : oldPossible ws z) :
    z = 0 ∨ z = BitVec.allOnes 126 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOps a b := by
  have lift {t : W} (h : t = 0 ∨ t = BitVec.allOnes 126 ∨ t ∈ available) :
      t = 0 ∨ t = BitVec.allOnes 126 ∨ t ∈ available ∨
        ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ t ∈ basicOps a b :=
    h.imp_right (Or.imp_right Or.inl)
  simp only [oldPossible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hz
  rcases hz with ((h | h) | ⟨x, hx, h | ⟨y, hy, h | h⟩⟩)
  · exact .inl h
  · exact .inr (.inl h)
  · subst z; exact lift (hw _ hx)
  · subst z
    rcases hw _ hx with rfl | rfl | hu
    · left; simp
    · rw [BitVec.allOnes_and]; exact lift (hw _ hy)
    rcases hw _ hy with rfl | rfl | hv
    · left; simp
    · rw [BitVec.and_allOnes]; exact .inr (.inr (.inl hu))
    by_cases h : x = y
    · subst h; rw [BitVec.and_self]; exact .inr (.inr (.inl hu))
    · exact .inr (.inr (.inr ⟨x, hu, y, hv, h, by simp [basicOps, ops]⟩))
  · subst z
    rcases hw _ hx with rfl | rfl | hu
    · rw [show (0 : W) ||| y = y by ext i hi; simp]; exact lift (hw _ hy)
    · right; left; exact BitVec.allOnes_or
    rcases hw _ hy with rfl | rfl | hv
    · rw [show x ||| (0 : W) = x by ext i hi; simp]; exact .inr (.inr (.inl hu))
    · right; left; exact BitVec.or_allOnes
    by_cases h : x = y
    · subst h; rw [BitVec.or_self]; exact .inr (.inr (.inl hu))
    · exact .inr (.inr (.inr ⟨x, hu, y, hv, h, by simp [basicOps, ops]⟩))

private theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : represents av w)
    (more : ∀ a : W, ∃ b ∈ av, a ≠ b)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k goal) :
    build basicOps goal gs.length av := by
  induction gs generalizing w av with
  | nil =>
    have hval : w.getD out 0 = goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i, hi⟩
    have hr := read_wire w out
    rw [hval] at hr
    rcases hr with hz | hm
    · exact False.elim ((by decide : goal ≠ (0 : W)) hz)
    · rcases hw _ hm with h | h | h
      · exact False.elim ((by decide : goal ≠ (0 : W)) h)
      · exact False.elim ((by decide : goal ≠ BitVec.allOnes 126) h)
      · exact h
  | cons g gs ih =>
    obtain ⟨z, hz, hstep⟩ := gate_table w w (fun _ h => h) g (hg g (by simp))
    have fn := ih (fun g' h => hg g' (by simp [h])) (w ++ [z])
    have he' : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k; simpa only [List.foldl_cons, hstep] using he k
    have appendOK (h : z = 0 ∨ z = BitVec.allOnes 126 ∨ z ∈ av) : represents av (w ++ [z]) := by
      intro u hu
      rcases List.mem_append.mp hu with old | fresh
      · exact hw _ old
      · have eq : u = z := List.mem_singleton.mp fresh
        exact eq ▸ h
    rcases classifyOld hw hz with h | h | h | ⟨a, ha, b, hb, hab, hop⟩
    · exact Or.inl (fn av (appendOK (.inl h)) more he')
    · exact Or.inl (fn av (appendOK (.inr (.inl h))) more he')
    · exact Or.inl (fn av (appendOK (.inr (.inr h))) more he')
    · refine Or.inr ⟨a, ha, b, hb, hab, z, hop, fn (insert z av) ?_ (fun a => by obtain ⟨b,hb,hne⟩ := more a; exact ⟨b, Finset.mem_insert_of_mem hb, hne⟩) he'⟩
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact (hw _ hu).imp_right (Or.imp_right (Finset.mem_insert_of_mem ·))
      · simp_all

def dispatch (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    let v := sep w ||| base
    (!(w == a || w == b || r.contains w)) && (
    ((v == -1) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r)))

def optimized : ℕ → ℕ → List W → Bool
  | 0, _, ws => ws == [goal]
  | k + 1, extra, ws => ws == [goal] ||
    (pairs ws).any (fun (a, b, r) => dispatch extra (optimized k) a b r)

theorem dispatch_complete {k extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (hk : kept ∈ keepChoices a b r)
    (hnew : z ∉ a :: b :: r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatch extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simpa [and_assoc] using hnew
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

theorem optimized_complete (n : ℕ) (ws : List W) (extra : ℕ) (hn : ws.Nodup)
    (room : extra + ws.length = n + 1) (h : live basicOps goal n ws.toFinset) :
    optimized n extra ws = true := by
  induction n generalizing ws extra with
  | zero => simp [optimized, singleton_list hn h]
  | succ k ih =>
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · simp [optimized, singleton_list hn done]
    · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      have go {a b : W} (perm : ws.Perm (a :: b :: r))
          (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
          dispatch extra (optimized k) a b r = true := by
        obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
        have hznew : z ∉ kept := by
          intro hu
          apply hout
          rw [hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl : live basicOps goal k (z :: kept).toFinset := by
          simpa [hfin] using tail
        have hc := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        apply dispatch_complete (k := k) (extra := extra) (optimized k) hop hk (by
          intro hm
          exact hout (List.mem_toFinset.mpr (perm.mem_iff.mpr hm))) (by omega) (by omega) (cuts_full hl)
        apply ih _ _ hnd _ hl
        simp; omega
      simp only [optimized, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def A (u : Fin 4) (v : Fin 4) : Bool := (4732 : ℕ).testBit (4*u.val + v.val)
def posL : List (Fin 4 × Fin 4) := [(0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (2, 1), (3, 0)]
def negL : List (Fin 4 × Fin 4) := [(0, 0), (0, 1), (1, 3), (2, 0), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3)]
def samp (k : Fin 126) : Fin 4 × Fin 4 :=
  if k.val < 63 then negL.getD (k.val % 9) (0,0) else posL.getD ((k.val-63)/9) (0,0)
theorem input_rows : ∀ k : Fin 126,
    rawInputs.map (bit k) = PEqualNP.Represents.oneEach (samp k).1 (samp k).2 := by
  decide +kernel

theorem goal_rows : ∀ k : Fin 126, bit k goal = A (samp k).1 (samp k).2 := by
  decide +kernel

theorem rows_eval (C : Circuit) (hr : PEqualNP.Represents.Represents A C) (k : Fin 126) :
    (C.gates.foldl step (rawInputs.map (bit k))).getD C.output false = bit k goal := by
  rw [input_rows k, goal_rows k]
  exact hr (samp k).1 (samp k).2

theorem initial_rep : represents inputs.toFinset rawInputs := by
  intro u hu
  exact .inr (.inr (List.mem_toFinset.mpr hu))

theorem get_build (C : Circuit) (hg : Monotone2 C) (hr : PEqualNP.Represents.Represents A C) :
    build basicOps goal C.gates.length inputs.toFinset :=
  compile C.gates C.output hg rawInputs inputs.toFinset initial_rep (fun a => by
    let l := rawInputs.getD 0 0
    let r := rawInputs.getD 1 0
    have dl : l ∈ inputs.toFinset := by decide +kernel
    have dr : r ∈ inputs.toFinset := by decide +kernel
    have ne : l ≠ r := by decide +kernel
    by_cases h : a = l
    · exact ⟨r,dr,h ▸ ne⟩
    · exact ⟨l,dl,h⟩) (rows_eval C hr)

theorem extend_live {m n : ℕ} {s : Finset W} (le : m ≤ n) (h : live basicOps goal m s) :
    live basicOps goal n s := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem inputs_nodup : inputs.Nodup := by decide +kernel

end Size4732

namespace Size4732

def putWire (x : W) : List W → List W
  | [] => [x]
  | y :: ys => if x.toNat ≤ y.toNat then x :: y :: ys else y :: putWire x ys

theorem put_perm (x : W) (xs : List W) : (putWire x xs).Perm (x :: xs) := by
  induction xs with
  | nil => exact .refl _
  | cons y ys ih =>
    simp only [putWire]
    split
    · exact .refl _
    · exact (ih.cons y).trans (.swap _ _ _)

def canon : List W → List W
  | [] => []
  | x :: xs => putWire x (canon xs)

theorem canon_perm (xs : List W) : (canon xs).Perm xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact (put_perm x _).trans (ih.cons x)

theorem canon_set (ws : List W) : (canon ws).toFinset = ws.toFinset := by
  ext x
  exact (List.mem_toFinset.trans (canon_perm ws).mem_iff).trans List.mem_toFinset.symm

def passes (oracle : ℕ → ℕ → List W → Bool) (k extra : ℕ) (ws : List W) : Bool :=
  ws == [goal] || (pairs ws).any (fun (a,b,r) => dispatch extra (oracle k) a b r)

theorem passes_complete (oracle : ℕ → ℕ → List W → Bool) (k extra : ℕ) (ws : List W)
    (hn : ws.Nodup) (room : extra + ws.length = k + 2)
    (nextOK : ∀ w e, w.Nodup → e + w.length = k + 1 → live basicOps goal k w.toFinset → oracle k e w = true)
    (h : live basicOps goal (k+1) ws.toFinset) : passes oracle k extra ws = true := by
  unfold passes
  rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
  · simp [singleton_list hn done]
  · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
    have go {a b : W} (perm : ws.Perm (a :: b :: r))
        (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
        dispatch extra (oracle k) a b r = true := by
      obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
      have hznew : z ∉ kept := by
        intro hu
        apply hout
        rw [hset]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
      have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
      have hl : live basicOps goal k (z :: kept).toFinset := by
        simpa [hfin] using tail
      have hc := live_card hl
      rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
      have len := perm.length_eq
      simp only [List.length_cons] at len
      apply dispatch_complete (k := k) (extra := extra) (oracle k) hop hk (by
        intro hm
        exact hout (List.mem_toFinset.mpr (perm.mem_iff.mpr hm))) (by omega) (by omega) (cuts_full hl)
      apply nextOK _ _ hnd _ hl
      simp; omega
    simp only [Bool.or_eq_true, List.any_eq_true]
    right
    rcases hm with direct | swap
    · exact ⟨(a, b, r), direct, go hp hs hz⟩
    · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def loses (k : ℕ) (w : List W) : Prop := ¬live basicOps goal k w.toFinset

def avoid (kids : List (List W)) (_ _ : ℕ) (w : List W) : Bool :=
  !(kids.contains (canon w))

theorem certify (k : ℕ) (ws : List W) (kids : List (List W))
    (hkids : ∀ c ∈ kids, loses k c)
    (hroom : k+2-ws.length + ws.length = k+2) (hnd : ws.Nodup)
    (hcheck : passes (avoid kids) k (k+2-ws.length) ws = false) : loses (k+1) ws := by
  intro h
  have hx := passes_complete (avoid kids) k (k+2-ws.length) ws hnd hroom (fun w e _ _ hw => by
    by_cases hm : canon w ∈ kids
    · exact False.elim (hkids _ hm (by simpa only [canon_set] using hw))
    · simp [avoid, hm]) h
  rw [hcheck] at hx
  contradiction

theorem leaf (k : ℕ) (ws : List W) (hroom : k+1-ws.length + ws.length = k+1)
    (hnd : ws.Nodup) (hcheck : optimized k (k+1-ws.length) ws = false) : loses k ws := by
  intro h
  have hx := optimized_complete k ws _ hnd hroom h
  rw [hcheck] at hx
  contradiction

end Size4732

namespace Size4732

theorem noKids (k : ℕ) : ∀ z ∈ ([] : List (List W)), loses k z := by simp

theorem moreKids {k : ℕ} {z : List W} {zs : List (List W)} (h : loses k z)
    (hs : ∀ v ∈ zs, loses k v) : ∀ v ∈ z :: zs, loses k v := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact h
  · exact hs v hv

theorem initialLoss (roots : List (List W))
    (hr : ∀ w ∈ roots, loses 9 w)
    (hcov : inputs.sublists.all (fun w => decide (10 < w.length) || (cuts w != -1) || roots.contains (canon w)) = true) :
    ¬(∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 9 ∧
      PEqualNP.Represents.Represents (fun (u : Fin 4) (v : Fin 4) => (4732 : ℕ).testBit (4 * u.val + v.val)) C) := by
  rintro ⟨C,hg,hs,hrep⟩
  obtain ⟨S,hsub,hl⟩ := compress (get_build C hg hrep)
  have full := extend_live hs hl
  let l := inputs.filter (fun w => decide (w ∈ S))
  have eq : l.toFinset = S := by
    ext v
    simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨List.mem_toFinset.mp (hsub h),h⟩
  have hlive : live basicOps goal 9 l.toFinset := eq ▸ full
  have hrow := List.all_eq_true.mp hcov l (List.mem_sublists.mpr List.filter_sublist)
  have hnd : l.Nodup := inputs_nodup.filter _
  have bound := live_card hlive
  rw [List.toFinset_card_of_nodup hnd] at bound
  have fits : decide (10 < l.length) = false := by simp; omega
  have hc := cuts_full hlive
  have hm : canon l ∈ roots := by simpa [fits,hc] using hrow
  exact hr _ hm (by simpa only [canon_set] using hlive)

end Size4732

namespace Size4732
def w0 : W := 0x0
def w1 : W := 0x40201008040201
def w2 : W := 0x80402010080402
def w4 : W := 0xff8000000000000000
def w8 : W := 0x1ff000000000000000000
def w12 : W := 0x1ffff8000000000000000
def w15 : W := 0x1ffff80c06030180c0603
def w16 : W := 0x3fe00000000000000000000
def w31 : W := 0x3ffffff80c06030180c0603
def w32 : W := 0x7fc0000000000000000000000
def w47 : W := 0x7fc01ffff80c06030180c0603
def w64 : W := 0xff8000000000000000000000000
def w68 : W := 0xff8000000ff8000000000000000
def w79 : W := 0xff80001ffff80c06030180c0603
def w128 : W := 0x100804020100804
def w136 : W := 0x1ff000100804020100804
def w240 : W := 0xffffffe00000100804020100804
def w244 : W := 0xffffffe00ff8100804020100804
def w248 : W := 0xfffffffff000100804020100804
def w255 : W := 0xfffffffffff81c0e070381c0e07
def w256 : W := 0x201008040201008
def w271 : W := 0x1ffff82c160b0582c160b
def w512 : W := 0x1ff000000000000000000000000000
def w527 : W := 0x1ff0000001ffff80c06030180c0603
def w544 : W := 0x1ff007fc0000000000000000000000
def w752 : W := 0x1ffffffffe00000100804020100804
def w768 : W := 0x1ff000000000000201008040201008
def w1024 : W := 0x402010080402010
def w1536 : W := 0x1ff000000000000402010080402010
def w2048 : W := 0x804020100804020
def w2056 : W := 0x1ff000804020100804020
def w2288 : W := 0xffffffe00000904824120904824
def w2560 : W := 0x1ff000000000000804020100804020
def w3840 : W := 0x1ff000000000000e070381c0e07038
def w3841 : W := 0x1ff000000000000e472391c8e47239
def w3844 : W := 0x1ff000000000ff8e070381c0e07038
def w3848 : W := 0x1ff0000001ff000e070381c0e07038
def w3855 : W := 0x1ff0000001ffff8ec763b1d8ec763b
def w3856 : W := 0x1ff00003fe00000e070381c0e07038
def w3872 : W := 0x1ff007fc0000000e070381c0e07038
def w3904 : W := 0x1ffff8000000000e070381c0e07038
def w3968 : W := 0x1ff000000000000f0783c1e0f0783c
def w4080 : W := 0x1ffffffffe00000f0783c1e0f0783c
def w4096 : W := 0x3fe00000000000000000000000000000
def w4111 : W := 0x3fe000000001ffff80c06030180c0603
def w4112 : W := 0x3fe0000003fe00000000000000000000
def w4336 : W := 0x3fe00ffffffe00000100804020100804
def w4369 : W := 0x3fe0000003fe00000241209048241209
def w4371 : W := 0x3fe0000003fe000002c160b0582c160b
def w4373 : W := 0x3fe0000003fe00ff8241209048241209
def w4377 : W := 0x3fe0000003ffff000241209048241209
def w4383 : W := 0x3fe0000003ffffff82c160b0582c160b
def w4401 : W := 0x3fe00007fffe00000241209048241209
def w4433 : W := 0x3fe00ff803fe00000241209048241209
def w4593 : W := 0x3fe00ffffffe00000341a0d068341a0d
def w4607 : W := 0x3fe00fffffffffff83c1e0f0783c1e0f
def w4881 : W := 0x3ffff00003fe00000241209048241209
def w5393 : W := 0x3fe0000003fe000006432190c8643219
def w6417 : W := 0x3fe0000003fe00000a45229148a45229
def w7936 : W := 0x3ffff000000000000e070381c0e07038
def w7953 : W := 0x3ffff00003fe00000e472391c8e47239
def w7967 : W := 0x3ffff00003ffffff8ec763b1d8ec763b
def w8177 : W := 0x3ffffffffffe00000f47a3d1e8f47a3d
def w8192 : W := 0x1008040201008040
def w8207 : W := 0x1ffff90c86432190c8643
def w8738 : W := 0x1ff007fc0000001088442211088442
def w8739 : W := 0x1ff007fc00000010c86432190c8643
def w8742 : W := 0x1ff007fc0000ff9088442211088442
def w8746 : W := 0x1ff007fc01ff001088442211088442
def w8751 : W := 0x1ff007fc01ffff90c86432190c8643
def w8754 : W := 0x1ff007fffe00001088442211088442
def w8802 : W := 0x1ffffffc0000001088442211088442
def w8946 : W := 0x1ffffffffe00001188c46231188c46
def w8959 : W := 0x1fffffffffffff91c8e472391c8e47
def w12066 : W := 0x1ff007fc0000001e8f47a3d1e8f47a
def w12079 : W := 0x1ff007fc01ffff9ecf67b3d9ecf67b
def w12288 : W := 0x3fe00000000000001008040201008040
def w12834 : W := 0x3ffff007fc0000001088442211088442
def w13107 : W := 0x3ffff007fffe000012c964b2592c964b
def w13119 : W := 0x3ffff007ffffffff92c964b2592c964b
def w16179 : W := 0x3ffff007fffe00001ecf67b3d9ecf67b
def w16384 : W := 0x2010080402010080
def w17476 : W := 0xff8000000ffa412090482412090
def w17484 : W := 0xff80001ffffa412090482412090
def w17487 : W := 0xff80001ffffa4d269349a4d2693
def w17492 : W := 0xff803fe00ffa412090482412090
def w17508 : W := 0xffffc0000ffa412090482412090
def w17652 : W := 0xffffffe00ffa5128944a2512894
def w17732 : W := 0xff8000000ffa6130984c2613098
def w17988 : W := 0x1ffff8000000ffa412090482412090
def w19524 : W := 0xff8000000ffac160b0582c160b0
def w20224 : W := 0x1ff000000000002e170b85c2e170b8
def w20292 : W := 0x1ffff8000000ffae170b85c2e170b8
def w20303 : W := 0x1ffff80001ffffaed76bb5daed76bb
def w20468 : W := 0x1ffffffffe00ffaf178bc5e2f178bc
def w20480 : W := 0x3fe00000000000002010080402010080
def w21572 : W := 0x3fe00ff8000000ffa412090482412090
def w21845 : W := 0x3fe00ff803fe00ffa6532994ca653299
def w21855 : W := 0x3fe00ff803ffffffa6d369b4da6d369b
def w24405 : W := 0x3ffffff803fe00ffae572b95cae572b9
def w25122 : W := 0x1ff007fc00000030984c26130984c2
def w25668 : W := 0xff8000000ffb41a0d068341a0d0
def w26214 : W := 0x1ffffffc0000ffb49a4d269349a4d2
def w26223 : W := 0x1ffffffc01ffffb4da6d369b4da6d3
def w28518 : W := 0x1ffffffc0000ffbe9f4fa7d3e9f4fa
def w32768 : W := 0x4020100804020100
def w32776 : W := 0x1ff004020100804020100
def w33008 : W := 0xffffffe00004120904824120904
def w34952 : W := 0x1ff004924924924924924
def w34956 : W := 0x1ffffc924924924924924
def w34959 : W := 0x1ffffc9e4f2793c9e4f27
def w34968 : W := 0x3ffff004924924924924924
def w34984 : W := 0x7fc01ff004924924924924924
def w35016 : W := 0xff80001ff004924924924924924
def w35064 : W := 0xfffffffff004924924924924924
def w35071 : W := 0xfffffffffffc9e4f2793c9e4f27
def w35208 : W := 0x1ff004b2592c964b2592c
def w35464 : W := 0x1ff0000001ff004924924924924924
def w35976 : W := 0x1ff004d269349a4d26934
def w36608 : W := 0x1ff000000000004e271389c4e27138
def w36744 : W := 0x1ff0000001ff004f2793c9e4f2793c
def w36751 : W := 0x1ff0000001ffffcfe7f3f9fcfe7f3f
def w36856 : W := 0x1fffffffffff004f2793c9e4f2793c
def w36864 : W := 0x3fe00000000000004020100804020100
def w39048 : W := 0x3fe000000001ff004924924924924924
def w39321 : W := 0x3fe0000003ffff004b65b2d96cb65b2d
def w39327 : W := 0x3fe0000003ffffffcbe5f2f97cbe5f2f
def w39417 : W := 0x3fe00fffffffff004b65b2d96cb65b2d
def w40857 : W := 0x3ffff00003ffff004f67b3d9ecf67b3d
def w41506 : W := 0x1ff007fc00000050a8542a150a8542
def w43144 : W := 0x1ff00592c964b2592c964
def w43690 : W := 0x1ff007fc01ff0059acd66b359acd66
def w43695 : W := 0x1ff007fc01ffffd9ecf67b3d9ecf67
def w43770 : W := 0x1fffffffffff0059acd66b359acd66
def w44970 : W := 0x1ff007fc01ff005fafd7ebf5fafd7e
def w50244 : W := 0xff8000000ffe432190c86432190
def w51336 : W := 0x1ff0069349a4d269349a4
def w52428 : W := 0xff80001ffffed369b4da6d369b4
def w52476 : W := 0xfffffffffffed369b4da6d369b4
def w53196 : W := 0x1ffff80001ffffef379bcde6f379bc
def w61440 : W := 0x3fe000000000000070381c0e070381c0
def w61442 : W := 0x3fe000000000000070b85c2e170b85c2
def w61444 : W := 0x3fe00000000000fff0381c0e070381c0
def w61448 : W := 0x3fe000000001ff0070381c0e070381c0
def w61455 : W := 0x3fe000000001fffff0f87c3e1f0f87c3
def w61456 : W := 0x3fe0000003fe000070381c0e070381c0
def w61472 : W := 0x3fe00007fc00000070381c0e070381c0
def w61504 : W := 0x3fe00ff80000000070381c0e070381c0
def w61568 : W := 0x3fe000000000000071389c4e271389c4
def w61680 : W := 0x3fe00ffffffe000071389c4e271389c4
def w61713 : W := 0x3fe0000003fe000072793c9e4f2793c9
def w61727 : W := 0x3fe0000003fffffff2f97cbe5f2f97cb
def w61952 : W := 0x3ffff0000000000070381c0e070381c0
def w61986 : W := 0x3ffff007fc00000070b85c2e170b85c2
def w61999 : W := 0x3ffff007fc01fffff0f87c3e1f0f87c3
def w62194 : W := 0x3ffffffffffe000071b8dc6e371b8dc6
def w62259 : W := 0x3ffff007fffe000072f97cbe5f2f97cb
def w62464 : W := 0x3fe0000000000000743a1d0e8743a1d0
def w62532 : W := 0x3fe00ff8000000fff43a1d0e8743a1d0
def w62543 : W := 0x3fe00ff80001fffff4fa7d3e9f4fa7d3
def w62708 : W := 0x3fe00ffffffe00fff53a9d4ea753a9d4
def w62805 : W := 0x3fe00ff803fe00fff67b3d9ecf67b3d9
def w63078 : W := 0x3ffffffffc0000fff4ba5d2e974ba5d2
def w63488 : W := 0x3fe0000000000000783c1e0f0783c1e0
def w63624 : W := 0x3fe000000001ff00793c9e4f2793c9e4
def w63631 : W := 0x3fe000000001fffff9fcfe7f3f9fcfe7
def w63736 : W := 0x3fe00fffffffff00793c9e4f2793c9e4
def w63897 : W := 0x3fe0000003ffff007b7dbedf6fb7dbed
def w64170 : W := 0x3ffff007fc01ff0079bcde6f379bcde6
def w64716 : W := 0x3fe00ff80001fffffd3e9f4fa7d3e9f4
def w65280 : W := 0x3ffff000000000007e3f1f8fc7e3f1f8
def w65297 : W := 0x3ffff00003fe00007e7f3f9fcfe7f3f9
def w65314 : W := 0x3ffff007fc0000007ebf5fafd7ebf5fa
def w65348 : W := 0x3ffffff8000000fffe3f1f8fc7e3f1f8
def w65416 : W := 0x3ffff0000001ff007f3f9fcfe7f3f9fc
def s7x0 : List W := [w15, w17484, w240, w3840, w8738, w61440, w4369]
def s7x1 : List W := [w8, w15, w17484, w240, w3840, w8738, w61440, w4369]
def s7x2 : List W := [w15, w17476, w17484, w240, w3840, w8738, w61440, w4369]
def s7x3 : List W := [w15, w17476, w248, w3840, w8738, w61440, w4369]
def s7x4 : List W := [w8, w15, w17476, w248, w3840, w8738, w61440, w4369]
def s7x5 : List W := [w15, w17476, w240, w248, w3840, w8738, w61440, w4369]
def s7x6 : List W := [w15, w17476, w240, w3848, w8738, w61440, w4369]
def s7x7 : List W := [w8, w15, w17476, w240, w3848, w8738, w61440, w4369]
def s7x8 : List W := [w15, w17476, w240, w3840, w3848, w8738, w61440, w4369]
def s7x9 : List W := [w8, w15, w17476, w240, w3840, w8746, w61440, w4369]
def s7x10 : List W := [w15, w17476, w240, w3840, w8738, w61448, w4369]
def s7x11 : List W := [w8, w15, w17476, w240, w3840, w8738, w61448, w4369]
def s7x12 : List W := [w15, w17476, w240, w3840, w8738, w61440, w61448, w4369]
def s7x13 : List W := [w8, w15, w17476, w240, w3840, w8738, w61440, w4377]
def s7x14 : List W := [w4, w8, w17476, w240, w3840, w8738, w61440, w4369]
def s7x15 : List W := [w8, w17476, w240, w255, w3840, w8738, w61440, w4369]
def s7x16 : List W := [w8, w17476, w240, w3840, w8751, w61440, w4369]
def s7x17 : List W := [w8, w15, w17476, w240, w3840, w8751, w61440, w4369]
def s7x18 : List W := [w8, w17476, w240, w3840, w8738, w8751, w61440, w4369]
def s7x19 : List W := [w8, w17476, w240, w3840, w8738, w61440, w4383]
def s7x20 : List W := [w8, w15, w17476, w240, w3840, w8738, w61440, w4383]
def s7x21 : List W := [w8, w17476, w240, w3840, w8738, w61440, w4369, w4383]
def s7x22 : List W := [w8, w15, w240, w8738, w20292, w61440, w4369]
def s7x23 : List W := [w8, w15, w17476, w240, w8738, w20292, w61440, w4369]
def s7x24 : List W := [w8, w15, w240, w3840, w8738, w20292, w61440, w4369]
def s7x25 : List W := [w8, w15, w240, w3840, w8738, w4369, w62532]
def s7x26 : List W := [w8, w15, w17476, w240, w3840, w8738, w4369, w62532]
def s7x27 : List W := [w8, w15, w240, w3840, w8738, w61440, w4369, w62532]
def s7x28 : List W := [w8, w15, w17476, w240, w8738, w4080, w61440, w4369]
def s7x29 : List W := [w8, w15, w17476, w240, w3840, w8738, w4369, w61680]
def s7x30 : List W := [w8, w15, w17476, w240, w512, w8738, w61440, w4369]
def s7x31 : List W := [w8, w15, w17476, w240, w8738, w61440, w7953]
def s7x32 : List W := [w8, w15, w17476, w240, w3840, w8738, w61440, w7953]
def s7x33 : List W := [w8, w15, w17476, w240, w8738, w61440, w4369, w7953]
def s7x34 : List W := [w8, w15, w17476, w240, w3840, w4369, w61986]
def s7x35 : List W := [w8, w15, w17476, w240, w3840, w8738, w4369, w61986]
def s7x36 : List W := [w8, w15, w17476, w240, w3840, w61440, w4369, w61986]
def s7x37 : List W := [w8, w15, w17476, w240, w3840, w8738, w4096, w4369]
def s7x38 : List W := [w34952, w15, w17484, w240, w3840, w8738, w61440, w4369]
def s7x39 : List W := [w34952, w15, w17476, w248, w3840, w8738, w61440, w4369]
def s7x40 : List W := [w34952, w15, w17476, w240, w3848, w8738, w61440, w4369]
def s7x41 : List W := [w34952, w15, w17476, w240, w3840, w8746, w61440, w4369]
def s7x42 : List W := [w34952, w15, w17476, w240, w3840, w8738, w61448, w4369]
def s7x43 : List W := [w34952, w15, w17476, w240, w3840, w8738, w61440, w4377]
def s7x44 : List W := [w8, w34959, w17476, w240, w3840, w8738, w61440, w4369]
def s7x45 : List W := [w8, w15, w17476, w35064, w3840, w8738, w61440, w4369]
def s7x46 : List W := [w8, w15, w17476, w240, w36744, w8738, w61440, w4369]
def s7x47 : List W := [w8, w15, w17476, w240, w3840, w8738, w63624, w4369]
def s7x48 : List W := [w8, w34952, w17476, w240, w3840, w8751, w61440, w4369]
def s7x49 : List W := [w8, w34952, w17476, w240, w3840, w8738, w61440, w4383]
def s7x50 : List W := [w8, w34952, w15, w240, w8738, w20292, w61440, w4369]
def s7x51 : List W := [w8, w34952, w15, w240, w3840, w8738, w4369, w62532]
def s7x52 : List W := [w8, w34952, w15, w17476, w240, w8738, w61440, w7953]
def s7x53 : List W := [w8, w34952, w15, w17476, w240, w3840, w4369, w61986]
def s7x54 : List W := [w15, w34959, w17476, w35064, w3840, w8738, w61440, w4369]
def s7x55 : List W := [w15, w34959, w17476, w240, w36744, w8738, w61440, w4369]
def s7x56 : List W := [w15, w34959, w17476, w240, w3840, w8738, w63624, w4369]
def s7x57 : List W := [w34952, w34959, w17476, w240, w3840, w8751, w61440, w4369]
def s7x58 : List W := [w34952, w34959, w17476, w240, w3840, w8738, w61440, w4383]
def s7x59 : List W := [w34952, w15, w34959, w240, w8738, w20292, w61440, w4369]
def s7x60 : List W := [w34952, w15, w34959, w240, w3840, w8738, w4369, w62532]
def s7x61 : List W := [w34952, w15, w34959, w17476, w240, w8738, w61440, w7953]
def s7x62 : List W := [w34952, w15, w34959, w17476, w240, w3840, w4369, w61986]
def s7x63 : List W := [w0, w15, w17476, w35064, w3840, w8738, w61440, w4369]
def s7x64 : List W := [w0, w15, w17476, w240, w36744, w8738, w61440, w4369]
def s7x65 : List W := [w0, w15, w17476, w240, w3840, w8738, w63624, w4369]
def s7x66 : List W := [w0, w34952, w17476, w240, w3840, w8751, w61440, w4369]
def s7x67 : List W := [w0, w34952, w17476, w240, w3840, w8738, w61440, w4383]
def s7x68 : List W := [w0, w34952, w15, w240, w8738, w20292, w61440, w4369]
def s7x69 : List W := [w0, w34952, w15, w240, w3840, w8738, w4369, w62532]
def s7x70 : List W := [w0, w34952, w15, w17476, w240, w8738, w61440, w7953]
def s7x71 : List W := [w0, w34952, w15, w17476, w240, w3840, w4369, w61986]
def s7x72 : List W := [w15, w17487, w52428, w240, w3840, w8738, w61440, w4369]
def s7x73 : List W := [w12, w17476, w240, w3840, w8738, w61440, w4369]
def s7x74 : List W := [w12, w15, w17476, w240, w3840, w8738, w61440, w4369]
def s7x75 : List W := [w12, w17476, w52428, w240, w3840, w8738, w61440, w4369]
def s7x76 : List W := [w17476, w52428, w240, w3840, w8751, w61440, w4369]
def s7x77 : List W := [w15, w17476, w52428, w240, w3840, w8751, w61440, w4369]
def s7x78 : List W := [w17476, w52428, w240, w3840, w8738, w8751, w61440, w4369]
def s7x79 : List W := [w17476, w52428, w240, w3840, w8738, w61440, w4383]
def s7x80 : List W := [w15, w17476, w52428, w240, w3840, w8738, w61440, w4383]
def s7x81 : List W := [w17476, w52428, w240, w3840, w8738, w61440, w4369, w4383]
def s7x82 : List W := [w15, w64, w52428, w240, w3840, w8738, w61440, w4369]
def s7x83 : List W := [w15, w52428, w240, w8738, w20292, w61440, w4369]
def s7x84 : List W := [w15, w17476, w52428, w240, w8738, w20292, w61440, w4369]
def s7x85 : List W := [w15, w52428, w240, w3840, w8738, w20292, w61440, w4369]
def s7x86 : List W := [w15, w52428, w240, w3840, w8738, w26214, w61440, w4369]
def s7x87 : List W := [w15, w52428, w240, w3840, w8738, w4369, w62532]
def s7x88 : List W := [w15, w17476, w52428, w240, w3840, w8738, w4369, w62532]
def s7x89 : List W := [w15, w52428, w240, w3840, w8738, w61440, w4369, w62532]
def s7x90 : List W := [w15, w52428, w240, w3840, w8738, w61440, w4369, w21845]
def s7x91 : List W := [w15, w17476, w240, w52476, w3840, w8738, w61440, w4369]
def s7x92 : List W := [w15, w17476, w240, w8738, w53196, w61440, w4369]
def s7x93 : List W := [w15, w17476, w52428, w240, w8738, w53196, w61440, w4369]
def s7x94 : List W := [w15, w17476, w240, w3840, w8738, w53196, w61440, w4369]
def s7x95 : List W := [w15, w17476, w240, w3840, w8738, w4369, w64716]
def s7x96 : List W := [w15, w17476, w52428, w240, w3840, w8738, w4369, w64716]
def s7x97 : List W := [w15, w17476, w240, w3840, w8738, w61440, w4369, w64716]
def s7x98 : List W := [w15, w17476, w52428, w240, w8738, w4080, w61440, w4369]
def s7x99 : List W := [w15, w17476, w52428, w240, w3840, w8738, w4369, w61680]
def s7x100 : List W := [w15, w17476, w52428, w240, w512, w8738, w61440, w4369]
def s7x101 : List W := [w15, w17476, w52428, w240, w8738, w61440, w7953]
def s7x102 : List W := [w15, w17476, w52428, w240, w3840, w8738, w61440, w7953]
def s7x103 : List W := [w15, w17476, w52428, w240, w8738, w61440, w4369, w7953]
def s7x104 : List W := [w15, w17476, w52428, w240, w3840, w4369, w61986]
def s7x105 : List W := [w15, w17476, w52428, w240, w3840, w8738, w4369, w61986]
def s7x106 : List W := [w15, w17476, w52428, w240, w3840, w61440, w4369, w61986]
def s7x107 : List W := [w15, w17476, w52428, w240, w3840, w8738, w4096, w4369]
def s7x108 : List W := [w15, w17476, w52428, w35064, w3840, w8738, w61440, w4369]
def s7x109 : List W := [w15, w17476, w52428, w240, w36744, w8738, w61440, w4369]
def s7x110 : List W := [w15, w17476, w52428, w240, w3840, w8738, w63624, w4369]
def s7x111 : List W := [w34952, w12, w17476, w240, w3840, w8738, w61440, w4369]
def s7x112 : List W := [w34952, w17476, w52428, w240, w3840, w8751, w61440, w4369]
def s7x113 : List W := [w34952, w17476, w52428, w240, w3840, w8738, w61440, w4383]
def s7x114 : List W := [w34952, w15, w52428, w240, w8738, w20292, w61440, w4369]
def s7x115 : List W := [w34952, w15, w52428, w240, w3840, w8738, w4369, w62532]
def s7x116 : List W := [w34952, w15, w17476, w240, w8738, w53196, w61440, w4369]
def s7x117 : List W := [w34952, w15, w17476, w240, w3840, w8738, w4369, w64716]
def s7x118 : List W := [w34952, w15, w17476, w52428, w240, w8738, w61440, w7953]
def s7x119 : List W := [w34952, w15, w17476, w52428, w240, w3840, w4369, w61986]
def s7x120 : List W := [w34952, w15, w17476, w240, w3968, w8738, w61440, w4369]
def s7x121 : List W := [w34952, w15, w17476, w240, w3840, w8738, w61568, w4369]
def s7x122 : List W := [w128, w15, w17476, w35064, w3840, w8738, w61440, w4369]
def s7x123 : List W := [w128, w15, w17476, w240, w36744, w8738, w61440, w4369]
def s7x124 : List W := [w128, w15, w17476, w240, w3840, w8738, w63624, w4369]
def s7x125 : List W := [w128, w34952, w17476, w240, w3840, w8751, w61440, w4369]
def s7x126 : List W := [w128, w34952, w17476, w240, w3840, w8738, w61440, w4383]
def s7x127 : List W := [w128, w34952, w15, w240, w8738, w20292, w61440, w4369]
def s7x128 : List W := [w128, w34952, w15, w240, w3840, w8738, w4369, w62532]
def s7x129 : List W := [w128, w34952, w15, w17476, w240, w8738, w61440, w7953]
def s7x130 : List W := [w128, w34952, w15, w17476, w240, w3840, w4369, w61986]
def s7x131 : List W := [w4, w15, w17476, w35064, w3840, w8738, w61440, w4369]
def s7x132 : List W := [w15, w17476, w17487, w35064, w3840, w8738, w61440, w4369]
def s7x133 : List W := [w15, w17476, w35064, w35071, w3840, w8738, w61440, w4369]
def s7x134 : List W := [w15, w17476, w35064, w3840, w3855, w8738, w61440, w4369]
def s7x135 : List W := [w2, w15, w17476, w35064, w3840, w8738, w61440, w4369]
def s7x136 : List W := [w17476, w35064, w3840, w8751, w61440, w4369]
def s7x137 : List W := [w15, w17476, w35064, w3840, w8751, w61440, w4369]
def s7x138 : List W := [w17476, w35064, w3840, w8738, w8751, w61440, w4369]
def s7x139 : List W := [w15, w17476, w35064, w3840, w8738, w8751, w61440, w4369]
def s7x140 : List W := [w15, w17476, w35064, w3840, w8738, w61440, w61455, w4369]
def s7x141 : List W := [w1, w15, w17476, w35064, w3840, w8738, w61440, w4369]
def s7x142 : List W := [w17476, w35064, w3840, w8738, w61440, w4383]
def s7x143 : List W := [w15, w17476, w35064, w3840, w8738, w61440, w4383]
def s7x144 : List W := [w17476, w35064, w3840, w8738, w61440, w4369, w4383]
def s7x145 : List W := [w15, w17476, w35064, w3840, w8738, w61440, w4369, w4383]
def s7x146 : List W := [w15, w64, w17476, w35064, w3840, w8738, w61440, w4369]
def s7x147 : List W := [w15, w17476, w35064, w52476, w3840, w8738, w61440, w4369]
def s7x148 : List W := [w1024, w15, w17476, w35064, w3840, w8738, w61440, w4369]
def s7x149 : List W := [w15, w17476, w35064, w8738, w20292, w61440, w4369]
def s7x150 : List W := [w15, w17476, w35064, w3840, w8738, w20292, w61440, w4369]
def s7x151 : List W := [w15, w17476, w35064, w3840, w8738, w26214, w61440, w4369]
def s7x152 : List W := [w16384, w15, w17476, w35064, w3840, w8738, w61440, w4369]
def s7x153 : List W := [w15, w17476, w35064, w3840, w8738, w4369, w62532]
def s7x154 : List W := [w15, w17476, w35064, w3840, w8738, w61440, w4369, w62532]
def s7x155 : List W := [w15, w17476, w35064, w3840, w8738, w61440, w4369, w21845]
def s7x156 : List W := [w2048, w15, w17476, w35064, w3840, w8738, w61440, w4369]
def s7x157 : List W := [w15, w17476, w35064, w8738, w36856, w61440, w4369]
def s7x158 : List W := [w15, w17476, w35064, w3840, w8738, w36856, w61440, w4369]
def s7x159 : List W := [w15, w32, w17476, w35064, w3840, w8738, w61440, w4369]
def s7x160 : List W := [w15, w17476, w35064, w3840, w8738, w43770, w61440, w4369]
def s7x161 : List W := [w32768, w15, w17476, w35064, w3840, w8738, w61440, w4369]
def s7x162 : List W := [w15, w17476, w35064, w3840, w8738, w4369, w63736]
def s7x163 : List W := [w15, w17476, w35064, w3840, w8738, w61440, w4369, w63736]
def s7x164 : List W := [w15, w16, w17476, w35064, w3840, w8738, w61440, w4369]
def s7x165 : List W := [w15, w17476, w35064, w3840, w8738, w61440, w4369, w39417]
def s7x166 : List W := [w15, w17476, w35064, w512, w8738, w61440, w4369]
def s7x167 : List W := [w15, w17476, w35064, w512, w3840, w8738, w61440, w4369]
def s7x168 : List W := [w15, w17476, w35064, w3840, w8738, w12066, w61440, w4369]
def s7x169 : List W := [w15, w17476, w35064, w3840, w8738, w61440, w4369, w65280]
def s7x170 : List W := [w256, w15, w17476, w35064, w3840, w8738, w61440, w4369]
def s7x171 : List W := [w15, w17476, w35064, w8738, w61440, w4369, w7953]
def s7x172 : List W := [w15, w17476, w35064, w3840, w8738, w61440, w4369, w7953]
def s7x173 : List W := [w8192, w15, w17476, w35064, w3840, w8738, w61440, w4369]
def s7x174 : List W := [w15, w17476, w35064, w3840, w8738, w4369, w61986]
def s7x175 : List W := [w15, w17476, w35064, w3840, w8738, w61440, w4369, w61986]
def s7x176 : List W := [w15, w17476, w35064, w3840, w8738, w61440, w4369, w13107]
def s7x177 : List W := [w15, w17476, w35064, w3840, w8738, w4096, w4369]
def s7x178 : List W := [w15, w17476, w35064, w3840, w8738, w4096, w61440, w4369]
def s7x179 : List W := [w15, w17476, w35064, w3840, w8738, w61440, w4369, w61713]
def s7x180 : List W := [w15, w17476, w35064, w36744, w8738, w61440, w4369]
def s7x181 : List W := [w34952, w15, w17476, w35064, w36744, w8738, w61440, w4369]
def s7x182 : List W := [w15, w17476, w35064, w3840, w36744, w8738, w61440, w4369]
def s7x183 : List W := [w15, w17476, w35064, w3840, w8738, w43690, w61440, w4369]
def s7x184 : List W := [w15, w17476, w35064, w3840, w8738, w63624, w4369]
def s7x185 : List W := [w34952, w15, w17476, w35064, w3840, w8738, w63624, w4369]
def s7x186 : List W := [w15, w17476, w35064, w3840, w8738, w61440, w63624, w4369]
def s7x187 : List W := [w15, w17476, w35064, w3840, w8738, w61440, w4369, w39321]
def s7x188 : List W := [w34952, w17476, w35064, w3840, w8751, w61440, w4369]
def s7x189 : List W := [w34952, w15, w17476, w35064, w3840, w8751, w61440, w4369]
def s7x190 : List W := [w34952, w17476, w35064, w3840, w8738, w8751, w61440, w4369]
def s7x191 : List W := [w34952, w17476, w35064, w3840, w8738, w61440, w4383]
def s7x192 : List W := [w34952, w15, w17476, w35064, w3840, w8738, w61440, w4383]
def s7x193 : List W := [w34952, w17476, w35064, w3840, w8738, w61440, w4369, w4383]
def s7x194 : List W := [w34952, w15, w17476, w35064, w8738, w20292, w61440, w4369]
def s7x195 : List W := [w34952, w15, w17476, w35064, w3840, w8738, w4369, w62532]
def s7x196 : List W := [w34952, w15, w17476, w35064, w8738, w36856, w61440, w4369]
def s7x197 : List W := [w34952, w15, w17476, w35064, w3840, w8738, w4369, w63736]
def s7x198 : List W := [w34952, w15, w17476, w35064, w512, w8738, w61440, w4369]
def s7x199 : List W := [w34952, w15, w17476, w35064, w8738, w61440, w4369, w7953]
def s7x200 : List W := [w34952, w15, w17476, w35064, w3840, w8738, w4369, w61986]
def s7x201 : List W := [w34952, w15, w17476, w35064, w3840, w8738, w4096, w4369]
def s7x202 : List W := [w15, w17476, w35064, w255, w3840, w8738, w61440, w4369]
def s7x203 : List W := [w8, w15, w17476, w240, w3840, w8738, w61440, w4369]
def s7x204 : List W := [w17476, w240, w35064, w3840, w8751, w61440, w4369]
def s7x205 : List W := [w15, w17476, w240, w35064, w3840, w8751, w61440, w4369]
def s7x206 : List W := [w17476, w240, w35064, w3840, w8738, w8751, w61440, w4369]
def s7x207 : List W := [w17476, w240, w35064, w3840, w8738, w61440, w4383]
def s7x208 : List W := [w15, w17476, w240, w35064, w3840, w8738, w61440, w4383]
def s7x209 : List W := [w17476, w240, w35064, w3840, w8738, w61440, w4369, w4383]
def s7x210 : List W := [w15, w17476, w17652, w35064, w3840, w8738, w61440, w4369]
def s7x211 : List W := [w15, w240, w35064, w8738, w20292, w61440, w4369]
def s7x212 : List W := [w15, w17476, w240, w35064, w8738, w20292, w61440, w4369]
def s7x213 : List W := [w15, w240, w35064, w3840, w8738, w20292, w61440, w4369]
def s7x214 : List W := [w15, w240, w35064, w3840, w8738, w4369, w62532]
def s7x215 : List W := [w15, w17476, w240, w35064, w3840, w8738, w4369, w62532]
def s7x216 : List W := [w15, w240, w35064, w3840, w8738, w61440, w4369, w62532]
def s7x217 : List W := [w15, w17476, w35064, w8738, w4080, w61440, w4369]
def s7x218 : List W := [w15, w17476, w240, w35064, w8738, w4080, w61440, w4369]
def s7x219 : List W := [w15, w17476, w35064, w3840, w8738, w4080, w61440, w4369]
def s7x220 : List W := [w15, w17476, w35064, w3840, w8738, w8946, w61440, w4369]
def s7x221 : List W := [w15, w17476, w35064, w3840, w8738, w4369, w61680]
def s7x222 : List W := [w15, w17476, w240, w35064, w3840, w8738, w4369, w61680]
def s7x223 : List W := [w15, w17476, w35064, w3840, w8738, w61440, w4369, w61680]
def s7x224 : List W := [w15, w17476, w35064, w3840, w8738, w61440, w4369, w4593]
def s7x225 : List W := [w15, w17476, w240, w8738, w36856, w61440, w4369]
def s7x226 : List W := [w15, w17476, w240, w35064, w8738, w36856, w61440, w4369]
def s7x227 : List W := [w15, w17476, w240, w3840, w8738, w36856, w61440, w4369]
def s7x228 : List W := [w15, w17476, w240, w3840, w8738, w4369, w63736]
def s7x229 : List W := [w15, w17476, w240, w35064, w3840, w8738, w4369, w63736]
def s7x230 : List W := [w15, w17476, w240, w3840, w8738, w61440, w4369, w63736]
def s7x231 : List W := [w15, w17476, w240, w35064, w512, w8738, w61440, w4369]
def s7x232 : List W := [w15, w17476, w240, w35064, w8738, w61440, w7953]
def s7x233 : List W := [w15, w17476, w240, w35064, w3840, w8738, w61440, w7953]
def s7x234 : List W := [w15, w17476, w240, w35064, w8738, w61440, w4369, w7953]
def s7x235 : List W := [w15, w17476, w240, w35064, w3840, w4369, w61986]
def s7x236 : List W := [w15, w17476, w240, w35064, w3840, w8738, w4369, w61986]
def s7x237 : List W := [w15, w17476, w240, w35064, w3840, w61440, w4369, w61986]
def s7x238 : List W := [w15, w17476, w240, w35064, w3840, w8738, w4096, w4369]
def s7x239 : List W := [w15, w17476, w240, w35064, w36744, w8738, w61440, w4369]
def s7x240 : List W := [w15, w17476, w240, w35064, w3840, w8738, w63624, w4369]
def s7x241 : List W := [w34952, w17476, w240, w35064, w3840, w8751, w61440, w4369]
def s7x242 : List W := [w34952, w17476, w240, w35064, w3840, w8738, w61440, w4383]
def s7x243 : List W := [w34952, w15, w240, w35064, w8738, w20292, w61440, w4369]
def s7x244 : List W := [w34952, w15, w240, w35064, w3840, w8738, w4369, w62532]
def s7x245 : List W := [w34952, w15, w17476, w35064, w8738, w4080, w61440, w4369]
def s7x246 : List W := [w34952, w15, w17476, w35064, w3840, w8738, w4369, w61680]
def s7x247 : List W := [w34952, w15, w17476, w240, w8738, w36856, w61440, w4369]
def s7x248 : List W := [w34952, w15, w17476, w240, w3840, w8738, w4369, w63736]
def s7x249 : List W := [w34952, w15, w17476, w240, w35064, w8738, w61440, w7953]
def s7x250 : List W := [w34952, w15, w17476, w240, w35064, w3840, w4369, w61986]
def s7x251 : List W := [w34952, w15, w19524, w240, w3840, w8738, w61440, w4369]
def s7x252 : List W := [w34952, w15, w17476, w2288, w3840, w8738, w61440, w4369]
def s7x253 : List W := [w34952, w15, w17476, w240, w3840, w8738, w63488, w4369]
def s7x254 : List W := [w34952, w15, w17476, w240, w3840, w8738, w61440, w6417]
def s7x255 : List W := [w2048, w15, w17476, w240, w36744, w8738, w61440, w4369]
def s7x256 : List W := [w2048, w15, w17476, w240, w3840, w8738, w63624, w4369]
def s7x257 : List W := [w2048, w34952, w17476, w240, w3840, w8751, w61440, w4369]
def s7x258 : List W := [w2048, w34952, w17476, w240, w3840, w8738, w61440, w4383]
def s7x259 : List W := [w2048, w34952, w15, w240, w8738, w20292, w61440, w4369]
def s7x260 : List W := [w2048, w34952, w15, w240, w3840, w8738, w4369, w62532]
def s7x261 : List W := [w2048, w34952, w15, w17476, w240, w8738, w61440, w7953]
def s7x262 : List W := [w2048, w34952, w15, w17476, w240, w3840, w4369, w61986]
def s7x263 : List W := [w4, w15, w17476, w240, w36744, w8738, w61440, w4369]
def s7x264 : List W := [w15, w17476, w17487, w240, w36744, w8738, w61440, w4369]
def s7x265 : List W := [w15, w17476, w240, w255, w36744, w8738, w61440, w4369]
def s7x266 : List W := [w15, w17476, w240, w36744, w36751, w8738, w61440, w4369]
def s7x267 : List W := [w2, w15, w17476, w240, w36744, w8738, w61440, w4369]
def s7x268 : List W := [w17476, w240, w36744, w8751, w61440, w4369]
def s7x269 : List W := [w15, w17476, w240, w36744, w8751, w61440, w4369]
def s7x270 : List W := [w17476, w240, w36744, w8738, w8751, w61440, w4369]
def s7x271 : List W := [w15, w17476, w240, w36744, w8738, w8751, w61440, w4369]
def s7x272 : List W := [w15, w17476, w240, w36744, w8738, w61440, w61455, w4369]
def s7x273 : List W := [w1, w15, w17476, w240, w36744, w8738, w61440, w4369]
def s7x274 : List W := [w15, w17476, w240, w36744, w8738, w61440, w4383]
def s7x275 : List W := [w15, w17476, w240, w36744, w8738, w61440, w4369, w4383]
def s7x276 : List W := [w15, w64, w17476, w240, w36744, w8738, w61440, w4369]
def s7x277 : List W := [w15, w17476, w240, w17652, w36744, w8738, w61440, w4369]
def s7x278 : List W := [w1024, w15, w17476, w240, w36744, w8738, w61440, w4369]
def s7x279 : List W := [w15, w17476, w240, w36744, w8738, w53196, w61440, w4369]
def s7x280 : List W := [w15, w17476, w240, w36744, w8738, w26214, w61440, w4369]
def s7x281 : List W := [w16384, w15, w17476, w240, w36744, w8738, w61440, w4369]
def s7x282 : List W := [w15, w240, w36744, w8738, w4369, w62532]
def s7x283 : List W := [w15, w17476, w240, w36744, w8738, w4369, w62532]
def s7x284 : List W := [w15, w240, w36744, w8738, w61440, w4369, w62532]
def s7x285 : List W := [w15, w17476, w240, w36744, w8738, w61440, w4369, w62532]
def s7x286 : List W := [w15, w17476, w240, w36744, w8738, w61440, w4369, w21845]
def s7x287 : List W := [w15, w17476, w240, w36744, w8738, w36856, w61440, w4369]
def s7x288 : List W := [w15, w32, w17476, w240, w36744, w8738, w61440, w4369]
def s7x289 : List W := [w15, w17476, w240, w36744, w8738, w8946, w61440, w4369]
def s7x290 : List W := [w15, w17476, w240, w36744, w8738, w4369, w61680]
def s7x291 : List W := [w15, w17476, w240, w36744, w8738, w61440, w4369, w61680]
def s7x292 : List W := [w15, w16, w17476, w240, w36744, w8738, w61440, w4369]
def s7x293 : List W := [w15, w17476, w240, w36744, w8738, w61440, w4369, w4593]
def s7x294 : List W := [w15, w17476, w240, w512, w36744, w8738, w61440, w4369]
def s7x295 : List W := [w15, w17476, w240, w36744, w8738, w44970, w61440, w4369]
def s7x296 : List W := [w32768, w15, w17476, w240, w36744, w8738, w61440, w4369]
def s7x297 : List W := [w15, w17476, w240, w36744, w8738, w61440, w4369, w65416]
def s7x298 : List W := [w256, w15, w17476, w240, w36744, w8738, w61440, w4369]
def s7x299 : List W := [w15, w17476, w240, w36744, w8738, w61440, w4369, w40857]
def s7x300 : List W := [w8192, w15, w17476, w240, w36744, w8738, w61440, w4369]
def s7x301 : List W := [w15, w17476, w240, w36744, w8738, w4369, w61986]
def s7x302 : List W := [w15, w17476, w240, w36744, w8738, w61440, w4369, w61986]
def s7x303 : List W := [w15, w17476, w240, w36744, w8738, w61440, w4369, w13107]
def s7x304 : List W := [w15, w17476, w240, w36744, w8738, w4096, w4369]
def s7x305 : List W := [w15, w17476, w240, w36744, w8738, w4096, w61440, w4369]
def s7x306 : List W := [w15, w17476, w240, w36744, w8738, w61440, w4369, w61713]
def s7x307 : List W := [w15, w17476, w240, w36744, w8738, w43690, w61440, w4369]
def s7x308 : List W := [w15, w17476, w240, w36744, w8738, w63624, w4369]
def s7x309 : List W := [w34952, w15, w17476, w240, w36744, w8738, w63624, w4369]
def s7x310 : List W := [w15, w17476, w240, w36744, w8738, w61440, w63624, w4369]
def s7x311 : List W := [w15, w17476, w240, w36744, w8738, w61440, w4369, w39321]
def s7x312 : List W := [w34952, w17476, w240, w36744, w8751, w61440, w4369]
def s7x313 : List W := [w34952, w15, w17476, w240, w36744, w8751, w61440, w4369]
def s7x314 : List W := [w34952, w17476, w240, w36744, w8738, w8751, w61440, w4369]
def s7x315 : List W := [w34952, w17476, w240, w36744, w8738, w61440, w4383]
def s7x316 : List W := [w34952, w15, w17476, w240, w36744, w8738, w61440, w4383]
def s7x317 : List W := [w34952, w17476, w240, w36744, w8738, w61440, w4369, w4383]
def s7x318 : List W := [w34952, w15, w240, w36744, w8738, w4369, w62532]
def s7x319 : List W := [w34952, w15, w17476, w240, w36744, w8738, w4369, w62532]
def s7x320 : List W := [w34952, w15, w240, w36744, w8738, w61440, w4369, w62532]
def s7x321 : List W := [w34952, w15, w17476, w240, w36744, w8738, w4369, w61680]
def s7x322 : List W := [w34952, w15, w17476, w240, w512, w8738, w61440, w4369]
def s7x323 : List W := [w34952, w15, w17476, w240, w8738, w61440, w4369, w40857]
def s7x324 : List W := [w34952, w15, w17476, w240, w36744, w8738, w4369, w61986]
def s7x325 : List W := [w34952, w15, w17476, w240, w36744, w8738, w4096, w4369]
def s7x326 : List W := [w15, w17476, w240, w36744, w3855, w8738, w61440, w4369]
def s7x327 : List W := [w17476, w240, w3840, w36744, w8751, w61440, w4369]
def s7x328 : List W := [w15, w17476, w240, w3840, w36744, w8751, w61440, w4369]
def s7x329 : List W := [w17476, w240, w3840, w36744, w8738, w8751, w61440, w4369]
def s7x330 : List W := [w15, w17476, w240, w3840, w36744, w8738, w61440, w4383]
def s7x331 : List W := [w15, w240, w36744, w8738, w20292, w61440, w4369]
def s7x332 : List W := [w15, w17476, w240, w36744, w8738, w20292, w61440, w4369]
def s7x333 : List W := [w15, w240, w3840, w36744, w8738, w20292, w61440, w4369]
def s7x334 : List W := [w15, w240, w3840, w36744, w8738, w4369, w62532]
def s7x335 : List W := [w15, w17476, w240, w3840, w36744, w8738, w4369, w62532]
def s7x336 : List W := [w15, w240, w3840, w36744, w8738, w61440, w4369, w62532]
def s7x337 : List W := [w15, w17476, w240, w36744, w8738, w4080, w61440, w4369]
def s7x338 : List W := [w15, w17476, w240, w3840, w36744, w8738, w4369, w61680]
def s7x339 : List W := [w15, w17476, w240, w36744, w8738, w12066, w61440, w4369]
def s7x340 : List W := [w15, w17476, w240, w36744, w8738, w61440, w4369, w65280]
def s7x341 : List W := [w15, w17476, w240, w36744, w8738, w61440, w7953]
def s7x342 : List W := [w15, w17476, w240, w3840, w36744, w8738, w61440, w7953]
def s7x343 : List W := [w15, w17476, w240, w36744, w8738, w61440, w4369, w7953]
def s7x344 : List W := [w15, w17476, w240, w3840, w8738, w61440, w4369, w65416]
def s7x345 : List W := [w15, w17476, w240, w3840, w36744, w4369, w61986]
def s7x346 : List W := [w15, w17476, w240, w3840, w36744, w8738, w4369, w61986]
def s7x347 : List W := [w15, w17476, w240, w3840, w36744, w61440, w4369, w61986]
def s7x348 : List W := [w15, w17476, w240, w3840, w36744, w8738, w4096, w4369]
def s7x349 : List W := [w15, w17476, w240, w3840, w36744, w8738, w63624, w4369]
def s7x350 : List W := [w34952, w17476, w240, w3840, w36744, w8751, w61440, w4369]
def s7x351 : List W := [w34952, w17476, w240, w3840, w36744, w8738, w61440, w4383]
def s7x352 : List W := [w34952, w15, w240, w36744, w8738, w20292, w61440, w4369]
def s7x353 : List W := [w34952, w15, w240, w3840, w36744, w8738, w4369, w62532]
def s7x354 : List W := [w34952, w15, w17476, w240, w36744, w8738, w61440, w7953]
def s7x355 : List W := [w34952, w15, w17476, w240, w3840, w36744, w4369, w61986]
def s7x356 : List W := [w15, w17476, w240, w3840, w8738, w43690, w63624, w4369]
def s7x357 : List W := [w34952, w17476, w240, w3840, w43690, w8751, w61440, w4369]
def s7x358 : List W := [w34952, w17476, w240, w3840, w8738, w43690, w61440, w4383]
def s7x359 : List W := [w34952, w15, w240, w8738, w43690, w20292, w61440, w4369]
def s7x360 : List W := [w34952, w15, w240, w3840, w8738, w43690, w4369, w62532]
def s7x361 : List W := [w34952, w15, w17476, w240, w2560, w8738, w61440, w4369]
def s7x362 : List W := [w34952, w15, w17476, w240, w8738, w43690, w61440, w7953]
def s7x363 : List W := [w34952, w15, w17476, w240, w3840, w43690, w4369, w61986]
def s7x364 : List W := [w34952, w15, w17476, w240, w3840, w8738, w4369, w64170]
def s7x365 : List W := [w34952, w15, w50244, w240, w3840, w8738, w61440, w4369]
def s7x366 : List W := [w34952, w15, w17476, w33008, w3840, w8738, w61440, w4369]
def s7x367 : List W := [w34952, w15, w17476, w240, w36608, w8738, w61440, w4369]
def s7x368 : List W := [w34952, w15, w17476, w240, w3840, w41506, w61440, w4369]
def s7x369 : List W := [w32768, w15, w17476, w240, w3840, w8738, w63624, w4369]
def s7x370 : List W := [w32768, w34952, w17476, w240, w3840, w8751, w61440, w4369]
def s7x371 : List W := [w32768, w34952, w17476, w240, w3840, w8738, w61440, w4383]
def s7x372 : List W := [w32768, w34952, w15, w240, w8738, w20292, w61440, w4369]
def s7x373 : List W := [w32768, w34952, w15, w240, w3840, w8738, w4369, w62532]
def s7x374 : List W := [w32768, w34952, w15, w17476, w240, w8738, w61440, w7953]
def s7x375 : List W := [w32768, w34952, w15, w17476, w240, w3840, w4369, w61986]
def s7x376 : List W := [w4, w15, w17476, w240, w3840, w8738, w63624, w4369]
def s7x377 : List W := [w15, w17476, w17487, w240, w3840, w8738, w63624, w4369]
def s7x378 : List W := [w15, w17476, w240, w255, w3840, w8738, w63624, w4369]
def s7x379 : List W := [w15, w17476, w240, w3840, w3855, w8738, w63624, w4369]
def s7x380 : List W := [w2, w15, w17476, w240, w3840, w8738, w63624, w4369]
def s7x381 : List W := [w15, w17476, w240, w3840, w8751, w63624, w4369]
def s7x382 : List W := [w15, w17476, w240, w3840, w8738, w8751, w63624, w4369]
def s7x383 : List W := [w15, w17476, w240, w3840, w8738, w63624, w63631, w4369]
def s7x384 : List W := [w1, w15, w17476, w240, w3840, w8738, w63624, w4369]
def s7x385 : List W := [w17476, w240, w3840, w8738, w63624, w4383]
def s7x386 : List W := [w15, w17476, w240, w3840, w8738, w63624, w4383]
def s7x387 : List W := [w17476, w240, w3840, w8738, w63624, w4369, w4383]
def s7x388 : List W := [w15, w17476, w240, w3840, w8738, w63624, w4369, w4383]
def s7x389 : List W := [w15, w64, w17476, w240, w3840, w8738, w63624, w4369]
def s7x390 : List W := [w15, w17476, w240, w17652, w3840, w8738, w63624, w4369]
def s7x391 : List W := [w1024, w15, w17476, w240, w3840, w8738, w63624, w4369]
def s7x392 : List W := [w15, w240, w8738, w20292, w63624, w4369]
def s7x393 : List W := [w15, w17476, w240, w8738, w20292, w63624, w4369]
def s7x394 : List W := [w15, w240, w3840, w8738, w20292, w63624, w4369]
def s7x395 : List W := [w15, w17476, w240, w3840, w8738, w20292, w63624, w4369]
def s7x396 : List W := [w15, w17476, w240, w3840, w8738, w26214, w63624, w4369]
def s7x397 : List W := [w16384, w15, w17476, w240, w3840, w8738, w63624, w4369]
def s7x398 : List W := [w15, w17476, w240, w3840, w8738, w63624, w4369, w64716]
def s7x399 : List W := [w15, w17476, w240, w3840, w8738, w63624, w4369, w21845]
def s7x400 : List W := [w15, w17476, w240, w8738, w4080, w63624, w4369]
def s7x401 : List W := [w15, w17476, w240, w3840, w8738, w4080, w63624, w4369]
def s7x402 : List W := [w15, w32, w17476, w240, w3840, w8738, w63624, w4369]
def s7x403 : List W := [w15, w17476, w240, w3840, w8738, w8946, w63624, w4369]
def s7x404 : List W := [w15, w17476, w240, w3840, w8738, w63624, w4369, w63736]
def s7x405 : List W := [w15, w16, w17476, w240, w3840, w8738, w63624, w4369]
def s7x406 : List W := [w15, w17476, w240, w3840, w8738, w63624, w4369, w4593]
def s7x407 : List W := [w15, w17476, w240, w512, w8738, w63624, w4369]
def s7x408 : List W := [w15, w17476, w240, w512, w3840, w8738, w63624, w4369]
def s7x409 : List W := [w15, w17476, w240, w3840, w8738, w12066, w63624, w4369]
def s7x410 : List W := [w15, w17476, w240, w3840, w8738, w63624, w4369, w65416]
def s7x411 : List W := [w256, w15, w17476, w240, w3840, w8738, w63624, w4369]
def s7x412 : List W := [w15, w17476, w240, w8738, w63624, w4369, w7953]
def s7x413 : List W := [w15, w17476, w240, w3840, w8738, w63624, w4369, w7953]
def s7x414 : List W := [w8192, w15, w17476, w240, w3840, w8738, w63624, w4369]
def s7x415 : List W := [w15, w17476, w240, w3840, w8738, w63624, w4369, w64170]
def s7x416 : List W := [w15, w17476, w240, w3840, w8738, w63624, w4369, w13107]
def s7x417 : List W := [w15, w17476, w240, w3840, w8738, w4096, w63624, w4369]
def s7x418 : List W := [w15, w17476, w240, w3840, w8738, w63624, w4369, w63897]
def s7x419 : List W := [w15, w17476, w240, w3840, w8738, w63624, w4369, w39321]
def s7x420 : List W := [w34952, w17476, w240, w3840, w8751, w63624, w4369]
def s7x421 : List W := [w34952, w15, w17476, w240, w3840, w8751, w63624, w4369]
def s7x422 : List W := [w34952, w17476, w240, w3840, w8738, w8751, w63624, w4369]
def s7x423 : List W := [w34952, w17476, w240, w3840, w8738, w63624, w4383]
def s7x424 : List W := [w34952, w15, w17476, w240, w3840, w8738, w63624, w4383]
def s7x425 : List W := [w34952, w17476, w240, w3840, w8738, w63624, w4369, w4383]
def s7x426 : List W := [w34952, w15, w240, w8738, w20292, w63624, w4369]
def s7x427 : List W := [w34952, w15, w17476, w240, w8738, w20292, w63624, w4369]
def s7x428 : List W := [w34952, w15, w240, w3840, w8738, w20292, w63624, w4369]
def s7x429 : List W := [w34952, w15, w17476, w240, w8738, w4080, w63624, w4369]
def s7x430 : List W := [w34952, w15, w17476, w240, w512, w8738, w63624, w4369]
def s7x431 : List W := [w34952, w15, w17476, w240, w8738, w63624, w4369, w7953]
def s7x432 : List W := [w34952, w15, w17476, w240, w3840, w8738, w4096, w4369]
def s7x433 : List W := [w15, w17476, w240, w3840, w8751, w61440, w63624, w4369]
def s7x434 : List W := [w15, w17476, w240, w3840, w8738, w63624, w61455, w4369]
def s7x435 : List W := [w17476, w240, w3840, w8738, w61440, w63624, w4383]
def s7x436 : List W := [w15, w17476, w240, w3840, w8738, w61440, w63624, w4383]
def s7x437 : List W := [w17476, w240, w3840, w8738, w61440, w63624, w4369, w4383]
def s7x438 : List W := [w15, w240, w8738, w20292, w61440, w63624, w4369]
def s7x439 : List W := [w15, w17476, w240, w8738, w20292, w61440, w63624, w4369]
def s7x440 : List W := [w15, w240, w3840, w8738, w20292, w61440, w63624, w4369]
def s7x441 : List W := [w15, w240, w3840, w8738, w63624, w4369, w62532]
def s7x442 : List W := [w15, w17476, w240, w3840, w8738, w63624, w4369, w62532]
def s7x443 : List W := [w15, w240, w3840, w8738, w61440, w63624, w4369, w62532]
def s7x444 : List W := [w15, w17476, w240, w8738, w4080, w61440, w63624, w4369]
def s7x445 : List W := [w15, w17476, w240, w3840, w8738, w63624, w4369, w61680]
def s7x446 : List W := [w15, w17476, w240, w512, w8738, w61440, w63624, w4369]
def s7x447 : List W := [w15, w17476, w240, w3840, w8738, w63624, w4369, w65280]
def s7x448 : List W := [w15, w17476, w240, w8738, w61440, w63624, w7953]
def s7x449 : List W := [w15, w17476, w240, w3840, w8738, w61440, w63624, w7953]
def s7x450 : List W := [w15, w17476, w240, w8738, w61440, w63624, w4369, w7953]
def s7x451 : List W := [w15, w17476, w240, w3840, w63624, w4369, w61986]
def s7x452 : List W := [w15, w17476, w240, w3840, w8738, w63624, w4369, w61986]
def s7x453 : List W := [w15, w17476, w240, w3840, w61440, w63624, w4369, w61986]
def s7x454 : List W := [w15, w17476, w240, w3840, w8738, w63624, w4369, w61713]
def s7x455 : List W := [w34952, w17476, w240, w3840, w8751, w61440, w63624, w4369]
def s7x456 : List W := [w34952, w17476, w240, w3840, w8738, w61440, w63624, w4383]
def s7x457 : List W := [w34952, w15, w240, w8738, w20292, w61440, w63624, w4369]
def s7x458 : List W := [w34952, w15, w240, w3840, w8738, w63624, w4369, w62532]
def s7x459 : List W := [w34952, w15, w17476, w240, w8738, w61440, w63624, w7953]
def s7x460 : List W := [w34952, w15, w17476, w240, w3840, w63624, w4369, w61986]
def s7x461 : List W := [w34952, w17476, w240, w3840, w8751, w61440, w4369, w39321]
def s7x462 : List W := [w34952, w17476, w240, w3840, w8738, w61440, w39321, w4383]
def s7x463 : List W := [w34952, w15, w240, w8738, w20292, w61440, w4369, w39321]
def s7x464 : List W := [w34952, w15, w240, w3840, w8738, w4369, w39321, w62532]
def s7x465 : List W := [w34952, w15, w17476, w240, w8738, w61440, w39321, w7953]
def s7x466 : List W := [w34952, w15, w17476, w240, w3840, w4369, w39321, w61986]
def s7x467 : List W := [w34952, w15, w17476, w240, w3840, w8738, w36864, w4369]
def s7x468 : List W := [w15, w34956, w17476, w240, w3840, w8738, w61440, w4369]
def s7x469 : List W := [w34952, w15, w17476, w244, w3840, w8738, w61440, w4369]
def s7x470 : List W := [w34952, w15, w17476, w240, w3844, w8738, w61440, w4369]
def s7x471 : List W := [w34952, w15, w17476, w240, w3840, w8742, w61440, w4369]
def s7x472 : List W := [w34952, w15, w17476, w240, w3840, w8738, w61444, w4369]
def s7x473 : List W := [w34952, w15, w17476, w240, w3840, w8738, w61440, w4373]
def s7x474 : List W := [w4, w34952, w17487, w240, w3840, w8738, w61440, w4369]
def s7x475 : List W := [w4, w34952, w17476, w240, w3840, w8751, w61440, w4369]
def s7x476 : List W := [w4, w34952, w17476, w240, w3840, w8738, w61440, w4383]
def s7x477 : List W := [w4, w34952, w15, w240, w8738, w20292, w61440, w4369]
def s7x478 : List W := [w4, w34952, w15, w240, w3840, w8738, w4369, w62532]
def s7x479 : List W := [w4, w34952, w15, w17476, w240, w8738, w61440, w7953]
def s7x480 : List W := [w4, w34952, w15, w17476, w240, w3840, w4369, w61986]
def s7x481 : List W := [w34952, w17476, w17487, w240, w3840, w8751, w61440, w4369]
def s7x482 : List W := [w34952, w17476, w17487, w240, w3840, w8738, w61440, w4383]
def s7x483 : List W := [w34952, w15, w17487, w240, w8738, w20292, w61440, w4369]
def s7x484 : List W := [w34952, w15, w17487, w240, w3840, w8738, w4369, w62532]
def s7x485 : List W := [w34952, w15, w17476, w17487, w240, w8738, w61440, w7953]
def s7x486 : List W := [w34952, w15, w17476, w17487, w240, w3840, w4369, w61986]
def s7x487 : List W := [w136, w15, w17476, w240, w3840, w8738, w61440, w4369]
def s7x488 : List W := [w34952, w17476, w240, w255, w3840, w8751, w61440, w4369]
def s7x489 : List W := [w34952, w17476, w240, w255, w3840, w8738, w61440, w4383]
def s7x490 : List W := [w34952, w15, w68, w240, w3840, w8738, w61440, w4369]
def s7x491 : List W := [w34952, w15, w240, w255, w8738, w20292, w61440, w4369]
def s7x492 : List W := [w34952, w15, w240, w255, w3840, w8738, w4369, w62532]
def s7x493 : List W := [w34952, w15, w17476, w255, w8738, w4080, w61440, w4369]
def s7x494 : List W := [w34952, w15, w17476, w255, w3840, w8738, w4369, w61680]
def s7x495 : List W := [w34952, w15, w17476, w240, w255, w8738, w61440, w7953]
def s7x496 : List W := [w34952, w15, w17476, w240, w255, w3840, w4369, w61986]
def s7x497 : List W := [w2056, w15, w17476, w240, w3840, w8738, w61440, w4369]
def s7x498 : List W := [w34952, w17476, w240, w3840, w3855, w8751, w61440, w4369]
def s7x499 : List W := [w34952, w17476, w240, w3840, w3855, w8738, w61440, w4383]
def s7x500 : List W := [w34952, w15, w240, w3855, w8738, w20292, w61440, w4369]
def s7x501 : List W := [w34952, w15, w240, w3840, w3855, w8738, w4369, w62532]
def s7x502 : List W := [w34952, w15, w17476, w240, w3855, w8738, w61440, w7953]
def s7x503 : List W := [w34952, w15, w17476, w240, w3840, w8738, w61440, w7967]
def s7x504 : List W := [w34952, w15, w17476, w240, w3840, w3855, w4369, w61986]
def s7x505 : List W := [w34952, w15, w17476, w240, w3840, w8738, w61442, w4369]
def s7x506 : List W := [w34952, w15, w17476, w240, w3840, w8738, w61440, w4371]
def s7x507 : List W := [w2, w34952, w17476, w240, w3840, w8751, w61440, w4369]
def s7x508 : List W := [w2, w34952, w17476, w240, w3840, w8738, w61440, w4383]
def s7x509 : List W := [w2, w34952, w15, w240, w8738, w20292, w61440, w4369]
def s7x510 : List W := [w2, w34952, w15, w240, w3840, w8738, w4369, w62532]
def s7x511 : List W := [w2, w34952, w15, w17476, w240, w8738, w61440, w7953]
def s7x512 : List W := [w2, w34952, w15, w17476, w240, w3840, w4369, w61986]
def s7x513 : List W := [w34952, w17476, w240, w3840, w8751, w43695, w61440, w4369]
def s7x514 : List W := [w34952, w64, w17476, w240, w3840, w8751, w61440, w4369]
def s7x515 : List W := [w34952, w17476, w240, w17652, w3840, w8751, w61440, w4369]
def s7x516 : List W := [w1024, w34952, w17476, w240, w3840, w8751, w61440, w4369]
def s7x517 : List W := [w34952, w240, w8751, w20292, w61440, w4369]
def s7x518 : List W := [w34952, w17476, w240, w8751, w20292, w61440, w4369]
def s7x519 : List W := [w34952, w240, w3840, w8751, w20292, w61440, w4369]
def s7x520 : List W := [w34952, w17476, w240, w3840, w8751, w20292, w61440, w4369]
def s7x521 : List W := [w34952, w17476, w240, w3840, w8751, w26223, w61440, w4369]
def s7x522 : List W := [w16384, w34952, w17476, w240, w3840, w8751, w61440, w4369]
def s7x523 : List W := [w34952, w17476, w240, w3840, w8751, w4369, w62532]
def s7x524 : List W := [w34952, w17476, w240, w3840, w8751, w61440, w4369, w62532]
def s7x525 : List W := [w34952, w17476, w240, w3840, w8751, w61440, w4369, w21845]
def s7x526 : List W := [w34952, w17476, w240, w8751, w4080, w61440, w4369]
def s7x527 : List W := [w34952, w17476, w240, w3840, w8751, w4080, w61440, w4369]
def s7x528 : List W := [w34952, w32, w17476, w240, w3840, w8751, w61440, w4369]
def s7x529 : List W := [w34952, w17476, w240, w3840, w8751, w8959, w61440, w4369]
def s7x530 : List W := [w34952, w17476, w240, w3840, w8751, w4369, w61680]
def s7x531 : List W := [w34952, w17476, w240, w3840, w8751, w61440, w4369, w61680]
def s7x532 : List W := [w34952, w16, w17476, w240, w3840, w8751, w61440, w4369]
def s7x533 : List W := [w34952, w17476, w240, w3840, w8751, w61440, w4369, w4593]
def s7x534 : List W := [w34952, w17476, w240, w512, w8751, w61440, w4369]
def s7x535 : List W := [w34952, w17476, w240, w512, w3840, w8751, w61440, w4369]
def s7x536 : List W := [w34952, w17476, w240, w3840, w8751, w12079, w61440, w4369]
def s7x537 : List W := [w34952, w17476, w240, w3840, w8751, w61440, w4369, w65280]
def s7x538 : List W := [w256, w34952, w17476, w240, w3840, w8751, w61440, w4369]
def s7x539 : List W := [w34952, w17476, w240, w3840, w8751, w61440, w7953]
def s7x540 : List W := [w34952, w17476, w240, w3840, w8751, w61440, w4369, w7953]
def s7x541 : List W := [w8192, w34952, w17476, w240, w3840, w8751, w61440, w4369]
def s7x542 : List W := [w34952, w17476, w240, w3840, w8751, w61440, w4369, w61999]
def s7x543 : List W := [w1, w34952, w17476, w240, w3840, w8751, w61440, w4369]
def s7x544 : List W := [w34952, w17476, w240, w3840, w8751, w61440, w4369, w13119]
def s7x545 : List W := [w34952, w17476, w240, w3840, w8751, w4096, w4369]
def s7x546 : List W := [w34952, w17476, w240, w3840, w8751, w4096, w61440, w4369]
def s7x547 : List W := [w34952, w17476, w240, w3840, w8751, w61440, w4369, w61713]
def s7x548 : List W := [w34952, w17476, w240, w3840, w8751, w61440, w61455, w4369]
def s7x549 : List W := [w34952, w17476, w240, w3840, w8751, w61440, w4383]
def s7x550 : List W := [w34952, w15, w17476, w240, w3840, w8751, w61440, w4383]
def s7x551 : List W := [w34952, w17476, w240, w3840, w8751, w61440, w4369, w4383]
def s7x552 : List W := [w34952, w15, w240, w8751, w20292, w61440, w4369]
def s7x553 : List W := [w34952, w15, w17476, w240, w8751, w20292, w61440, w4369]
def s7x554 : List W := [w34952, w15, w240, w3840, w8751, w20292, w61440, w4369]
def s7x555 : List W := [w34952, w15, w240, w3840, w8751, w4369, w62532]
def s7x556 : List W := [w34952, w15, w17476, w240, w3840, w8751, w4369, w62532]
def s7x557 : List W := [w34952, w15, w240, w3840, w8751, w61440, w4369, w62532]
def s7x558 : List W := [w34952, w15, w17476, w240, w8751, w4080, w61440, w4369]
def s7x559 : List W := [w34952, w15, w17476, w240, w3840, w8751, w4369, w61680]
def s7x560 : List W := [w34952, w15, w17476, w240, w512, w8751, w61440, w4369]
def s7x561 : List W := [w34952, w15, w17476, w240, w3840, w8751, w61440, w7953]
def s7x562 : List W := [w34952, w15, w17476, w240, w3840, w61440, w4369, w61999]
def s7x563 : List W := [w34952, w15, w17476, w240, w3840, w8751, w4096, w4369]
def s7x564 : List W := [w34952, w240, w8738, w8751, w20292, w61440, w4369]
def s7x565 : List W := [w34952, w17476, w240, w8738, w8751, w20292, w61440, w4369]
def s7x566 : List W := [w34952, w240, w3840, w8738, w8751, w20292, w61440, w4369]
def s7x567 : List W := [w34952, w17476, w240, w3840, w8751, w26214, w61440, w4369]
def s7x568 : List W := [w34952, w17476, w240, w3840, w8738, w8751, w4369, w62532]
def s7x569 : List W := [w34952, w17476, w240, w8738, w8751, w4080, w61440, w4369]
def s7x570 : List W := [w34952, w17476, w240, w3840, w8751, w8946, w61440, w4369]
def s7x571 : List W := [w34952, w17476, w240, w3840, w8738, w8751, w4369, w61680]
def s7x572 : List W := [w34952, w17476, w240, w512, w8738, w8751, w61440, w4369]
def s7x573 : List W := [w34952, w17476, w240, w3840, w12066, w8751, w61440, w4369]
def s7x574 : List W := [w34952, w17476, w240, w8738, w8751, w61440, w7953]
def s7x575 : List W := [w34952, w17476, w240, w3840, w8738, w8751, w61440, w7953]
def s7x576 : List W := [w34952, w17476, w240, w8738, w8751, w61440, w4369, w7953]
def s7x577 : List W := [w34952, w17476, w240, w3840, w8751, w4369, w61986]
def s7x578 : List W := [w34952, w17476, w240, w3840, w8738, w8751, w4369, w61986]
def s7x579 : List W := [w34952, w17476, w240, w3840, w8751, w61440, w4369, w61986]
def s7x580 : List W := [w34952, w17476, w240, w3840, w8751, w61440, w4369, w13107]
def s7x581 : List W := [w34952, w17476, w240, w3840, w8738, w61440, w4369, w13119]
def s7x582 : List W := [w34952, w17476, w240, w3840, w8738, w8751, w4096, w4369]
def s7x583 : List W := [w34952, w17476, w240, w3840, w8738, w8751, w61440, w4383]
def s7x584 : List W := [w34952, w15, w240, w8738, w8751, w20292, w61440, w4369]
def s7x585 : List W := [w34952, w15, w240, w3840, w8738, w8751, w4369, w62532]
def s7x586 : List W := [w34952, w15, w17476, w240, w8738, w8751, w61440, w7953]
def s7x587 : List W := [w34952, w15, w17476, w240, w3840, w8751, w4369, w61986]
def s7x588 : List W := [w32776, w15, w17476, w240, w3840, w8738, w61440, w4369]
def s7x589 : List W := [w34952, w17476, w240, w3840, w8738, w61440, w61455, w4383]
def s7x590 : List W := [w34952, w15, w240, w8738, w20292, w61440, w61455, w4369]
def s7x591 : List W := [w34952, w15, w240, w3840, w8738, w61455, w4369, w62532]
def s7x592 : List W := [w34952, w15, w17476, w240, w8738, w61440, w61455, w7953]
def s7x593 : List W := [w34952, w15, w17476, w240, w3840, w61455, w4369, w61986]
def s7x594 : List W := [w34952, w15, w17476, w240, w3841, w8738, w61440, w4369]
def s7x595 : List W := [w34952, w15, w17476, w240, w3840, w8739, w61440, w4369]
def s7x596 : List W := [w1, w34952, w17476, w240, w3840, w8738, w61440, w4383]
def s7x597 : List W := [w1, w34952, w15, w240, w8738, w20292, w61440, w4369]
def s7x598 : List W := [w1, w34952, w15, w240, w3840, w8738, w4369, w62532]
def s7x599 : List W := [w1, w34952, w15, w17476, w240, w8738, w61440, w7953]
def s7x600 : List W := [w1, w34952, w15, w17476, w240, w3840, w4369, w61986]
def s7x601 : List W := [w34952, w17476, w240, w3840, w8738, w61440, w4383, w39327]
def s7x602 : List W := [w34952, w64, w17476, w240, w3840, w8738, w61440, w4383]
def s7x603 : List W := [w34952, w17476, w240, w17652, w3840, w8738, w61440, w4383]
def s7x604 : List W := [w1024, w34952, w17476, w240, w3840, w8738, w61440, w4383]
def s7x605 : List W := [w34952, w17476, w240, w8738, w20292, w61440, w4383]
def s7x606 : List W := [w34952, w17476, w240, w3840, w8738, w20292, w61440, w4383]
def s7x607 : List W := [w34952, w17476, w240, w3840, w8738, w26214, w61440, w4383]
def s7x608 : List W := [w16384, w34952, w17476, w240, w3840, w8738, w61440, w4383]
def s7x609 : List W := [w34952, w240, w3840, w8738, w4383, w62532]
def s7x610 : List W := [w34952, w17476, w240, w3840, w8738, w4383, w62532]
def s7x611 : List W := [w34952, w240, w3840, w8738, w61440, w4383, w62532]
def s7x612 : List W := [w34952, w17476, w240, w3840, w8738, w61440, w4383, w62532]
def s7x613 : List W := [w34952, w17476, w240, w3840, w8738, w61440, w4383, w21855]
def s7x614 : List W := [w34952, w17476, w240, w8738, w4080, w61440, w4383]
def s7x615 : List W := [w34952, w17476, w240, w3840, w8738, w4080, w61440, w4383]
def s7x616 : List W := [w34952, w32, w17476, w240, w3840, w8738, w61440, w4383]
def s7x617 : List W := [w34952, w17476, w240, w3840, w8738, w8946, w61440, w4383]
def s7x618 : List W := [w34952, w17476, w240, w3840, w8738, w4383, w61680]
def s7x619 : List W := [w34952, w17476, w240, w3840, w8738, w61440, w4383, w61680]
def s7x620 : List W := [w34952, w16, w17476, w240, w3840, w8738, w61440, w4383]
def s7x621 : List W := [w34952, w17476, w240, w3840, w8738, w61440, w4383, w4607]
def s7x622 : List W := [w34952, w17476, w240, w512, w8738, w61440, w4383]
def s7x623 : List W := [w34952, w17476, w240, w512, w3840, w8738, w61440, w4383]
def s7x624 : List W := [w34952, w17476, w240, w3840, w8738, w12066, w61440, w4383]
def s7x625 : List W := [w34952, w17476, w240, w3840, w8738, w61440, w4383, w65280]
def s7x626 : List W := [w256, w34952, w17476, w240, w3840, w8738, w61440, w4383]
def s7x627 : List W := [w34952, w17476, w240, w3840, w8738, w61440, w4383, w7967]
def s7x628 : List W := [w8192, w34952, w17476, w240, w3840, w8738, w61440, w4383]
def s7x629 : List W := [w34952, w17476, w240, w3840, w61440, w4383, w61986]
def s7x630 : List W := [w34952, w17476, w240, w3840, w8738, w61440, w4383, w61986]
def s7x631 : List W := [w34952, w17476, w240, w3840, w8738, w61440, w4383, w13119]
def s7x632 : List W := [w34952, w17476, w240, w3840, w8738, w4096, w4383]
def s7x633 : List W := [w34952, w17476, w240, w3840, w8738, w4096, w61440, w4383]
def s7x634 : List W := [w34952, w17476, w240, w3840, w8738, w61440, w4383, w61727]
def s7x635 : List W := [w34952, w15, w240, w8738, w20292, w61440, w4383]
def s7x636 : List W := [w34952, w15, w17476, w240, w8738, w20292, w61440, w4383]
def s7x637 : List W := [w34952, w15, w240, w3840, w8738, w20292, w61440, w4383]
def s7x638 : List W := [w34952, w15, w240, w3840, w8738, w4383, w62532]
def s7x639 : List W := [w34952, w15, w17476, w240, w3840, w8738, w4383, w62532]
def s7x640 : List W := [w34952, w15, w240, w3840, w8738, w61440, w4383, w62532]
def s7x641 : List W := [w34952, w15, w17476, w240, w8738, w4080, w61440, w4383]
def s7x642 : List W := [w34952, w15, w17476, w240, w3840, w8738, w4383, w61680]
def s7x643 : List W := [w34952, w15, w17476, w240, w512, w8738, w61440, w4383]
def s7x644 : List W := [w34952, w15, w17476, w240, w3840, w61440, w4383, w61986]
def s7x645 : List W := [w34952, w15, w17476, w240, w3840, w8738, w4096, w4383]
def s7x646 : List W := [w34952, w17476, w240, w8738, w20292, w61440, w4369, w4383]
def s7x647 : List W := [w34952, w240, w3840, w8738, w4369, w4383, w62532]
def s7x648 : List W := [w34952, w17476, w240, w3840, w8738, w4369, w4383, w62532]
def s7x649 : List W := [w34952, w240, w3840, w8738, w61440, w4369, w4383, w62532]
def s7x650 : List W := [w34952, w17476, w240, w3840, w8738, w61440, w4383, w21845]
def s7x651 : List W := [w34952, w17476, w240, w8738, w4080, w61440, w4369, w4383]
def s7x652 : List W := [w34952, w17476, w240, w3840, w8738, w4369, w4383, w61680]
def s7x653 : List W := [w34952, w17476, w240, w3840, w8738, w61440, w4383, w4593]
def s7x654 : List W := [w34952, w17476, w240, w512, w8738, w61440, w4369, w4383]
def s7x655 : List W := [w34952, w17476, w240, w8738, w61440, w4383, w7953]
def s7x656 : List W := [w34952, w17476, w240, w3840, w8738, w61440, w4383, w7953]
def s7x657 : List W := [w34952, w17476, w240, w8738, w61440, w4369, w4383, w7953]
def s7x658 : List W := [w34952, w17476, w240, w3840, w4369, w4383, w61986]
def s7x659 : List W := [w34952, w17476, w240, w3840, w8738, w4369, w4383, w61986]
def s7x660 : List W := [w34952, w17476, w240, w3840, w61440, w4369, w4383, w61986]
def s7x661 : List W := [w34952, w17476, w240, w3840, w8738, w61440, w4383, w13107]
def s7x662 : List W := [w34952, w17476, w240, w3840, w8738, w4096, w4369, w4383]
def s7x663 : List W := [w34952, w17476, w240, w3840, w8738, w61440, w61713, w4383]
def s7x664 : List W := [w34952, w15, w240, w8738, w20292, w61440, w4369, w4383]
def s7x665 : List W := [w34952, w15, w240, w3840, w8738, w4369, w4383, w62532]
def s7x666 : List W := [w34952, w15, w17476, w240, w8738, w61440, w4383, w7953]
def s7x667 : List W := [w34952, w15, w17476, w240, w3840, w4369, w4383, w61986]
def s7x668 : List W := [w15, w17476, w35016, w240, w3840, w8738, w61440, w4369]
def s7x669 : List W := [w34952, w17476, w79, w240, w3840, w8738, w61440, w4369]
def s7x670 : List W := [w34952, w15, w17476, w240, w8738, w3904, w61440, w4369]
def s7x671 : List W := [w34952, w15, w17476, w240, w3840, w8802, w61440, w4369]
def s7x672 : List W := [w34952, w15, w17476, w240, w3840, w8738, w4369, w61504]
def s7x673 : List W := [w34952, w15, w17476, w240, w3840, w8738, w61440, w4433]
def s7x674 : List W := [w34952, w15, w64, w17652, w3840, w8738, w61440, w4369]
def s7x675 : List W := [w34952, w15, w64, w240, w8738, w20292, w61440, w4369]
def s7x676 : List W := [w34952, w15, w64, w240, w3840, w8738, w4369, w62532]
def s7x677 : List W := [w34952, w15, w64, w17476, w240, w8738, w61440, w7953]
def s7x678 : List W := [w34952, w15, w64, w17476, w240, w3840, w4369, w61986]
def s7x679 : List W := [w34952, w15, w240, w17652, w8738, w20292, w61440, w4369]
def s7x680 : List W := [w34952, w15, w240, w17652, w3840, w8738, w4369, w62532]
def s7x681 : List W := [w34952, w15, w17476, w240, w8738, w20468, w61440, w4369]
def s7x682 : List W := [w34952, w15, w17476, w240, w3840, w8738, w4369, w62708]
def s7x683 : List W := [w34952, w15, w17476, w240, w17652, w8738, w61440, w7953]
def s7x684 : List W := [w34952, w15, w17476, w240, w17652, w3840, w4369, w61986]
def s7x685 : List W := [w35976, w15, w17476, w240, w3840, w8738, w61440, w4369]
def s7x686 : List W := [w34952, w15, w17476, w240, w3840, w8738, w62464, w4369]
def s7x687 : List W := [w34952, w15, w17476, w240, w3840, w8738, w61440, w5393]
def s7x688 : List W := [w1024, w34952, w15, w240, w8738, w20292, w61440, w4369]
def s7x689 : List W := [w1024, w34952, w15, w240, w3840, w8738, w4369, w62532]
def s7x690 : List W := [w1024, w34952, w15, w17476, w240, w8738, w61440, w7953]
def s7x691 : List W := [w1024, w34952, w15, w17476, w240, w3840, w4369, w61986]
def s7x692 : List W := [w15, w240, w8738, w20292, w53196, w61440, w4369]
def s7x693 : List W := [w34952, w15, w240, w8738, w20292, w53196, w61440, w4369]
def s7x694 : List W := [w34952, w15, w240, w8738, w20292, w20303, w61440, w4369]
def s7x695 : List W := [w34952, w15, w32, w240, w8738, w20292, w61440, w4369]
def s7x696 : List W := [w34952, w15, w240, w8738, w20292, w8946, w61440, w4369]
def s7x697 : List W := [w34952, w15, w240, w8738, w20292, w20468, w61440, w4369]
def s7x698 : List W := [w34952, w15, w240, w8738, w20292, w4369, w61680]
def s7x699 : List W := [w34952, w15, w240, w8738, w20292, w61440, w4369, w61680]
def s7x700 : List W := [w34952, w15, w16, w240, w8738, w20292, w61440, w4369]
def s7x701 : List W := [w34952, w15, w240, w8738, w20292, w61440, w4369, w4593]
def s7x702 : List W := [w34952, w15, w240, w512, w8738, w20292, w61440, w4369]
def s7x703 : List W := [w34952, w15, w240, w8738, w20292, w28518, w61440, w4369]
def s7x704 : List W := [w8192, w34952, w15, w240, w8738, w20292, w61440, w4369]
def s7x705 : List W := [w34952, w15, w240, w8738, w20292, w4369, w61986]
def s7x706 : List W := [w34952, w15, w240, w8738, w20292, w61440, w4369, w61986]
def s7x707 : List W := [w34952, w15, w240, w8738, w20292, w61440, w4369, w13107]
def s7x708 : List W := [w16384, w34952, w15, w240, w8738, w20292, w61440, w4369]
def s7x709 : List W := [w34952, w15, w240, w8738, w20292, w61440, w4369, w65348]
def s7x710 : List W := [w256, w34952, w15, w240, w8738, w20292, w61440, w4369]
def s7x711 : List W := [w34952, w15, w240, w8738, w20292, w61440, w4369, w24405]
def s7x712 : List W := [w34952, w15, w240, w8738, w20292, w4096, w4369]
def s7x713 : List W := [w34952, w15, w240, w8738, w20292, w4096, w61440, w4369]
def s7x714 : List W := [w34952, w15, w240, w8738, w20292, w61440, w4369, w61713]
def s7x715 : List W := [w15, w17476, w240, w8738, w20292, w53196, w61440, w4369]
def s7x716 : List W := [w34952, w15, w240, w8738, w20292, w26214, w61440, w4369]
def s7x717 : List W := [w34952, w15, w240, w8738, w20292, w4369, w62532]
def s7x718 : List W := [w34952, w15, w17476, w240, w8738, w20292, w4369, w62532]
def s7x719 : List W := [w34952, w15, w240, w8738, w20292, w61440, w4369, w62532]
def s7x720 : List W := [w34952, w15, w240, w8738, w20292, w61440, w4369, w21845]
def s7x721 : List W := [w34952, w15, w17476, w240, w8738, w20292, w4369, w61680]
def s7x722 : List W := [w34952, w15, w17476, w240, w8738, w20292, w4369, w61986]
def s7x723 : List W := [w34952, w15, w17476, w240, w8738, w61440, w4369, w24405]
def s7x724 : List W := [w34952, w15, w17476, w240, w8738, w20292, w4096, w4369]
def s7x725 : List W := [w15, w240, w3840, w8738, w20292, w53196, w61440, w4369]
def s7x726 : List W := [w34952, w15, w240, w8738, w20292, w4080, w61440, w4369]
def s7x727 : List W := [w34952, w15, w240, w3840, w8738, w20292, w4369, w61680]
def s7x728 : List W := [w34952, w15, w240, w8738, w12066, w20292, w61440, w4369]
def s7x729 : List W := [w34952, w15, w240, w8738, w20292, w61440, w4369, w65280]
def s7x730 : List W := [w34952, w15, w240, w8738, w20292, w61440, w7953]
def s7x731 : List W := [w34952, w15, w240, w3840, w8738, w20292, w61440, w7953]
def s7x732 : List W := [w34952, w15, w240, w8738, w20292, w61440, w4369, w7953]
def s7x733 : List W := [w34952, w15, w240, w3840, w20292, w4369, w61986]
def s7x734 : List W := [w34952, w15, w240, w3840, w8738, w20292, w4369, w61986]
def s7x735 : List W := [w34952, w15, w240, w3840, w20292, w61440, w4369, w61986]
def s7x736 : List W := [w34952, w15, w240, w3840, w8738, w61440, w4369, w65348]
def s7x737 : List W := [w34952, w15, w240, w3840, w8738, w20292, w4096, w4369]
def s7x738 : List W := [w34952, w15, w240, w3840, w8738, w20292, w4369, w62532]
def s7x739 : List W := [w34952, w15, w17476, w240, w8738, w20292, w61440, w7953]
def s7x740 : List W := [w34952, w15, w17476, w240, w3840, w20292, w4369, w61986]
def s7x741 : List W := [w34952, w15, w240, w3840, w8738, w26214, w4369, w62532]
def s7x742 : List W := [w34952, w15, w17476, w240, w512, w26214, w61440, w4369]
def s7x743 : List W := [w34952, w15, w17476, w240, w1536, w8738, w61440, w4369]
def s7x744 : List W := [w34952, w15, w17476, w240, w8738, w26214, w61440, w7953]
def s7x745 : List W := [w34952, w15, w17476, w240, w3840, w26214, w4369, w61986]
def s7x746 : List W := [w34952, w15, w17476, w240, w3840, w8738, w4369, w63078]
def s7x747 : List W := [w51336, w15, w17476, w240, w3840, w8738, w61440, w4369]
def s7x748 : List W := [w34952, w15, w17476, w240, w20224, w8738, w61440, w4369]
def s7x749 : List W := [w34952, w15, w17476, w240, w3840, w25122, w61440, w4369]
def s7x750 : List W := [w16384, w34952, w15, w240, w3840, w8738, w4369, w62532]
def s7x751 : List W := [w16384, w34952, w15, w17476, w240, w8738, w61440, w7953]
def s7x752 : List W := [w16384, w34952, w15, w17476, w240, w3840, w4369, w61986]
def s7x753 : List W := [w15, w240, w3840, w8738, w4369, w62532, w64716]
def s7x754 : List W := [w34952, w15, w240, w3840, w8738, w4369, w62532, w64716]
def s7x755 : List W := [w34952, w15, w240, w3840, w8738, w4369, w62532, w62543]
def s7x756 : List W := [w34952, w15, w240, w8738, w4080, w4369, w62532]
def s7x757 : List W := [w34952, w15, w240, w3840, w8738, w4080, w4369, w62532]
def s7x758 : List W := [w34952, w15, w32, w240, w3840, w8738, w4369, w62532]
def s7x759 : List W := [w34952, w15, w240, w3840, w8738, w8946, w4369, w62532]
def s7x760 : List W := [w34952, w15, w16, w240, w3840, w8738, w4369, w62532]
def s7x761 : List W := [w34952, w15, w240, w3840, w8738, w4369, w62532, w4593]
def s7x762 : List W := [w34952, w15, w240, w3840, w8738, w4369, w62532, w62708]
def s7x763 : List W := [w34952, w15, w240, w512, w8738, w4369, w62532]
def s7x764 : List W := [w34952, w15, w240, w512, w3840, w8738, w4369, w62532]
def s7x765 : List W := [w34952, w15, w240, w3840, w8738, w12066, w4369, w62532]
def s7x766 : List W := [w256, w34952, w15, w240, w3840, w8738, w4369, w62532]
def s7x767 : List W := [w34952, w15, w240, w8738, w4369, w62532, w7953]
def s7x768 : List W := [w34952, w15, w240, w3840, w8738, w4369, w62532, w7953]
def s7x769 : List W := [w34952, w15, w240, w3840, w8738, w4369, w62532, w65348]
def s7x770 : List W := [w34952, w15, w240, w3840, w8738, w4369, w62532, w13107]
def s7x771 : List W := [w8192, w34952, w15, w240, w3840, w8738, w4369, w62532]
def s7x772 : List W := [w34952, w15, w240, w3840, w8738, w4369, w62532, w63078]
def s7x773 : List W := [w34952, w15, w240, w3840, w8738, w4096, w4369, w62532]
def s7x774 : List W := [w34952, w15, w240, w3840, w8738, w4369, w62532, w62805]
def s7x775 : List W := [w15, w17476, w240, w3840, w8738, w4369, w62532, w64716]
def s7x776 : List W := [w34952, w15, w240, w3840, w8738, w4369, w62532, w21845]
def s7x777 : List W := [w34952, w15, w17476, w240, w8738, w4080, w4369, w62532]
def s7x778 : List W := [w34952, w15, w17476, w240, w512, w8738, w4369, w62532]
def s7x779 : List W := [w34952, w15, w17476, w240, w8738, w4369, w62532, w7953]
def s7x780 : List W := [w15, w240, w3840, w8738, w61440, w4369, w62532, w64716]
def s7x781 : List W := [w34952, w15, w240, w8738, w4080, w61440, w4369, w62532]
def s7x782 : List W := [w34952, w15, w240, w3840, w8738, w4369, w62532, w61680]
def s7x783 : List W := [w34952, w15, w240, w512, w8738, w61440, w4369, w62532]
def s7x784 : List W := [w34952, w15, w240, w3840, w8738, w4369, w62532, w65280]
def s7x785 : List W := [w34952, w15, w240, w8738, w61440, w62532, w7953]
def s7x786 : List W := [w34952, w15, w240, w3840, w8738, w61440, w62532, w7953]
def s7x787 : List W := [w34952, w15, w240, w8738, w61440, w4369, w62532, w7953]
def s7x788 : List W := [w34952, w15, w240, w3840, w4369, w62532, w61986]
def s7x789 : List W := [w34952, w15, w240, w3840, w8738, w4369, w62532, w61986]
def s7x790 : List W := [w34952, w15, w240, w3840, w61440, w4369, w62532, w61986]
def s7x791 : List W := [w34952, w15, w240, w3840, w8738, w4369, w61713, w62532]
def s7x792 : List W := [w34952, w15, w17476, w240, w8738, w61440, w62532, w7953]
def s7x793 : List W := [w34952, w15, w17476, w240, w3840, w4369, w62532, w61986]
def s7x794 : List W := [w34952, w15, w17476, w240, w8738, w61440, w21845, w7953]
def s7x795 : List W := [w34952, w15, w17476, w240, w3840, w4369, w21845, w61986]
def s7x796 : List W := [w34952, w15, w17476, w240, w3840, w8738, w4096, w21845]
def s7x797 : List W := [w34952, w15, w17476, w240, w3840, w8738, w20480, w4369]
def s7x798 : List W := [w15, w17476, w240, w8738, w4080, w36856, w61440, w4369]
def s7x799 : List W := [w34952, w15, w17476, w8738, w4080, w8946, w61440, w4369]
def s7x800 : List W := [w34952, w15, w17476, w8738, w4080, w4369, w61680]
def s7x801 : List W := [w34952, w15, w17476, w240, w8738, w4080, w4369, w61680]
def s7x802 : List W := [w34952, w15, w17476, w8738, w4080, w61440, w4369, w61680]
def s7x803 : List W := [w34952, w15, w17476, w240, w544, w61440, w4369]
def s7x804 : List W := [w34952, w15, w17476, w240, w544, w8738, w61440, w4369]
def s7x805 : List W := [w34952, w15, w17476, w240, w544, w4080, w61440, w4369]
def s7x806 : List W := [w34952, w15, w17476, w240, w4080, w4369, w61986]
def s7x807 : List W := [w34952, w15, w17476, w240, w8738, w4080, w4369, w61986]
def s7x808 : List W := [w34952, w15, w17476, w240, w4080, w61440, w4369, w61986]
def s7x809 : List W := [w34952, w15, w17476, w240, w8738, w61440, w4369, w8177]
def s7x810 : List W := [w34952, w15, w17476, w240, w8738, w4080, w4096, w4369]
def s7x811 : List W := [w34952, w15, w17476, w3840, w8738, w4080, w4369, w61680]
def s7x812 : List W := [w34952, w15, w17476, w240, w8738, w4080, w61440, w7953]
def s7x813 : List W := [w34952, w15, w17476, w240, w3840, w544, w61440, w4369]
def s7x814 : List W := [w34952, w15, w17476, w240, w3840, w4080, w4369, w61986]
def s7x815 : List W := [w15, w34984, w17476, w240, w3840, w8738, w61440, w4369]
def s7x816 : List W := [w34952, w47, w17476, w240, w3840, w8738, w61440, w4369]
def s7x817 : List W := [w34952, w15, w17508, w240, w3840, w8738, w61440, w4369]
def s7x818 : List W := [w34952, w15, w17476, w240, w3872, w8738, w61440, w4369]
def s7x819 : List W := [w34952, w15, w17476, w240, w3840, w8738, w4369, w61472]
def s7x820 : List W := [w34952, w15, w17476, w240, w3840, w8738, w61440, w4401]
def s7x821 : List W := [w34952, w15, w32, w17476, w3840, w8946, w61440, w4369]
def s7x822 : List W := [w34952, w15, w32, w17476, w240, w512, w61440, w4369]
def s7x823 : List W := [w34952, w15, w32, w17476, w240, w8738, w61440, w7953]
def s7x824 : List W := [w34952, w15, w32, w17476, w240, w3840, w4369, w61986]
def s7x825 : List W := [w34952, w15, w17476, w240, w8738, w8946, w61440, w7953]
def s7x826 : List W := [w34952, w15, w17476, w240, w3840, w8946, w4369, w61986]
def s7x827 : List W := [w34952, w15, w17476, w240, w3840, w8738, w4369, w62194]
def s7x828 : List W := [w15, w17476, w240, w3840, w8738, w4369, w61680, w63736]
def s7x829 : List W := [w34952, w15, w17476, w3840, w8738, w4369, w4593, w61680]
def s7x830 : List W := [w34952, w15, w17476, w240, w512, w8738, w4369, w61680]
def s7x831 : List W := [w34952, w15, w17476, w240, w8738, w61680, w7953]
def s7x832 : List W := [w34952, w15, w17476, w240, w3840, w8738, w61680, w7953]
def s7x833 : List W := [w34952, w15, w17476, w240, w8738, w4369, w61680, w7953]
def s7x834 : List W := [w34952, w15, w17476, w240, w3840, w8738, w4112]
def s7x835 : List W := [w34952, w15, w17476, w240, w3840, w8738, w4112, w4369]
def s7x836 : List W := [w34952, w15, w17476, w240, w3840, w8738, w4112, w61680]
def s7x837 : List W := [w34952, w15, w17476, w240, w8738, w61440, w61680, w7953]
def s7x838 : List W := [w34952, w15, w17476, w240, w3840, w4369, w61680, w61986]
def s7x839 : List W := [w34952, w15, w17476, w240, w3840, w8738, w61440, w4112]
def s7x840 : List W := [w15, w34968, w17476, w240, w3840, w8738, w61440, w4369]
def s7x841 : List W := [w34952, w31, w17476, w240, w3840, w8738, w61440, w4369]
def s7x842 : List W := [w34952, w15, w17492, w240, w3840, w8738, w61440, w4369]
def s7x843 : List W := [w34952, w15, w17476, w240, w3856, w8738, w61440, w4369]
def s7x844 : List W := [w34952, w15, w17476, w240, w3840, w8754, w61440, w4369]
def s7x845 : List W := [w34952, w15, w17476, w240, w3840, w8738, w4369, w61456]
def s7x846 : List W := [w34952, w15, w16, w17476, w3840, w8738, w61440, w4593]
def s7x847 : List W := [w34952, w15, w16, w17476, w240, w8738, w61440, w7953]
def s7x848 : List W := [w34952, w15, w16, w17476, w240, w3840, w4369, w61986]
def s7x849 : List W := [w34952, w15, w16, w17476, w240, w3840, w8738, w4096]
def s7x850 : List W := [w34952, w15, w17476, w240, w8738, w61440, w4593, w7953]
def s7x851 : List W := [w34952, w15, w17476, w240, w3840, w4369, w4593, w61986]
def s7x852 : List W := [w15, w17476, w240, w35464, w8738, w61440, w4369]
def s7x853 : List W := [w34952, w15, w17476, w240, w35464, w8738, w61440, w4369]
def s7x854 : List W := [w15, w17476, w240, w512, w35464, w8738, w61440, w4369]
def s7x855 : List W := [w34952, w17476, w240, w512, w527, w8738, w61440, w4369]
def s7x856 : List W := [w34952, w15, w240, w8738, w17988, w61440, w4369]
def s7x857 : List W := [w34952, w15, w17476, w240, w8738, w17988, w61440, w4369]
def s7x858 : List W := [w34952, w15, w240, w512, w8738, w17988, w61440, w4369]
def s7x859 : List W := [w34952, w15, w17476, w8738, w752, w61440, w4369]
def s7x860 : List W := [w34952, w15, w17476, w240, w8738, w752, w61440, w4369]
def s7x861 : List W := [w34952, w15, w17476, w512, w8738, w752, w61440, w4369]
def s7x862 : List W := [w34952, w15, w17476, w240, w512, w8738, w4369, w61952]
def s7x863 : List W := [w34952, w15, w17476, w240, w8738, w61440, w4881]
def s7x864 : List W := [w34952, w15, w17476, w240, w512, w8738, w61440, w4881]
def s7x865 : List W := [w34952, w15, w17476, w240, w8738, w61440, w4369, w4881]
def s7x866 : List W := [w34952, w15, w17476, w240, w512, w4369, w61986]
def s7x867 : List W := [w34952, w15, w17476, w240, w512, w8738, w4369, w61986]
def s7x868 : List W := [w34952, w15, w17476, w240, w512, w61440, w4369, w61986]
def s7x869 : List W := [w34952, w15, w17476, w240, w512, w61440, w4369, w13107]
def s7x870 : List W := [w34952, w15, w17476, w240, w512, w8738, w4096, w4369]
def s7x871 : List W := [w15, w17476, w240, w3840, w35464, w8738, w61440, w4369]
def s7x872 : List W := [w34952, w17476, w240, w3840, w527, w8738, w61440, w4369]
def s7x873 : List W := [w34952, w15, w240, w3840, w8738, w17988, w61440, w4369]
def s7x874 : List W := [w34952, w15, w17476, w3840, w8738, w752, w61440, w4369]
def s7x875 : List W := [w34952, w15, w17476, w240, w3840, w8738, w4369, w61952]
def s7x876 : List W := [w34952, w15, w17476, w240, w3840, w8738, w61440, w4881]
def s7x877 : List W := [w34952, w15, w17476, w240, w512, w12066, w61440, w4369]
def s7x878 : List W := [w34952, w15, w17476, w240, w512, w8738, w61440, w7953]
def s7x879 : List W := [w34952, w15, w17476, w240, w512, w3840, w4369, w61986]
def s7x880 : List W := [w34952, w15, w17476, w240, w8738, w12066, w61440, w7953]
def s7x881 : List W := [w34952, w15, w17476, w240, w3840, w12066, w4369, w61986]
def s7x882 : List W := [w34952, w15, w17476, w240, w8738, w61440, w65280, w7953]
def s7x883 : List W := [w34952, w15, w17476, w240, w3840, w4369, w65280, w61986]
def s7x884 : List W := [w35208, w15, w17476, w240, w3840, w8738, w61440, w4369]
def s7x885 : List W := [w34952, w271, w17476, w240, w3840, w8738, w61440, w4369]
def s7x886 : List W := [w34952, w15, w17732, w240, w3840, w8738, w61440, w4369]
def s7x887 : List W := [w256, w34952, w15, w17476, w240, w8738, w61440, w7953]
def s7x888 : List W := [w256, w34952, w15, w17476, w240, w3840, w4369, w61986]
def s7x889 : List W := [w34952, w15, w17476, w240, w8738, w61440, w7953, w40857]
def s7x890 : List W := [w34952, w15, w17476, w240, w8738, w61440, w7953, w7967]
def s7x891 : List W := [w34952, w15, w17476, w240, w8738, w61440, w7953, w24405]
def s7x892 : List W := [w34952, w15, w17476, w240, w8738, w61440, w7953, w8177]
def s7x893 : List W := [w8192, w34952, w15, w17476, w240, w8738, w61440, w7953]
def s7x894 : List W := [w34952, w15, w17476, w240, w7953, w61986]
def s7x895 : List W := [w34952, w15, w17476, w240, w8738, w7953, w61986]
def s7x896 : List W := [w34952, w15, w17476, w240, w61440, w7953, w61986]
def s7x897 : List W := [w34952, w15, w17476, w240, w8738, w61440, w7953, w61986]
def s7x898 : List W := [w34952, w15, w17476, w240, w8738, w61440, w7953, w16179]
def s7x899 : List W := [w34952, w15, w17476, w240, w8738, w4096, w7953]
def s7x900 : List W := [w34952, w15, w17476, w240, w8738, w4096, w61440, w7953]
def s7x901 : List W := [w34952, w15, w17476, w240, w8738, w61440, w7953, w65297]
def s7x902 : List W := [w34952, w15, w17476, w240, w3840, w7953, w61986]
def s7x903 : List W := [w34952, w15, w17476, w240, w3840, w8738, w7953, w61986]
def s7x904 : List W := [w34952, w15, w17476, w240, w3840, w61440, w7953, w61986]
def s7x905 : List W := [w34952, w15, w17476, w240, w3840, w8738, w4096, w7953]
def s7x906 : List W := [w34952, w15, w17476, w240, w4369, w7953, w61986]
def s7x907 : List W := [w34952, w15, w17476, w240, w8738, w4369, w7953, w61986]
def s7x908 : List W := [w34952, w15, w17476, w240, w61440, w4369, w7953, w61986]
def s7x909 : List W := [w34952, w15, w17476, w240, w8738, w61440, w7953, w13107]
def s7x910 : List W := [w34952, w15, w17476, w240, w8738, w4096, w4369, w7953]
def s7x911 : List W := [w34952, w15, w17476, w240, w8738, w61440, w61713, w7953]
def s7x912 : List W := [w34952, w15, w17476, w240, w3840, w4369, w7953, w61986]
def s7x913 : List W := [w43144, w15, w17476, w240, w3840, w8738, w61440, w4369]
def s7x914 : List W := [w34952, w8207, w17476, w240, w3840, w8738, w61440, w4369]
def s7x915 : List W := [w34952, w15, w25668, w240, w3840, w8738, w61440, w4369]
def s7x916 : List W := [w8192, w34952, w15, w17476, w240, w3840, w4369, w61986]
def s7x917 : List W := [w34952, w15, w17476, w240, w3840, w4369, w61986, w64170]
def s7x918 : List W := [w34952, w15, w17476, w240, w3840, w4369, w61986, w61999]
def s7x919 : List W := [w34952, w15, w17476, w240, w3840, w4369, w61986, w63078]
def s7x920 : List W := [w34952, w15, w17476, w240, w3840, w4369, w61986, w62194]
def s7x921 : List W := [w34952, w15, w17476, w240, w3840, w4369, w61986, w65314]
def s7x922 : List W := [w34952, w15, w17476, w240, w3840, w4096, w4369, w61986]
def s7x923 : List W := [w34952, w15, w17476, w240, w3840, w4369, w61986, w62259]
def s7x924 : List W := [w34952, w15, w17476, w240, w3840, w4369, w61986, w13107]
def s7x925 : List W := [w34952, w15, w17476, w240, w3840, w4369, w61713, w61986]
def s7x926 : List W := [w34952, w15, w17476, w240, w768, w8738, w61440, w4369]
def s7x927 : List W := [w34952, w15, w17476, w240, w3840, w8738, w4096, w13107]
def s7x928 : List W := [w34952, w15, w17476, w240, w3840, w8738, w12288, w4369]
def s7x929 : List W := [w15, w17476, w240, w3840, w8738, w39048, w4369]
def s7x930 : List W := [w34952, w15, w17476, w240, w3840, w8738, w39048, w4369]
def s7x931 : List W := [w15, w17476, w240, w3840, w8738, w4096, w39048, w4369]
def s7x932 : List W := [w34952, w17476, w240, w3840, w8738, w4096, w4111, w4369]
def s7x933 : List W := [w34952, w15, w240, w3840, w8738, w4369, w21572]
def s7x934 : List W := [w34952, w15, w17476, w240, w3840, w8738, w4369, w21572]
def s7x935 : List W := [w34952, w15, w240, w3840, w8738, w4096, w4369, w21572]
def s7x936 : List W := [w34952, w15, w17476, w3840, w8738, w4369, w4336]
def s7x937 : List W := [w34952, w15, w17476, w240, w3840, w8738, w4369, w4336]
def s7x938 : List W := [w34952, w15, w17476, w3840, w8738, w4096, w4369, w4336]
def s7x939 : List W := [w34952, w15, w17476, w240, w8738, w4096, w4369, w7936]
def s7x940 : List W := [w34952, w15, w17476, w240, w3840, w4369, w12834]
def s7x941 : List W := [w34952, w15, w17476, w240, w3840, w8738, w4369, w12834]
def s7x942 : List W := [w34952, w15, w17476, w240, w3840, w4096, w4369, w12834]
def s7x943 : List W := [w15, w17476, w240, w3840, w8738, w61440, w39048, w4369]
def s7x944 : List W := [w34952, w17476, w240, w3840, w8738, w61440, w4111, w4369]
def s7x945 : List W := [w34952, w15, w240, w3840, w8738, w61440, w4369, w21572]
def s7x946 : List W := [w34952, w15, w17476, w3840, w8738, w61440, w4369, w4336]
def s7x947 : List W := [w34952, w15, w17476, w240, w8738, w61440, w4369, w7936]
def s7x948 : List W := [w34952, w15, w17476, w240, w3840, w61440, w4369, w12834]
def s7x949 : List W := [w34952, w15, w17476, w240, w3840, w8738, w4096, w61713]
def s8x0 : List W := [w8, w15, w17476, w240, w3840, w8738, w61440, w4369]
def s8x1 : List W := [w8, w34952, w15, w17476, w240, w3840, w8738, w61440, w4369]
def s8x2 : List W := [w34952, w15, w34959, w17476, w240, w3840, w8738, w61440, w4369]
def s8x3 : List W := [w0, w34952, w15, w17476, w240, w3840, w8738, w61440, w4369]
def s8x4 : List W := [w15, w17476, w52428, w240, w3840, w8738, w61440, w4369]
def s8x5 : List W := [w34952, w15, w17476, w52428, w240, w3840, w8738, w61440, w4369]
def s8x6 : List W := [w128, w34952, w15, w17476, w240, w3840, w8738, w61440, w4369]
def s8x7 : List W := [w15, w17476, w35064, w3840, w8738, w61440, w4369]
def s8x8 : List W := [w34952, w15, w17476, w35064, w3840, w8738, w61440, w4369]
def s8x9 : List W := [w15, w17476, w240, w35064, w3840, w8738, w61440, w4369]
def s8x10 : List W := [w34952, w15, w17476, w240, w35064, w3840, w8738, w61440, w4369]
def s8x11 : List W := [w2048, w34952, w15, w17476, w240, w3840, w8738, w61440, w4369]
def s8x12 : List W := [w15, w17476, w240, w36744, w8738, w61440, w4369]
def s8x13 : List W := [w34952, w15, w17476, w240, w36744, w8738, w61440, w4369]
def s8x14 : List W := [w15, w17476, w240, w3840, w36744, w8738, w61440, w4369]
def s8x15 : List W := [w34952, w15, w17476, w240, w3840, w36744, w8738, w61440, w4369]
def s8x16 : List W := [w34952, w15, w17476, w240, w3840, w8738, w43690, w61440, w4369]
def s8x17 : List W := [w32768, w34952, w15, w17476, w240, w3840, w8738, w61440, w4369]
def s8x18 : List W := [w15, w17476, w240, w3840, w8738, w63624, w4369]
def s8x19 : List W := [w34952, w15, w17476, w240, w3840, w8738, w63624, w4369]
def s8x20 : List W := [w15, w17476, w240, w3840, w8738, w61440, w63624, w4369]
def s8x21 : List W := [w34952, w15, w17476, w240, w3840, w8738, w61440, w63624, w4369]
def s8x22 : List W := [w34952, w15, w17476, w240, w3840, w8738, w61440, w4369, w39321]
def s8x23 : List W := [w4, w34952, w15, w17476, w240, w3840, w8738, w61440, w4369]
def s8x24 : List W := [w34952, w15, w17476, w17487, w240, w3840, w8738, w61440, w4369]
def s8x25 : List W := [w34952, w15, w17476, w240, w255, w3840, w8738, w61440, w4369]
def s8x26 : List W := [w34952, w15, w17476, w240, w3840, w3855, w8738, w61440, w4369]
def s8x27 : List W := [w2, w34952, w15, w17476, w240, w3840, w8738, w61440, w4369]
def s8x28 : List W := [w34952, w17476, w240, w3840, w8751, w61440, w4369]
def s8x29 : List W := [w34952, w15, w17476, w240, w3840, w8751, w61440, w4369]
def s8x30 : List W := [w34952, w17476, w240, w3840, w8738, w8751, w61440, w4369]
def s8x31 : List W := [w34952, w15, w17476, w240, w3840, w8738, w8751, w61440, w4369]
def s8x32 : List W := [w34952, w15, w17476, w240, w3840, w8738, w61440, w61455, w4369]
def s8x33 : List W := [w1, w34952, w15, w17476, w240, w3840, w8738, w61440, w4369]
def s8x34 : List W := [w34952, w17476, w240, w3840, w8738, w61440, w4383]
def s8x35 : List W := [w34952, w15, w17476, w240, w3840, w8738, w61440, w4383]
def s8x36 : List W := [w34952, w17476, w240, w3840, w8738, w61440, w4369, w4383]
def s8x37 : List W := [w34952, w15, w17476, w240, w3840, w8738, w61440, w4369, w4383]
def s8x38 : List W := [w34952, w15, w64, w17476, w240, w3840, w8738, w61440, w4369]
def s8x39 : List W := [w34952, w15, w17476, w240, w17652, w3840, w8738, w61440, w4369]
def s8x40 : List W := [w1024, w34952, w15, w17476, w240, w3840, w8738, w61440, w4369]
def s8x41 : List W := [w34952, w15, w240, w8738, w20292, w61440, w4369]
def s8x42 : List W := [w34952, w15, w17476, w240, w8738, w20292, w61440, w4369]
def s8x43 : List W := [w34952, w15, w240, w3840, w8738, w20292, w61440, w4369]
def s8x44 : List W := [w34952, w15, w17476, w240, w3840, w8738, w20292, w61440, w4369]
def s8x45 : List W := [w34952, w15, w17476, w240, w3840, w8738, w26214, w61440, w4369]
def s8x46 : List W := [w16384, w34952, w15, w17476, w240, w3840, w8738, w61440, w4369]
def s8x47 : List W := [w34952, w15, w240, w3840, w8738, w4369, w62532]
def s8x48 : List W := [w34952, w15, w17476, w240, w3840, w8738, w4369, w62532]
def s8x49 : List W := [w34952, w15, w240, w3840, w8738, w61440, w4369, w62532]
def s8x50 : List W := [w34952, w15, w17476, w240, w3840, w8738, w61440, w4369, w62532]
def s8x51 : List W := [w34952, w15, w17476, w240, w3840, w8738, w61440, w4369, w21845]
def s8x52 : List W := [w34952, w15, w17476, w240, w8738, w4080, w61440, w4369]
def s8x53 : List W := [w34952, w15, w17476, w240, w3840, w8738, w4080, w61440, w4369]
def s8x54 : List W := [w34952, w15, w32, w17476, w240, w3840, w8738, w61440, w4369]
def s8x55 : List W := [w34952, w15, w17476, w240, w3840, w8738, w8946, w61440, w4369]
def s8x56 : List W := [w34952, w15, w17476, w240, w3840, w8738, w4369, w61680]
def s8x57 : List W := [w34952, w15, w17476, w240, w3840, w8738, w61440, w4369, w61680]
def s8x58 : List W := [w34952, w15, w16, w17476, w240, w3840, w8738, w61440, w4369]
def s8x59 : List W := [w34952, w15, w17476, w240, w3840, w8738, w61440, w4369, w4593]
def s8x60 : List W := [w34952, w15, w17476, w240, w512, w8738, w61440, w4369]
def s8x61 : List W := [w34952, w15, w17476, w240, w512, w3840, w8738, w61440, w4369]
def s8x62 : List W := [w34952, w15, w17476, w240, w3840, w8738, w12066, w61440, w4369]
def s8x63 : List W := [w34952, w15, w17476, w240, w3840, w8738, w61440, w4369, w65280]
def s8x64 : List W := [w256, w34952, w15, w17476, w240, w3840, w8738, w61440, w4369]
def s8x65 : List W := [w34952, w15, w17476, w240, w8738, w61440, w7953]
def s8x66 : List W := [w34952, w15, w17476, w240, w3840, w8738, w61440, w7953]
def s8x67 : List W := [w34952, w15, w17476, w240, w8738, w61440, w4369, w7953]
def s8x68 : List W := [w34952, w15, w17476, w240, w3840, w8738, w61440, w4369, w7953]
def s8x69 : List W := [w8192, w34952, w15, w17476, w240, w3840, w8738, w61440, w4369]
def s8x70 : List W := [w34952, w15, w17476, w240, w3840, w4369, w61986]
def s8x71 : List W := [w34952, w15, w17476, w240, w3840, w8738, w4369, w61986]
def s8x72 : List W := [w34952, w15, w17476, w240, w3840, w61440, w4369, w61986]
def s8x73 : List W := [w34952, w15, w17476, w240, w3840, w8738, w61440, w4369, w61986]
def s8x74 : List W := [w34952, w15, w17476, w240, w3840, w8738, w61440, w4369, w13107]
def s8x75 : List W := [w34952, w15, w17476, w240, w3840, w8738, w4096, w4369]
def s8x76 : List W := [w34952, w15, w17476, w240, w3840, w8738, w4096, w61440, w4369]
def s8x77 : List W := [w34952, w15, w17476, w240, w3840, w8738, w61440, w4369, w61713]
def s9x0 : List W := [w34952, w15, w17476, w240, w3840, w8738, w61440, w4369]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x0 : loses 7 s7x0 :=
  leaf 7 s7x0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x1 : loses 7 s7x1 :=
  leaf 7 s7x1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x2 : loses 7 s7x2 :=
  leaf 7 s7x2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x3 : loses 7 s7x3 :=
  leaf 7 s7x3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x4 : loses 7 s7x4 :=
  leaf 7 s7x4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x5 : loses 7 s7x5 :=
  leaf 7 s7x5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x6 : loses 7 s7x6 :=
  leaf 7 s7x6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x7 : loses 7 s7x7 :=
  leaf 7 s7x7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x8 : loses 7 s7x8 :=
  leaf 7 s7x8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x9 : loses 7 s7x9 :=
  leaf 7 s7x9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x10 : loses 7 s7x10 :=
  leaf 7 s7x10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x11 : loses 7 s7x11 :=
  leaf 7 s7x11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x12 : loses 7 s7x12 :=
  leaf 7 s7x12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x13 : loses 7 s7x13 :=
  leaf 7 s7x13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x14 : loses 7 s7x14 :=
  leaf 7 s7x14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x15 : loses 7 s7x15 :=
  leaf 7 s7x15 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x16 : loses 7 s7x16 :=
  leaf 7 s7x16 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x17 : loses 7 s7x17 :=
  leaf 7 s7x17 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x18 : loses 7 s7x18 :=
  leaf 7 s7x18 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x19 : loses 7 s7x19 :=
  leaf 7 s7x19 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x20 : loses 7 s7x20 :=
  leaf 7 s7x20 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x21 : loses 7 s7x21 :=
  leaf 7 s7x21 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x22 : loses 7 s7x22 :=
  leaf 7 s7x22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x23 : loses 7 s7x23 :=
  leaf 7 s7x23 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x24 : loses 7 s7x24 :=
  leaf 7 s7x24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x25 : loses 7 s7x25 :=
  leaf 7 s7x25 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x26 : loses 7 s7x26 :=
  leaf 7 s7x26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x27 : loses 7 s7x27 :=
  leaf 7 s7x27 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x28 : loses 7 s7x28 :=
  leaf 7 s7x28 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x29 : loses 7 s7x29 :=
  leaf 7 s7x29 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x30 : loses 7 s7x30 :=
  leaf 7 s7x30 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x31 : loses 7 s7x31 :=
  leaf 7 s7x31 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x32 : loses 7 s7x32 :=
  leaf 7 s7x32 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x33 : loses 7 s7x33 :=
  leaf 7 s7x33 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x34 : loses 7 s7x34 :=
  leaf 7 s7x34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x35 : loses 7 s7x35 :=
  leaf 7 s7x35 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x36 : loses 7 s7x36 :=
  leaf 7 s7x36 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x37 : loses 7 s7x37 :=
  leaf 7 s7x37 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x38 : loses 7 s7x38 :=
  leaf 7 s7x38 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x39 : loses 7 s7x39 :=
  leaf 7 s7x39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x40 : loses 7 s7x40 :=
  leaf 7 s7x40 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x41 : loses 7 s7x41 :=
  leaf 7 s7x41 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x42 : loses 7 s7x42 :=
  leaf 7 s7x42 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x43 : loses 7 s7x43 :=
  leaf 7 s7x43 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x44 : loses 7 s7x44 :=
  leaf 7 s7x44 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x45 : loses 7 s7x45 :=
  leaf 7 s7x45 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x46 : loses 7 s7x46 :=
  leaf 7 s7x46 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x47 : loses 7 s7x47 :=
  leaf 7 s7x47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x48 : loses 7 s7x48 :=
  leaf 7 s7x48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x49 : loses 7 s7x49 :=
  leaf 7 s7x49 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x50 : loses 7 s7x50 :=
  leaf 7 s7x50 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x51 : loses 7 s7x51 :=
  leaf 7 s7x51 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x52 : loses 7 s7x52 :=
  leaf 7 s7x52 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x53 : loses 7 s7x53 :=
  leaf 7 s7x53 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x54 : loses 7 s7x54 :=
  leaf 7 s7x54 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x55 : loses 7 s7x55 :=
  leaf 7 s7x55 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x56 : loses 7 s7x56 :=
  leaf 7 s7x56 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x57 : loses 7 s7x57 :=
  leaf 7 s7x57 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x58 : loses 7 s7x58 :=
  leaf 7 s7x58 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x59 : loses 7 s7x59 :=
  leaf 7 s7x59 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x60 : loses 7 s7x60 :=
  leaf 7 s7x60 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x61 : loses 7 s7x61 :=
  leaf 7 s7x61 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x62 : loses 7 s7x62 :=
  leaf 7 s7x62 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x63 : loses 7 s7x63 :=
  leaf 7 s7x63 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x64 : loses 7 s7x64 :=
  leaf 7 s7x64 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x65 : loses 7 s7x65 :=
  leaf 7 s7x65 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x66 : loses 7 s7x66 :=
  leaf 7 s7x66 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x67 : loses 7 s7x67 :=
  leaf 7 s7x67 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x68 : loses 7 s7x68 :=
  leaf 7 s7x68 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x69 : loses 7 s7x69 :=
  leaf 7 s7x69 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x70 : loses 7 s7x70 :=
  leaf 7 s7x70 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x71 : loses 7 s7x71 :=
  leaf 7 s7x71 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x72 : loses 7 s7x72 :=
  leaf 7 s7x72 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x73 : loses 7 s7x73 :=
  leaf 7 s7x73 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x74 : loses 7 s7x74 :=
  leaf 7 s7x74 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x75 : loses 7 s7x75 :=
  leaf 7 s7x75 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x76 : loses 7 s7x76 :=
  leaf 7 s7x76 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x77 : loses 7 s7x77 :=
  leaf 7 s7x77 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x78 : loses 7 s7x78 :=
  leaf 7 s7x78 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x79 : loses 7 s7x79 :=
  leaf 7 s7x79 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x80 : loses 7 s7x80 :=
  leaf 7 s7x80 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x81 : loses 7 s7x81 :=
  leaf 7 s7x81 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x82 : loses 7 s7x82 :=
  leaf 7 s7x82 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x83 : loses 7 s7x83 :=
  leaf 7 s7x83 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x84 : loses 7 s7x84 :=
  leaf 7 s7x84 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x85 : loses 7 s7x85 :=
  leaf 7 s7x85 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x86 : loses 7 s7x86 :=
  leaf 7 s7x86 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x87 : loses 7 s7x87 :=
  leaf 7 s7x87 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x88 : loses 7 s7x88 :=
  leaf 7 s7x88 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x89 : loses 7 s7x89 :=
  leaf 7 s7x89 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x90 : loses 7 s7x90 :=
  leaf 7 s7x90 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x91 : loses 7 s7x91 :=
  leaf 7 s7x91 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x92 : loses 7 s7x92 :=
  leaf 7 s7x92 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x93 : loses 7 s7x93 :=
  leaf 7 s7x93 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x94 : loses 7 s7x94 :=
  leaf 7 s7x94 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x95 : loses 7 s7x95 :=
  leaf 7 s7x95 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x96 : loses 7 s7x96 :=
  leaf 7 s7x96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x97 : loses 7 s7x97 :=
  leaf 7 s7x97 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x98 : loses 7 s7x98 :=
  leaf 7 s7x98 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x99 : loses 7 s7x99 :=
  leaf 7 s7x99 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x100 : loses 7 s7x100 :=
  leaf 7 s7x100 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x101 : loses 7 s7x101 :=
  leaf 7 s7x101 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x102 : loses 7 s7x102 :=
  leaf 7 s7x102 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x103 : loses 7 s7x103 :=
  leaf 7 s7x103 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x104 : loses 7 s7x104 :=
  leaf 7 s7x104 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x105 : loses 7 s7x105 :=
  leaf 7 s7x105 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x106 : loses 7 s7x106 :=
  leaf 7 s7x106 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x107 : loses 7 s7x107 :=
  leaf 7 s7x107 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x108 : loses 7 s7x108 :=
  leaf 7 s7x108 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x109 : loses 7 s7x109 :=
  leaf 7 s7x109 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x110 : loses 7 s7x110 :=
  leaf 7 s7x110 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x111 : loses 7 s7x111 :=
  leaf 7 s7x111 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x112 : loses 7 s7x112 :=
  leaf 7 s7x112 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x113 : loses 7 s7x113 :=
  leaf 7 s7x113 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x114 : loses 7 s7x114 :=
  leaf 7 s7x114 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x115 : loses 7 s7x115 :=
  leaf 7 s7x115 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x116 : loses 7 s7x116 :=
  leaf 7 s7x116 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x117 : loses 7 s7x117 :=
  leaf 7 s7x117 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x118 : loses 7 s7x118 :=
  leaf 7 s7x118 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x119 : loses 7 s7x119 :=
  leaf 7 s7x119 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x120 : loses 7 s7x120 :=
  leaf 7 s7x120 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x121 : loses 7 s7x121 :=
  leaf 7 s7x121 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x122 : loses 7 s7x122 :=
  leaf 7 s7x122 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x123 : loses 7 s7x123 :=
  leaf 7 s7x123 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x124 : loses 7 s7x124 :=
  leaf 7 s7x124 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x125 : loses 7 s7x125 :=
  leaf 7 s7x125 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x126 : loses 7 s7x126 :=
  leaf 7 s7x126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x127 : loses 7 s7x127 :=
  leaf 7 s7x127 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x128 : loses 7 s7x128 :=
  leaf 7 s7x128 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x129 : loses 7 s7x129 :=
  leaf 7 s7x129 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x130 : loses 7 s7x130 :=
  leaf 7 s7x130 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x131 : loses 7 s7x131 :=
  leaf 7 s7x131 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x132 : loses 7 s7x132 :=
  leaf 7 s7x132 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x133 : loses 7 s7x133 :=
  leaf 7 s7x133 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x134 : loses 7 s7x134 :=
  leaf 7 s7x134 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x135 : loses 7 s7x135 :=
  leaf 7 s7x135 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x136 : loses 7 s7x136 :=
  leaf 7 s7x136 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x137 : loses 7 s7x137 :=
  leaf 7 s7x137 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x138 : loses 7 s7x138 :=
  leaf 7 s7x138 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x139 : loses 7 s7x139 :=
  leaf 7 s7x139 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x140 : loses 7 s7x140 :=
  leaf 7 s7x140 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x141 : loses 7 s7x141 :=
  leaf 7 s7x141 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x142 : loses 7 s7x142 :=
  leaf 7 s7x142 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x143 : loses 7 s7x143 :=
  leaf 7 s7x143 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x144 : loses 7 s7x144 :=
  leaf 7 s7x144 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x145 : loses 7 s7x145 :=
  leaf 7 s7x145 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x146 : loses 7 s7x146 :=
  leaf 7 s7x146 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x147 : loses 7 s7x147 :=
  leaf 7 s7x147 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x148 : loses 7 s7x148 :=
  leaf 7 s7x148 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x149 : loses 7 s7x149 :=
  leaf 7 s7x149 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x150 : loses 7 s7x150 :=
  leaf 7 s7x150 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x151 : loses 7 s7x151 :=
  leaf 7 s7x151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x152 : loses 7 s7x152 :=
  leaf 7 s7x152 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x153 : loses 7 s7x153 :=
  leaf 7 s7x153 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x154 : loses 7 s7x154 :=
  leaf 7 s7x154 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x155 : loses 7 s7x155 :=
  leaf 7 s7x155 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x156 : loses 7 s7x156 :=
  leaf 7 s7x156 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x157 : loses 7 s7x157 :=
  leaf 7 s7x157 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x158 : loses 7 s7x158 :=
  leaf 7 s7x158 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x159 : loses 7 s7x159 :=
  leaf 7 s7x159 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x160 : loses 7 s7x160 :=
  leaf 7 s7x160 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x161 : loses 7 s7x161 :=
  leaf 7 s7x161 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x162 : loses 7 s7x162 :=
  leaf 7 s7x162 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x163 : loses 7 s7x163 :=
  leaf 7 s7x163 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x164 : loses 7 s7x164 :=
  leaf 7 s7x164 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x165 : loses 7 s7x165 :=
  leaf 7 s7x165 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x166 : loses 7 s7x166 :=
  leaf 7 s7x166 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x167 : loses 7 s7x167 :=
  leaf 7 s7x167 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x168 : loses 7 s7x168 :=
  leaf 7 s7x168 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x169 : loses 7 s7x169 :=
  leaf 7 s7x169 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x170 : loses 7 s7x170 :=
  leaf 7 s7x170 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x171 : loses 7 s7x171 :=
  leaf 7 s7x171 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x172 : loses 7 s7x172 :=
  leaf 7 s7x172 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x173 : loses 7 s7x173 :=
  leaf 7 s7x173 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x174 : loses 7 s7x174 :=
  leaf 7 s7x174 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x175 : loses 7 s7x175 :=
  leaf 7 s7x175 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x176 : loses 7 s7x176 :=
  leaf 7 s7x176 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x177 : loses 7 s7x177 :=
  leaf 7 s7x177 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x178 : loses 7 s7x178 :=
  leaf 7 s7x178 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x179 : loses 7 s7x179 :=
  leaf 7 s7x179 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x180 : loses 7 s7x180 :=
  leaf 7 s7x180 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x181 : loses 7 s7x181 :=
  leaf 7 s7x181 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x182 : loses 7 s7x182 :=
  leaf 7 s7x182 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x183 : loses 7 s7x183 :=
  leaf 7 s7x183 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x184 : loses 7 s7x184 :=
  leaf 7 s7x184 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x185 : loses 7 s7x185 :=
  leaf 7 s7x185 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x186 : loses 7 s7x186 :=
  leaf 7 s7x186 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x187 : loses 7 s7x187 :=
  leaf 7 s7x187 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x188 : loses 7 s7x188 :=
  leaf 7 s7x188 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x189 : loses 7 s7x189 :=
  leaf 7 s7x189 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x190 : loses 7 s7x190 :=
  leaf 7 s7x190 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x191 : loses 7 s7x191 :=
  leaf 7 s7x191 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x192 : loses 7 s7x192 :=
  leaf 7 s7x192 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x193 : loses 7 s7x193 :=
  leaf 7 s7x193 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x194 : loses 7 s7x194 :=
  leaf 7 s7x194 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x195 : loses 7 s7x195 :=
  leaf 7 s7x195 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x196 : loses 7 s7x196 :=
  leaf 7 s7x196 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x197 : loses 7 s7x197 :=
  leaf 7 s7x197 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x198 : loses 7 s7x198 :=
  leaf 7 s7x198 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x199 : loses 7 s7x199 :=
  leaf 7 s7x199 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x200 : loses 7 s7x200 :=
  leaf 7 s7x200 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x201 : loses 7 s7x201 :=
  leaf 7 s7x201 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x202 : loses 7 s7x202 :=
  leaf 7 s7x202 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x203 : loses 7 s7x203 :=
  leaf 7 s7x203 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x204 : loses 7 s7x204 :=
  leaf 7 s7x204 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x205 : loses 7 s7x205 :=
  leaf 7 s7x205 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x206 : loses 7 s7x206 :=
  leaf 7 s7x206 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x207 : loses 7 s7x207 :=
  leaf 7 s7x207 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x208 : loses 7 s7x208 :=
  leaf 7 s7x208 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x209 : loses 7 s7x209 :=
  leaf 7 s7x209 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x210 : loses 7 s7x210 :=
  leaf 7 s7x210 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x211 : loses 7 s7x211 :=
  leaf 7 s7x211 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x212 : loses 7 s7x212 :=
  leaf 7 s7x212 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x213 : loses 7 s7x213 :=
  leaf 7 s7x213 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x214 : loses 7 s7x214 :=
  leaf 7 s7x214 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x215 : loses 7 s7x215 :=
  leaf 7 s7x215 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x216 : loses 7 s7x216 :=
  leaf 7 s7x216 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x217 : loses 7 s7x217 :=
  leaf 7 s7x217 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x218 : loses 7 s7x218 :=
  leaf 7 s7x218 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x219 : loses 7 s7x219 :=
  leaf 7 s7x219 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x220 : loses 7 s7x220 :=
  leaf 7 s7x220 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x221 : loses 7 s7x221 :=
  leaf 7 s7x221 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x222 : loses 7 s7x222 :=
  leaf 7 s7x222 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x223 : loses 7 s7x223 :=
  leaf 7 s7x223 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x224 : loses 7 s7x224 :=
  leaf 7 s7x224 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x225 : loses 7 s7x225 :=
  leaf 7 s7x225 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x226 : loses 7 s7x226 :=
  leaf 7 s7x226 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x227 : loses 7 s7x227 :=
  leaf 7 s7x227 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x228 : loses 7 s7x228 :=
  leaf 7 s7x228 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x229 : loses 7 s7x229 :=
  leaf 7 s7x229 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x230 : loses 7 s7x230 :=
  leaf 7 s7x230 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x231 : loses 7 s7x231 :=
  leaf 7 s7x231 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x232 : loses 7 s7x232 :=
  leaf 7 s7x232 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x233 : loses 7 s7x233 :=
  leaf 7 s7x233 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x234 : loses 7 s7x234 :=
  leaf 7 s7x234 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x235 : loses 7 s7x235 :=
  leaf 7 s7x235 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x236 : loses 7 s7x236 :=
  leaf 7 s7x236 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x237 : loses 7 s7x237 :=
  leaf 7 s7x237 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x238 : loses 7 s7x238 :=
  leaf 7 s7x238 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x239 : loses 7 s7x239 :=
  leaf 7 s7x239 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x240 : loses 7 s7x240 :=
  leaf 7 s7x240 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x241 : loses 7 s7x241 :=
  leaf 7 s7x241 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x242 : loses 7 s7x242 :=
  leaf 7 s7x242 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x243 : loses 7 s7x243 :=
  leaf 7 s7x243 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x244 : loses 7 s7x244 :=
  leaf 7 s7x244 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x245 : loses 7 s7x245 :=
  leaf 7 s7x245 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x246 : loses 7 s7x246 :=
  leaf 7 s7x246 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x247 : loses 7 s7x247 :=
  leaf 7 s7x247 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x248 : loses 7 s7x248 :=
  leaf 7 s7x248 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x249 : loses 7 s7x249 :=
  leaf 7 s7x249 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x250 : loses 7 s7x250 :=
  leaf 7 s7x250 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x251 : loses 7 s7x251 :=
  leaf 7 s7x251 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x252 : loses 7 s7x252 :=
  leaf 7 s7x252 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x253 : loses 7 s7x253 :=
  leaf 7 s7x253 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x254 : loses 7 s7x254 :=
  leaf 7 s7x254 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x255 : loses 7 s7x255 :=
  leaf 7 s7x255 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x256 : loses 7 s7x256 :=
  leaf 7 s7x256 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x257 : loses 7 s7x257 :=
  leaf 7 s7x257 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x258 : loses 7 s7x258 :=
  leaf 7 s7x258 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x259 : loses 7 s7x259 :=
  leaf 7 s7x259 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x260 : loses 7 s7x260 :=
  leaf 7 s7x260 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x261 : loses 7 s7x261 :=
  leaf 7 s7x261 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x262 : loses 7 s7x262 :=
  leaf 7 s7x262 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x263 : loses 7 s7x263 :=
  leaf 7 s7x263 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x264 : loses 7 s7x264 :=
  leaf 7 s7x264 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x265 : loses 7 s7x265 :=
  leaf 7 s7x265 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x266 : loses 7 s7x266 :=
  leaf 7 s7x266 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x267 : loses 7 s7x267 :=
  leaf 7 s7x267 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x268 : loses 7 s7x268 :=
  leaf 7 s7x268 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x269 : loses 7 s7x269 :=
  leaf 7 s7x269 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x270 : loses 7 s7x270 :=
  leaf 7 s7x270 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x271 : loses 7 s7x271 :=
  leaf 7 s7x271 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x272 : loses 7 s7x272 :=
  leaf 7 s7x272 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x273 : loses 7 s7x273 :=
  leaf 7 s7x273 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x274 : loses 7 s7x274 :=
  leaf 7 s7x274 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x275 : loses 7 s7x275 :=
  leaf 7 s7x275 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x276 : loses 7 s7x276 :=
  leaf 7 s7x276 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x277 : loses 7 s7x277 :=
  leaf 7 s7x277 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x278 : loses 7 s7x278 :=
  leaf 7 s7x278 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x279 : loses 7 s7x279 :=
  leaf 7 s7x279 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x280 : loses 7 s7x280 :=
  leaf 7 s7x280 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x281 : loses 7 s7x281 :=
  leaf 7 s7x281 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x282 : loses 7 s7x282 :=
  leaf 7 s7x282 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x283 : loses 7 s7x283 :=
  leaf 7 s7x283 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x284 : loses 7 s7x284 :=
  leaf 7 s7x284 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x285 : loses 7 s7x285 :=
  leaf 7 s7x285 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x286 : loses 7 s7x286 :=
  leaf 7 s7x286 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x287 : loses 7 s7x287 :=
  leaf 7 s7x287 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x288 : loses 7 s7x288 :=
  leaf 7 s7x288 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x289 : loses 7 s7x289 :=
  leaf 7 s7x289 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x290 : loses 7 s7x290 :=
  leaf 7 s7x290 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x291 : loses 7 s7x291 :=
  leaf 7 s7x291 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x292 : loses 7 s7x292 :=
  leaf 7 s7x292 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x293 : loses 7 s7x293 :=
  leaf 7 s7x293 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x294 : loses 7 s7x294 :=
  leaf 7 s7x294 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x295 : loses 7 s7x295 :=
  leaf 7 s7x295 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x296 : loses 7 s7x296 :=
  leaf 7 s7x296 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x297 : loses 7 s7x297 :=
  leaf 7 s7x297 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x298 : loses 7 s7x298 :=
  leaf 7 s7x298 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x299 : loses 7 s7x299 :=
  leaf 7 s7x299 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x300 : loses 7 s7x300 :=
  leaf 7 s7x300 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x301 : loses 7 s7x301 :=
  leaf 7 s7x301 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x302 : loses 7 s7x302 :=
  leaf 7 s7x302 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x303 : loses 7 s7x303 :=
  leaf 7 s7x303 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x304 : loses 7 s7x304 :=
  leaf 7 s7x304 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x305 : loses 7 s7x305 :=
  leaf 7 s7x305 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x306 : loses 7 s7x306 :=
  leaf 7 s7x306 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x307 : loses 7 s7x307 :=
  leaf 7 s7x307 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x308 : loses 7 s7x308 :=
  leaf 7 s7x308 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x309 : loses 7 s7x309 :=
  leaf 7 s7x309 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x310 : loses 7 s7x310 :=
  leaf 7 s7x310 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x311 : loses 7 s7x311 :=
  leaf 7 s7x311 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x312 : loses 7 s7x312 :=
  leaf 7 s7x312 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x313 : loses 7 s7x313 :=
  leaf 7 s7x313 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x314 : loses 7 s7x314 :=
  leaf 7 s7x314 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x315 : loses 7 s7x315 :=
  leaf 7 s7x315 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x316 : loses 7 s7x316 :=
  leaf 7 s7x316 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x317 : loses 7 s7x317 :=
  leaf 7 s7x317 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x318 : loses 7 s7x318 :=
  leaf 7 s7x318 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x319 : loses 7 s7x319 :=
  leaf 7 s7x319 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x320 : loses 7 s7x320 :=
  leaf 7 s7x320 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x321 : loses 7 s7x321 :=
  leaf 7 s7x321 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x322 : loses 7 s7x322 :=
  leaf 7 s7x322 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x323 : loses 7 s7x323 :=
  leaf 7 s7x323 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x324 : loses 7 s7x324 :=
  leaf 7 s7x324 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x325 : loses 7 s7x325 :=
  leaf 7 s7x325 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x326 : loses 7 s7x326 :=
  leaf 7 s7x326 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x327 : loses 7 s7x327 :=
  leaf 7 s7x327 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x328 : loses 7 s7x328 :=
  leaf 7 s7x328 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x329 : loses 7 s7x329 :=
  leaf 7 s7x329 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x330 : loses 7 s7x330 :=
  leaf 7 s7x330 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x331 : loses 7 s7x331 :=
  leaf 7 s7x331 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x332 : loses 7 s7x332 :=
  leaf 7 s7x332 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x333 : loses 7 s7x333 :=
  leaf 7 s7x333 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x334 : loses 7 s7x334 :=
  leaf 7 s7x334 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x335 : loses 7 s7x335 :=
  leaf 7 s7x335 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x336 : loses 7 s7x336 :=
  leaf 7 s7x336 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x337 : loses 7 s7x337 :=
  leaf 7 s7x337 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x338 : loses 7 s7x338 :=
  leaf 7 s7x338 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x339 : loses 7 s7x339 :=
  leaf 7 s7x339 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x340 : loses 7 s7x340 :=
  leaf 7 s7x340 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x341 : loses 7 s7x341 :=
  leaf 7 s7x341 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x342 : loses 7 s7x342 :=
  leaf 7 s7x342 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x343 : loses 7 s7x343 :=
  leaf 7 s7x343 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x344 : loses 7 s7x344 :=
  leaf 7 s7x344 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x345 : loses 7 s7x345 :=
  leaf 7 s7x345 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x346 : loses 7 s7x346 :=
  leaf 7 s7x346 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x347 : loses 7 s7x347 :=
  leaf 7 s7x347 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x348 : loses 7 s7x348 :=
  leaf 7 s7x348 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x349 : loses 7 s7x349 :=
  leaf 7 s7x349 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x350 : loses 7 s7x350 :=
  leaf 7 s7x350 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x351 : loses 7 s7x351 :=
  leaf 7 s7x351 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x352 : loses 7 s7x352 :=
  leaf 7 s7x352 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x353 : loses 7 s7x353 :=
  leaf 7 s7x353 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x354 : loses 7 s7x354 :=
  leaf 7 s7x354 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x355 : loses 7 s7x355 :=
  leaf 7 s7x355 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x356 : loses 7 s7x356 :=
  leaf 7 s7x356 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x357 : loses 7 s7x357 :=
  leaf 7 s7x357 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x358 : loses 7 s7x358 :=
  leaf 7 s7x358 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x359 : loses 7 s7x359 :=
  leaf 7 s7x359 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x360 : loses 7 s7x360 :=
  leaf 7 s7x360 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x361 : loses 7 s7x361 :=
  leaf 7 s7x361 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x362 : loses 7 s7x362 :=
  leaf 7 s7x362 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x363 : loses 7 s7x363 :=
  leaf 7 s7x363 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x364 : loses 7 s7x364 :=
  leaf 7 s7x364 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x365 : loses 7 s7x365 :=
  leaf 7 s7x365 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x366 : loses 7 s7x366 :=
  leaf 7 s7x366 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x367 : loses 7 s7x367 :=
  leaf 7 s7x367 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x368 : loses 7 s7x368 :=
  leaf 7 s7x368 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x369 : loses 7 s7x369 :=
  leaf 7 s7x369 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x370 : loses 7 s7x370 :=
  leaf 7 s7x370 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x371 : loses 7 s7x371 :=
  leaf 7 s7x371 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x372 : loses 7 s7x372 :=
  leaf 7 s7x372 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x373 : loses 7 s7x373 :=
  leaf 7 s7x373 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x374 : loses 7 s7x374 :=
  leaf 7 s7x374 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x375 : loses 7 s7x375 :=
  leaf 7 s7x375 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x376 : loses 7 s7x376 :=
  leaf 7 s7x376 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x377 : loses 7 s7x377 :=
  leaf 7 s7x377 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x378 : loses 7 s7x378 :=
  leaf 7 s7x378 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x379 : loses 7 s7x379 :=
  leaf 7 s7x379 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x380 : loses 7 s7x380 :=
  leaf 7 s7x380 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x381 : loses 7 s7x381 :=
  leaf 7 s7x381 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x382 : loses 7 s7x382 :=
  leaf 7 s7x382 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x383 : loses 7 s7x383 :=
  leaf 7 s7x383 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x384 : loses 7 s7x384 :=
  leaf 7 s7x384 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x385 : loses 7 s7x385 :=
  leaf 7 s7x385 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x386 : loses 7 s7x386 :=
  leaf 7 s7x386 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x387 : loses 7 s7x387 :=
  leaf 7 s7x387 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x388 : loses 7 s7x388 :=
  leaf 7 s7x388 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x389 : loses 7 s7x389 :=
  leaf 7 s7x389 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x390 : loses 7 s7x390 :=
  leaf 7 s7x390 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x391 : loses 7 s7x391 :=
  leaf 7 s7x391 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x392 : loses 7 s7x392 :=
  leaf 7 s7x392 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x393 : loses 7 s7x393 :=
  leaf 7 s7x393 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x394 : loses 7 s7x394 :=
  leaf 7 s7x394 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x395 : loses 7 s7x395 :=
  leaf 7 s7x395 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x396 : loses 7 s7x396 :=
  leaf 7 s7x396 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x397 : loses 7 s7x397 :=
  leaf 7 s7x397 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x398 : loses 7 s7x398 :=
  leaf 7 s7x398 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x399 : loses 7 s7x399 :=
  leaf 7 s7x399 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x400 : loses 7 s7x400 :=
  leaf 7 s7x400 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x401 : loses 7 s7x401 :=
  leaf 7 s7x401 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x402 : loses 7 s7x402 :=
  leaf 7 s7x402 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x403 : loses 7 s7x403 :=
  leaf 7 s7x403 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x404 : loses 7 s7x404 :=
  leaf 7 s7x404 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x405 : loses 7 s7x405 :=
  leaf 7 s7x405 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x406 : loses 7 s7x406 :=
  leaf 7 s7x406 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x407 : loses 7 s7x407 :=
  leaf 7 s7x407 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x408 : loses 7 s7x408 :=
  leaf 7 s7x408 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x409 : loses 7 s7x409 :=
  leaf 7 s7x409 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x410 : loses 7 s7x410 :=
  leaf 7 s7x410 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x411 : loses 7 s7x411 :=
  leaf 7 s7x411 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x412 : loses 7 s7x412 :=
  leaf 7 s7x412 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x413 : loses 7 s7x413 :=
  leaf 7 s7x413 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x414 : loses 7 s7x414 :=
  leaf 7 s7x414 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x415 : loses 7 s7x415 :=
  leaf 7 s7x415 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x416 : loses 7 s7x416 :=
  leaf 7 s7x416 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x417 : loses 7 s7x417 :=
  leaf 7 s7x417 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x418 : loses 7 s7x418 :=
  leaf 7 s7x418 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x419 : loses 7 s7x419 :=
  leaf 7 s7x419 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x420 : loses 7 s7x420 :=
  leaf 7 s7x420 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x421 : loses 7 s7x421 :=
  leaf 7 s7x421 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x422 : loses 7 s7x422 :=
  leaf 7 s7x422 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x423 : loses 7 s7x423 :=
  leaf 7 s7x423 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x424 : loses 7 s7x424 :=
  leaf 7 s7x424 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x425 : loses 7 s7x425 :=
  leaf 7 s7x425 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x426 : loses 7 s7x426 :=
  leaf 7 s7x426 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x427 : loses 7 s7x427 :=
  leaf 7 s7x427 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x428 : loses 7 s7x428 :=
  leaf 7 s7x428 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x429 : loses 7 s7x429 :=
  leaf 7 s7x429 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x430 : loses 7 s7x430 :=
  leaf 7 s7x430 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x431 : loses 7 s7x431 :=
  leaf 7 s7x431 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x432 : loses 7 s7x432 :=
  leaf 7 s7x432 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x433 : loses 7 s7x433 :=
  leaf 7 s7x433 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x434 : loses 7 s7x434 :=
  leaf 7 s7x434 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x435 : loses 7 s7x435 :=
  leaf 7 s7x435 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x436 : loses 7 s7x436 :=
  leaf 7 s7x436 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x437 : loses 7 s7x437 :=
  leaf 7 s7x437 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x438 : loses 7 s7x438 :=
  leaf 7 s7x438 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x439 : loses 7 s7x439 :=
  leaf 7 s7x439 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x440 : loses 7 s7x440 :=
  leaf 7 s7x440 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x441 : loses 7 s7x441 :=
  leaf 7 s7x441 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x442 : loses 7 s7x442 :=
  leaf 7 s7x442 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x443 : loses 7 s7x443 :=
  leaf 7 s7x443 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x444 : loses 7 s7x444 :=
  leaf 7 s7x444 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x445 : loses 7 s7x445 :=
  leaf 7 s7x445 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x446 : loses 7 s7x446 :=
  leaf 7 s7x446 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x447 : loses 7 s7x447 :=
  leaf 7 s7x447 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x448 : loses 7 s7x448 :=
  leaf 7 s7x448 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x449 : loses 7 s7x449 :=
  leaf 7 s7x449 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x450 : loses 7 s7x450 :=
  leaf 7 s7x450 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x451 : loses 7 s7x451 :=
  leaf 7 s7x451 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x452 : loses 7 s7x452 :=
  leaf 7 s7x452 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x453 : loses 7 s7x453 :=
  leaf 7 s7x453 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x454 : loses 7 s7x454 :=
  leaf 7 s7x454 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x455 : loses 7 s7x455 :=
  leaf 7 s7x455 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x456 : loses 7 s7x456 :=
  leaf 7 s7x456 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x457 : loses 7 s7x457 :=
  leaf 7 s7x457 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x458 : loses 7 s7x458 :=
  leaf 7 s7x458 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x459 : loses 7 s7x459 :=
  leaf 7 s7x459 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x460 : loses 7 s7x460 :=
  leaf 7 s7x460 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x461 : loses 7 s7x461 :=
  leaf 7 s7x461 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x462 : loses 7 s7x462 :=
  leaf 7 s7x462 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x463 : loses 7 s7x463 :=
  leaf 7 s7x463 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x464 : loses 7 s7x464 :=
  leaf 7 s7x464 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x465 : loses 7 s7x465 :=
  leaf 7 s7x465 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x466 : loses 7 s7x466 :=
  leaf 7 s7x466 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x467 : loses 7 s7x467 :=
  leaf 7 s7x467 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x468 : loses 7 s7x468 :=
  leaf 7 s7x468 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x469 : loses 7 s7x469 :=
  leaf 7 s7x469 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x470 : loses 7 s7x470 :=
  leaf 7 s7x470 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x471 : loses 7 s7x471 :=
  leaf 7 s7x471 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x472 : loses 7 s7x472 :=
  leaf 7 s7x472 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x473 : loses 7 s7x473 :=
  leaf 7 s7x473 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x474 : loses 7 s7x474 :=
  leaf 7 s7x474 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x475 : loses 7 s7x475 :=
  leaf 7 s7x475 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x476 : loses 7 s7x476 :=
  leaf 7 s7x476 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x477 : loses 7 s7x477 :=
  leaf 7 s7x477 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x478 : loses 7 s7x478 :=
  leaf 7 s7x478 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x479 : loses 7 s7x479 :=
  leaf 7 s7x479 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x480 : loses 7 s7x480 :=
  leaf 7 s7x480 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x481 : loses 7 s7x481 :=
  leaf 7 s7x481 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x482 : loses 7 s7x482 :=
  leaf 7 s7x482 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x483 : loses 7 s7x483 :=
  leaf 7 s7x483 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x484 : loses 7 s7x484 :=
  leaf 7 s7x484 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x485 : loses 7 s7x485 :=
  leaf 7 s7x485 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x486 : loses 7 s7x486 :=
  leaf 7 s7x486 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x487 : loses 7 s7x487 :=
  leaf 7 s7x487 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x488 : loses 7 s7x488 :=
  leaf 7 s7x488 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x489 : loses 7 s7x489 :=
  leaf 7 s7x489 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x490 : loses 7 s7x490 :=
  leaf 7 s7x490 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x491 : loses 7 s7x491 :=
  leaf 7 s7x491 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x492 : loses 7 s7x492 :=
  leaf 7 s7x492 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x493 : loses 7 s7x493 :=
  leaf 7 s7x493 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x494 : loses 7 s7x494 :=
  leaf 7 s7x494 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x495 : loses 7 s7x495 :=
  leaf 7 s7x495 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x496 : loses 7 s7x496 :=
  leaf 7 s7x496 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x497 : loses 7 s7x497 :=
  leaf 7 s7x497 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x498 : loses 7 s7x498 :=
  leaf 7 s7x498 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x499 : loses 7 s7x499 :=
  leaf 7 s7x499 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x500 : loses 7 s7x500 :=
  leaf 7 s7x500 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x501 : loses 7 s7x501 :=
  leaf 7 s7x501 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x502 : loses 7 s7x502 :=
  leaf 7 s7x502 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x503 : loses 7 s7x503 :=
  leaf 7 s7x503 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x504 : loses 7 s7x504 :=
  leaf 7 s7x504 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x505 : loses 7 s7x505 :=
  leaf 7 s7x505 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x506 : loses 7 s7x506 :=
  leaf 7 s7x506 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x507 : loses 7 s7x507 :=
  leaf 7 s7x507 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x508 : loses 7 s7x508 :=
  leaf 7 s7x508 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x509 : loses 7 s7x509 :=
  leaf 7 s7x509 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x510 : loses 7 s7x510 :=
  leaf 7 s7x510 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x511 : loses 7 s7x511 :=
  leaf 7 s7x511 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x512 : loses 7 s7x512 :=
  leaf 7 s7x512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x513 : loses 7 s7x513 :=
  leaf 7 s7x513 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x514 : loses 7 s7x514 :=
  leaf 7 s7x514 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x515 : loses 7 s7x515 :=
  leaf 7 s7x515 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x516 : loses 7 s7x516 :=
  leaf 7 s7x516 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x517 : loses 7 s7x517 :=
  leaf 7 s7x517 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x518 : loses 7 s7x518 :=
  leaf 7 s7x518 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x519 : loses 7 s7x519 :=
  leaf 7 s7x519 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x520 : loses 7 s7x520 :=
  leaf 7 s7x520 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x521 : loses 7 s7x521 :=
  leaf 7 s7x521 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x522 : loses 7 s7x522 :=
  leaf 7 s7x522 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x523 : loses 7 s7x523 :=
  leaf 7 s7x523 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x524 : loses 7 s7x524 :=
  leaf 7 s7x524 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x525 : loses 7 s7x525 :=
  leaf 7 s7x525 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x526 : loses 7 s7x526 :=
  leaf 7 s7x526 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x527 : loses 7 s7x527 :=
  leaf 7 s7x527 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x528 : loses 7 s7x528 :=
  leaf 7 s7x528 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x529 : loses 7 s7x529 :=
  leaf 7 s7x529 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x530 : loses 7 s7x530 :=
  leaf 7 s7x530 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x531 : loses 7 s7x531 :=
  leaf 7 s7x531 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x532 : loses 7 s7x532 :=
  leaf 7 s7x532 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x533 : loses 7 s7x533 :=
  leaf 7 s7x533 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x534 : loses 7 s7x534 :=
  leaf 7 s7x534 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x535 : loses 7 s7x535 :=
  leaf 7 s7x535 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x536 : loses 7 s7x536 :=
  leaf 7 s7x536 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x537 : loses 7 s7x537 :=
  leaf 7 s7x537 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x538 : loses 7 s7x538 :=
  leaf 7 s7x538 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x539 : loses 7 s7x539 :=
  leaf 7 s7x539 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x540 : loses 7 s7x540 :=
  leaf 7 s7x540 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x541 : loses 7 s7x541 :=
  leaf 7 s7x541 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x542 : loses 7 s7x542 :=
  leaf 7 s7x542 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x543 : loses 7 s7x543 :=
  leaf 7 s7x543 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x544 : loses 7 s7x544 :=
  leaf 7 s7x544 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x545 : loses 7 s7x545 :=
  leaf 7 s7x545 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x546 : loses 7 s7x546 :=
  leaf 7 s7x546 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x547 : loses 7 s7x547 :=
  leaf 7 s7x547 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x548 : loses 7 s7x548 :=
  leaf 7 s7x548 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x549 : loses 7 s7x549 :=
  leaf 7 s7x549 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x550 : loses 7 s7x550 :=
  leaf 7 s7x550 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x551 : loses 7 s7x551 :=
  leaf 7 s7x551 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x552 : loses 7 s7x552 :=
  leaf 7 s7x552 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x553 : loses 7 s7x553 :=
  leaf 7 s7x553 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x554 : loses 7 s7x554 :=
  leaf 7 s7x554 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x555 : loses 7 s7x555 :=
  leaf 7 s7x555 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x556 : loses 7 s7x556 :=
  leaf 7 s7x556 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x557 : loses 7 s7x557 :=
  leaf 7 s7x557 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x558 : loses 7 s7x558 :=
  leaf 7 s7x558 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x559 : loses 7 s7x559 :=
  leaf 7 s7x559 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x560 : loses 7 s7x560 :=
  leaf 7 s7x560 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x561 : loses 7 s7x561 :=
  leaf 7 s7x561 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x562 : loses 7 s7x562 :=
  leaf 7 s7x562 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x563 : loses 7 s7x563 :=
  leaf 7 s7x563 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x564 : loses 7 s7x564 :=
  leaf 7 s7x564 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x565 : loses 7 s7x565 :=
  leaf 7 s7x565 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x566 : loses 7 s7x566 :=
  leaf 7 s7x566 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x567 : loses 7 s7x567 :=
  leaf 7 s7x567 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x568 : loses 7 s7x568 :=
  leaf 7 s7x568 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x569 : loses 7 s7x569 :=
  leaf 7 s7x569 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x570 : loses 7 s7x570 :=
  leaf 7 s7x570 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x571 : loses 7 s7x571 :=
  leaf 7 s7x571 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x572 : loses 7 s7x572 :=
  leaf 7 s7x572 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x573 : loses 7 s7x573 :=
  leaf 7 s7x573 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x574 : loses 7 s7x574 :=
  leaf 7 s7x574 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x575 : loses 7 s7x575 :=
  leaf 7 s7x575 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x576 : loses 7 s7x576 :=
  leaf 7 s7x576 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x577 : loses 7 s7x577 :=
  leaf 7 s7x577 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x578 : loses 7 s7x578 :=
  leaf 7 s7x578 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x579 : loses 7 s7x579 :=
  leaf 7 s7x579 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x580 : loses 7 s7x580 :=
  leaf 7 s7x580 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x581 : loses 7 s7x581 :=
  leaf 7 s7x581 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x582 : loses 7 s7x582 :=
  leaf 7 s7x582 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x583 : loses 7 s7x583 :=
  leaf 7 s7x583 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x584 : loses 7 s7x584 :=
  leaf 7 s7x584 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x585 : loses 7 s7x585 :=
  leaf 7 s7x585 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x586 : loses 7 s7x586 :=
  leaf 7 s7x586 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x587 : loses 7 s7x587 :=
  leaf 7 s7x587 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x588 : loses 7 s7x588 :=
  leaf 7 s7x588 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x589 : loses 7 s7x589 :=
  leaf 7 s7x589 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x590 : loses 7 s7x590 :=
  leaf 7 s7x590 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x591 : loses 7 s7x591 :=
  leaf 7 s7x591 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x592 : loses 7 s7x592 :=
  leaf 7 s7x592 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x593 : loses 7 s7x593 :=
  leaf 7 s7x593 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x594 : loses 7 s7x594 :=
  leaf 7 s7x594 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x595 : loses 7 s7x595 :=
  leaf 7 s7x595 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x596 : loses 7 s7x596 :=
  leaf 7 s7x596 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x597 : loses 7 s7x597 :=
  leaf 7 s7x597 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x598 : loses 7 s7x598 :=
  leaf 7 s7x598 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x599 : loses 7 s7x599 :=
  leaf 7 s7x599 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x600 : loses 7 s7x600 :=
  leaf 7 s7x600 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x601 : loses 7 s7x601 :=
  leaf 7 s7x601 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x602 : loses 7 s7x602 :=
  leaf 7 s7x602 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x603 : loses 7 s7x603 :=
  leaf 7 s7x603 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x604 : loses 7 s7x604 :=
  leaf 7 s7x604 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x605 : loses 7 s7x605 :=
  leaf 7 s7x605 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x606 : loses 7 s7x606 :=
  leaf 7 s7x606 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x607 : loses 7 s7x607 :=
  leaf 7 s7x607 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x608 : loses 7 s7x608 :=
  leaf 7 s7x608 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x609 : loses 7 s7x609 :=
  leaf 7 s7x609 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x610 : loses 7 s7x610 :=
  leaf 7 s7x610 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x611 : loses 7 s7x611 :=
  leaf 7 s7x611 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x612 : loses 7 s7x612 :=
  leaf 7 s7x612 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x613 : loses 7 s7x613 :=
  leaf 7 s7x613 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x614 : loses 7 s7x614 :=
  leaf 7 s7x614 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x615 : loses 7 s7x615 :=
  leaf 7 s7x615 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x616 : loses 7 s7x616 :=
  leaf 7 s7x616 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x617 : loses 7 s7x617 :=
  leaf 7 s7x617 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x618 : loses 7 s7x618 :=
  leaf 7 s7x618 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x619 : loses 7 s7x619 :=
  leaf 7 s7x619 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x620 : loses 7 s7x620 :=
  leaf 7 s7x620 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x621 : loses 7 s7x621 :=
  leaf 7 s7x621 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x622 : loses 7 s7x622 :=
  leaf 7 s7x622 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x623 : loses 7 s7x623 :=
  leaf 7 s7x623 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x624 : loses 7 s7x624 :=
  leaf 7 s7x624 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x625 : loses 7 s7x625 :=
  leaf 7 s7x625 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x626 : loses 7 s7x626 :=
  leaf 7 s7x626 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x627 : loses 7 s7x627 :=
  leaf 7 s7x627 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x628 : loses 7 s7x628 :=
  leaf 7 s7x628 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x629 : loses 7 s7x629 :=
  leaf 7 s7x629 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x630 : loses 7 s7x630 :=
  leaf 7 s7x630 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x631 : loses 7 s7x631 :=
  leaf 7 s7x631 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x632 : loses 7 s7x632 :=
  leaf 7 s7x632 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x633 : loses 7 s7x633 :=
  leaf 7 s7x633 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x634 : loses 7 s7x634 :=
  leaf 7 s7x634 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x635 : loses 7 s7x635 :=
  leaf 7 s7x635 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x636 : loses 7 s7x636 :=
  leaf 7 s7x636 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x637 : loses 7 s7x637 :=
  leaf 7 s7x637 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x638 : loses 7 s7x638 :=
  leaf 7 s7x638 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x639 : loses 7 s7x639 :=
  leaf 7 s7x639 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x640 : loses 7 s7x640 :=
  leaf 7 s7x640 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x641 : loses 7 s7x641 :=
  leaf 7 s7x641 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x642 : loses 7 s7x642 :=
  leaf 7 s7x642 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x643 : loses 7 s7x643 :=
  leaf 7 s7x643 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x644 : loses 7 s7x644 :=
  leaf 7 s7x644 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x645 : loses 7 s7x645 :=
  leaf 7 s7x645 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x646 : loses 7 s7x646 :=
  leaf 7 s7x646 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x647 : loses 7 s7x647 :=
  leaf 7 s7x647 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x648 : loses 7 s7x648 :=
  leaf 7 s7x648 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x649 : loses 7 s7x649 :=
  leaf 7 s7x649 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x650 : loses 7 s7x650 :=
  leaf 7 s7x650 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x651 : loses 7 s7x651 :=
  leaf 7 s7x651 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x652 : loses 7 s7x652 :=
  leaf 7 s7x652 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x653 : loses 7 s7x653 :=
  leaf 7 s7x653 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x654 : loses 7 s7x654 :=
  leaf 7 s7x654 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x655 : loses 7 s7x655 :=
  leaf 7 s7x655 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x656 : loses 7 s7x656 :=
  leaf 7 s7x656 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x657 : loses 7 s7x657 :=
  leaf 7 s7x657 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x658 : loses 7 s7x658 :=
  leaf 7 s7x658 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x659 : loses 7 s7x659 :=
  leaf 7 s7x659 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x660 : loses 7 s7x660 :=
  leaf 7 s7x660 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x661 : loses 7 s7x661 :=
  leaf 7 s7x661 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x662 : loses 7 s7x662 :=
  leaf 7 s7x662 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x663 : loses 7 s7x663 :=
  leaf 7 s7x663 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x664 : loses 7 s7x664 :=
  leaf 7 s7x664 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x665 : loses 7 s7x665 :=
  leaf 7 s7x665 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x666 : loses 7 s7x666 :=
  leaf 7 s7x666 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x667 : loses 7 s7x667 :=
  leaf 7 s7x667 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x668 : loses 7 s7x668 :=
  leaf 7 s7x668 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x669 : loses 7 s7x669 :=
  leaf 7 s7x669 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x670 : loses 7 s7x670 :=
  leaf 7 s7x670 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x671 : loses 7 s7x671 :=
  leaf 7 s7x671 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x672 : loses 7 s7x672 :=
  leaf 7 s7x672 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x673 : loses 7 s7x673 :=
  leaf 7 s7x673 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x674 : loses 7 s7x674 :=
  leaf 7 s7x674 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x675 : loses 7 s7x675 :=
  leaf 7 s7x675 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x676 : loses 7 s7x676 :=
  leaf 7 s7x676 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x677 : loses 7 s7x677 :=
  leaf 7 s7x677 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x678 : loses 7 s7x678 :=
  leaf 7 s7x678 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x679 : loses 7 s7x679 :=
  leaf 7 s7x679 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x680 : loses 7 s7x680 :=
  leaf 7 s7x680 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x681 : loses 7 s7x681 :=
  leaf 7 s7x681 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x682 : loses 7 s7x682 :=
  leaf 7 s7x682 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x683 : loses 7 s7x683 :=
  leaf 7 s7x683 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x684 : loses 7 s7x684 :=
  leaf 7 s7x684 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x685 : loses 7 s7x685 :=
  leaf 7 s7x685 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x686 : loses 7 s7x686 :=
  leaf 7 s7x686 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x687 : loses 7 s7x687 :=
  leaf 7 s7x687 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x688 : loses 7 s7x688 :=
  leaf 7 s7x688 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x689 : loses 7 s7x689 :=
  leaf 7 s7x689 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x690 : loses 7 s7x690 :=
  leaf 7 s7x690 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x691 : loses 7 s7x691 :=
  leaf 7 s7x691 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x692 : loses 7 s7x692 :=
  leaf 7 s7x692 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x693 : loses 7 s7x693 :=
  leaf 7 s7x693 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x694 : loses 7 s7x694 :=
  leaf 7 s7x694 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x695 : loses 7 s7x695 :=
  leaf 7 s7x695 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x696 : loses 7 s7x696 :=
  leaf 7 s7x696 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x697 : loses 7 s7x697 :=
  leaf 7 s7x697 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x698 : loses 7 s7x698 :=
  leaf 7 s7x698 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x699 : loses 7 s7x699 :=
  leaf 7 s7x699 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x700 : loses 7 s7x700 :=
  leaf 7 s7x700 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x701 : loses 7 s7x701 :=
  leaf 7 s7x701 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x702 : loses 7 s7x702 :=
  leaf 7 s7x702 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x703 : loses 7 s7x703 :=
  leaf 7 s7x703 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x704 : loses 7 s7x704 :=
  leaf 7 s7x704 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x705 : loses 7 s7x705 :=
  leaf 7 s7x705 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x706 : loses 7 s7x706 :=
  leaf 7 s7x706 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x707 : loses 7 s7x707 :=
  leaf 7 s7x707 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x708 : loses 7 s7x708 :=
  leaf 7 s7x708 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x709 : loses 7 s7x709 :=
  leaf 7 s7x709 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x710 : loses 7 s7x710 :=
  leaf 7 s7x710 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x711 : loses 7 s7x711 :=
  leaf 7 s7x711 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x712 : loses 7 s7x712 :=
  leaf 7 s7x712 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x713 : loses 7 s7x713 :=
  leaf 7 s7x713 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x714 : loses 7 s7x714 :=
  leaf 7 s7x714 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x715 : loses 7 s7x715 :=
  leaf 7 s7x715 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x716 : loses 7 s7x716 :=
  leaf 7 s7x716 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x717 : loses 7 s7x717 :=
  leaf 7 s7x717 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x718 : loses 7 s7x718 :=
  leaf 7 s7x718 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x719 : loses 7 s7x719 :=
  leaf 7 s7x719 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x720 : loses 7 s7x720 :=
  leaf 7 s7x720 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x721 : loses 7 s7x721 :=
  leaf 7 s7x721 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x722 : loses 7 s7x722 :=
  leaf 7 s7x722 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x723 : loses 7 s7x723 :=
  leaf 7 s7x723 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x724 : loses 7 s7x724 :=
  leaf 7 s7x724 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x725 : loses 7 s7x725 :=
  leaf 7 s7x725 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x726 : loses 7 s7x726 :=
  leaf 7 s7x726 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x727 : loses 7 s7x727 :=
  leaf 7 s7x727 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x728 : loses 7 s7x728 :=
  leaf 7 s7x728 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x729 : loses 7 s7x729 :=
  leaf 7 s7x729 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x730 : loses 7 s7x730 :=
  leaf 7 s7x730 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x731 : loses 7 s7x731 :=
  leaf 7 s7x731 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x732 : loses 7 s7x732 :=
  leaf 7 s7x732 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x733 : loses 7 s7x733 :=
  leaf 7 s7x733 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x734 : loses 7 s7x734 :=
  leaf 7 s7x734 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x735 : loses 7 s7x735 :=
  leaf 7 s7x735 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x736 : loses 7 s7x736 :=
  leaf 7 s7x736 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x737 : loses 7 s7x737 :=
  leaf 7 s7x737 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x738 : loses 7 s7x738 :=
  leaf 7 s7x738 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x739 : loses 7 s7x739 :=
  leaf 7 s7x739 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x740 : loses 7 s7x740 :=
  leaf 7 s7x740 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x741 : loses 7 s7x741 :=
  leaf 7 s7x741 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x742 : loses 7 s7x742 :=
  leaf 7 s7x742 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x743 : loses 7 s7x743 :=
  leaf 7 s7x743 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x744 : loses 7 s7x744 :=
  leaf 7 s7x744 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x745 : loses 7 s7x745 :=
  leaf 7 s7x745 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x746 : loses 7 s7x746 :=
  leaf 7 s7x746 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x747 : loses 7 s7x747 :=
  leaf 7 s7x747 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x748 : loses 7 s7x748 :=
  leaf 7 s7x748 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x749 : loses 7 s7x749 :=
  leaf 7 s7x749 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x750 : loses 7 s7x750 :=
  leaf 7 s7x750 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x751 : loses 7 s7x751 :=
  leaf 7 s7x751 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x752 : loses 7 s7x752 :=
  leaf 7 s7x752 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x753 : loses 7 s7x753 :=
  leaf 7 s7x753 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x754 : loses 7 s7x754 :=
  leaf 7 s7x754 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x755 : loses 7 s7x755 :=
  leaf 7 s7x755 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x756 : loses 7 s7x756 :=
  leaf 7 s7x756 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x757 : loses 7 s7x757 :=
  leaf 7 s7x757 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x758 : loses 7 s7x758 :=
  leaf 7 s7x758 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x759 : loses 7 s7x759 :=
  leaf 7 s7x759 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x760 : loses 7 s7x760 :=
  leaf 7 s7x760 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x761 : loses 7 s7x761 :=
  leaf 7 s7x761 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x762 : loses 7 s7x762 :=
  leaf 7 s7x762 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x763 : loses 7 s7x763 :=
  leaf 7 s7x763 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x764 : loses 7 s7x764 :=
  leaf 7 s7x764 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x765 : loses 7 s7x765 :=
  leaf 7 s7x765 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x766 : loses 7 s7x766 :=
  leaf 7 s7x766 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x767 : loses 7 s7x767 :=
  leaf 7 s7x767 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x768 : loses 7 s7x768 :=
  leaf 7 s7x768 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x769 : loses 7 s7x769 :=
  leaf 7 s7x769 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x770 : loses 7 s7x770 :=
  leaf 7 s7x770 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x771 : loses 7 s7x771 :=
  leaf 7 s7x771 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x772 : loses 7 s7x772 :=
  leaf 7 s7x772 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x773 : loses 7 s7x773 :=
  leaf 7 s7x773 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x774 : loses 7 s7x774 :=
  leaf 7 s7x774 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x775 : loses 7 s7x775 :=
  leaf 7 s7x775 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x776 : loses 7 s7x776 :=
  leaf 7 s7x776 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x777 : loses 7 s7x777 :=
  leaf 7 s7x777 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x778 : loses 7 s7x778 :=
  leaf 7 s7x778 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x779 : loses 7 s7x779 :=
  leaf 7 s7x779 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x780 : loses 7 s7x780 :=
  leaf 7 s7x780 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x781 : loses 7 s7x781 :=
  leaf 7 s7x781 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x782 : loses 7 s7x782 :=
  leaf 7 s7x782 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x783 : loses 7 s7x783 :=
  leaf 7 s7x783 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x784 : loses 7 s7x784 :=
  leaf 7 s7x784 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x785 : loses 7 s7x785 :=
  leaf 7 s7x785 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x786 : loses 7 s7x786 :=
  leaf 7 s7x786 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x787 : loses 7 s7x787 :=
  leaf 7 s7x787 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x788 : loses 7 s7x788 :=
  leaf 7 s7x788 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x789 : loses 7 s7x789 :=
  leaf 7 s7x789 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x790 : loses 7 s7x790 :=
  leaf 7 s7x790 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x791 : loses 7 s7x791 :=
  leaf 7 s7x791 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x792 : loses 7 s7x792 :=
  leaf 7 s7x792 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x793 : loses 7 s7x793 :=
  leaf 7 s7x793 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x794 : loses 7 s7x794 :=
  leaf 7 s7x794 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x795 : loses 7 s7x795 :=
  leaf 7 s7x795 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x796 : loses 7 s7x796 :=
  leaf 7 s7x796 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x797 : loses 7 s7x797 :=
  leaf 7 s7x797 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x798 : loses 7 s7x798 :=
  leaf 7 s7x798 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x799 : loses 7 s7x799 :=
  leaf 7 s7x799 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x800 : loses 7 s7x800 :=
  leaf 7 s7x800 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x801 : loses 7 s7x801 :=
  leaf 7 s7x801 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x802 : loses 7 s7x802 :=
  leaf 7 s7x802 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x803 : loses 7 s7x803 :=
  leaf 7 s7x803 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x804 : loses 7 s7x804 :=
  leaf 7 s7x804 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x805 : loses 7 s7x805 :=
  leaf 7 s7x805 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x806 : loses 7 s7x806 :=
  leaf 7 s7x806 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x807 : loses 7 s7x807 :=
  leaf 7 s7x807 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x808 : loses 7 s7x808 :=
  leaf 7 s7x808 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x809 : loses 7 s7x809 :=
  leaf 7 s7x809 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x810 : loses 7 s7x810 :=
  leaf 7 s7x810 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x811 : loses 7 s7x811 :=
  leaf 7 s7x811 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x812 : loses 7 s7x812 :=
  leaf 7 s7x812 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x813 : loses 7 s7x813 :=
  leaf 7 s7x813 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x814 : loses 7 s7x814 :=
  leaf 7 s7x814 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x815 : loses 7 s7x815 :=
  leaf 7 s7x815 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x816 : loses 7 s7x816 :=
  leaf 7 s7x816 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x817 : loses 7 s7x817 :=
  leaf 7 s7x817 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x818 : loses 7 s7x818 :=
  leaf 7 s7x818 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x819 : loses 7 s7x819 :=
  leaf 7 s7x819 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x820 : loses 7 s7x820 :=
  leaf 7 s7x820 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x821 : loses 7 s7x821 :=
  leaf 7 s7x821 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x822 : loses 7 s7x822 :=
  leaf 7 s7x822 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x823 : loses 7 s7x823 :=
  leaf 7 s7x823 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x824 : loses 7 s7x824 :=
  leaf 7 s7x824 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x825 : loses 7 s7x825 :=
  leaf 7 s7x825 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x826 : loses 7 s7x826 :=
  leaf 7 s7x826 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x827 : loses 7 s7x827 :=
  leaf 7 s7x827 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x828 : loses 7 s7x828 :=
  leaf 7 s7x828 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x829 : loses 7 s7x829 :=
  leaf 7 s7x829 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x830 : loses 7 s7x830 :=
  leaf 7 s7x830 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x831 : loses 7 s7x831 :=
  leaf 7 s7x831 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x832 : loses 7 s7x832 :=
  leaf 7 s7x832 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x833 : loses 7 s7x833 :=
  leaf 7 s7x833 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x834 : loses 7 s7x834 :=
  leaf 7 s7x834 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x835 : loses 7 s7x835 :=
  leaf 7 s7x835 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x836 : loses 7 s7x836 :=
  leaf 7 s7x836 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x837 : loses 7 s7x837 :=
  leaf 7 s7x837 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x838 : loses 7 s7x838 :=
  leaf 7 s7x838 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x839 : loses 7 s7x839 :=
  leaf 7 s7x839 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x840 : loses 7 s7x840 :=
  leaf 7 s7x840 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x841 : loses 7 s7x841 :=
  leaf 7 s7x841 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x842 : loses 7 s7x842 :=
  leaf 7 s7x842 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x843 : loses 7 s7x843 :=
  leaf 7 s7x843 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x844 : loses 7 s7x844 :=
  leaf 7 s7x844 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x845 : loses 7 s7x845 :=
  leaf 7 s7x845 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x846 : loses 7 s7x846 :=
  leaf 7 s7x846 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x847 : loses 7 s7x847 :=
  leaf 7 s7x847 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x848 : loses 7 s7x848 :=
  leaf 7 s7x848 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x849 : loses 7 s7x849 :=
  leaf 7 s7x849 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x850 : loses 7 s7x850 :=
  leaf 7 s7x850 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x851 : loses 7 s7x851 :=
  leaf 7 s7x851 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x852 : loses 7 s7x852 :=
  leaf 7 s7x852 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x853 : loses 7 s7x853 :=
  leaf 7 s7x853 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x854 : loses 7 s7x854 :=
  leaf 7 s7x854 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x855 : loses 7 s7x855 :=
  leaf 7 s7x855 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x856 : loses 7 s7x856 :=
  leaf 7 s7x856 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x857 : loses 7 s7x857 :=
  leaf 7 s7x857 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x858 : loses 7 s7x858 :=
  leaf 7 s7x858 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x859 : loses 7 s7x859 :=
  leaf 7 s7x859 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x860 : loses 7 s7x860 :=
  leaf 7 s7x860 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x861 : loses 7 s7x861 :=
  leaf 7 s7x861 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x862 : loses 7 s7x862 :=
  leaf 7 s7x862 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x863 : loses 7 s7x863 :=
  leaf 7 s7x863 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x864 : loses 7 s7x864 :=
  leaf 7 s7x864 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x865 : loses 7 s7x865 :=
  leaf 7 s7x865 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x866 : loses 7 s7x866 :=
  leaf 7 s7x866 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x867 : loses 7 s7x867 :=
  leaf 7 s7x867 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x868 : loses 7 s7x868 :=
  leaf 7 s7x868 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x869 : loses 7 s7x869 :=
  leaf 7 s7x869 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x870 : loses 7 s7x870 :=
  leaf 7 s7x870 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x871 : loses 7 s7x871 :=
  leaf 7 s7x871 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x872 : loses 7 s7x872 :=
  leaf 7 s7x872 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x873 : loses 7 s7x873 :=
  leaf 7 s7x873 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x874 : loses 7 s7x874 :=
  leaf 7 s7x874 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x875 : loses 7 s7x875 :=
  leaf 7 s7x875 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x876 : loses 7 s7x876 :=
  leaf 7 s7x876 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x877 : loses 7 s7x877 :=
  leaf 7 s7x877 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x878 : loses 7 s7x878 :=
  leaf 7 s7x878 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x879 : loses 7 s7x879 :=
  leaf 7 s7x879 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x880 : loses 7 s7x880 :=
  leaf 7 s7x880 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x881 : loses 7 s7x881 :=
  leaf 7 s7x881 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x882 : loses 7 s7x882 :=
  leaf 7 s7x882 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x883 : loses 7 s7x883 :=
  leaf 7 s7x883 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x884 : loses 7 s7x884 :=
  leaf 7 s7x884 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x885 : loses 7 s7x885 :=
  leaf 7 s7x885 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x886 : loses 7 s7x886 :=
  leaf 7 s7x886 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x887 : loses 7 s7x887 :=
  leaf 7 s7x887 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x888 : loses 7 s7x888 :=
  leaf 7 s7x888 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x889 : loses 7 s7x889 :=
  leaf 7 s7x889 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x890 : loses 7 s7x890 :=
  leaf 7 s7x890 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x891 : loses 7 s7x891 :=
  leaf 7 s7x891 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x892 : loses 7 s7x892 :=
  leaf 7 s7x892 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x893 : loses 7 s7x893 :=
  leaf 7 s7x893 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x894 : loses 7 s7x894 :=
  leaf 7 s7x894 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x895 : loses 7 s7x895 :=
  leaf 7 s7x895 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x896 : loses 7 s7x896 :=
  leaf 7 s7x896 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x897 : loses 7 s7x897 :=
  leaf 7 s7x897 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x898 : loses 7 s7x898 :=
  leaf 7 s7x898 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x899 : loses 7 s7x899 :=
  leaf 7 s7x899 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x900 : loses 7 s7x900 :=
  leaf 7 s7x900 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x901 : loses 7 s7x901 :=
  leaf 7 s7x901 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x902 : loses 7 s7x902 :=
  leaf 7 s7x902 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x903 : loses 7 s7x903 :=
  leaf 7 s7x903 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x904 : loses 7 s7x904 :=
  leaf 7 s7x904 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x905 : loses 7 s7x905 :=
  leaf 7 s7x905 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x906 : loses 7 s7x906 :=
  leaf 7 s7x906 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x907 : loses 7 s7x907 :=
  leaf 7 s7x907 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x908 : loses 7 s7x908 :=
  leaf 7 s7x908 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x909 : loses 7 s7x909 :=
  leaf 7 s7x909 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x910 : loses 7 s7x910 :=
  leaf 7 s7x910 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x911 : loses 7 s7x911 :=
  leaf 7 s7x911 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x912 : loses 7 s7x912 :=
  leaf 7 s7x912 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x913 : loses 7 s7x913 :=
  leaf 7 s7x913 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x914 : loses 7 s7x914 :=
  leaf 7 s7x914 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x915 : loses 7 s7x915 :=
  leaf 7 s7x915 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x916 : loses 7 s7x916 :=
  leaf 7 s7x916 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x917 : loses 7 s7x917 :=
  leaf 7 s7x917 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x918 : loses 7 s7x918 :=
  leaf 7 s7x918 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x919 : loses 7 s7x919 :=
  leaf 7 s7x919 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x920 : loses 7 s7x920 :=
  leaf 7 s7x920 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x921 : loses 7 s7x921 :=
  leaf 7 s7x921 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x922 : loses 7 s7x922 :=
  leaf 7 s7x922 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x923 : loses 7 s7x923 :=
  leaf 7 s7x923 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x924 : loses 7 s7x924 :=
  leaf 7 s7x924 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x925 : loses 7 s7x925 :=
  leaf 7 s7x925 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x926 : loses 7 s7x926 :=
  leaf 7 s7x926 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x927 : loses 7 s7x927 :=
  leaf 7 s7x927 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x928 : loses 7 s7x928 :=
  leaf 7 s7x928 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x929 : loses 7 s7x929 :=
  leaf 7 s7x929 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x930 : loses 7 s7x930 :=
  leaf 7 s7x930 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x931 : loses 7 s7x931 :=
  leaf 7 s7x931 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x932 : loses 7 s7x932 :=
  leaf 7 s7x932 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x933 : loses 7 s7x933 :=
  leaf 7 s7x933 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x934 : loses 7 s7x934 :=
  leaf 7 s7x934 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x935 : loses 7 s7x935 :=
  leaf 7 s7x935 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x936 : loses 7 s7x936 :=
  leaf 7 s7x936 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x937 : loses 7 s7x937 :=
  leaf 7 s7x937 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x938 : loses 7 s7x938 :=
  leaf 7 s7x938 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x939 : loses 7 s7x939 :=
  leaf 7 s7x939 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x940 : loses 7 s7x940 :=
  leaf 7 s7x940 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x941 : loses 7 s7x941 :=
  leaf 7 s7x941 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x942 : loses 7 s7x942 :=
  leaf 7 s7x942 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x943 : loses 7 s7x943 :=
  leaf 7 s7x943 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x944 : loses 7 s7x944 :=
  leaf 7 s7x944 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x945 : loses 7 s7x945 :=
  leaf 7 s7x945 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x946 : loses 7 s7x946 :=
  leaf 7 s7x946 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x947 : loses 7 s7x947 :=
  leaf 7 s7x947 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x948 : loses 7 s7x948 :=
  leaf 7 s7x948 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x949 : loses 7 s7x949 :=
  leaf 7 s7x949 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x0 : loses 8 s8x0 :=
  certify 7 s8x0 [s7x0, s7x1, s7x2, s7x3, s7x4, s7x5, s7x6, s7x7, s7x8, s7x9, s7x10, s7x11, s7x12, s7x13, s7x14, s7x15, s7x16, s7x17, s7x18, s7x19, s7x20, s7x21, s7x22, s7x23, s7x24, s7x25, s7x26, s7x27, s7x28, s7x29, s7x30, s7x31, s7x32, s7x33, s7x34, s7x35, s7x36, s7x37]
    (moreKids b7x0 (moreKids b7x1 (moreKids b7x2 (moreKids b7x3 (moreKids b7x4 (moreKids b7x5 (moreKids b7x6 (moreKids b7x7 (moreKids b7x8 (moreKids b7x9 (moreKids b7x10 (moreKids b7x11 (moreKids b7x12 (moreKids b7x13 (moreKids b7x14 (moreKids b7x15 (moreKids b7x16 (moreKids b7x17 (moreKids b7x18 (moreKids b7x19 (moreKids b7x20 (moreKids b7x21 (moreKids b7x22 (moreKids b7x23 (moreKids b7x24 (moreKids b7x25 (moreKids b7x26 (moreKids b7x27 (moreKids b7x28 (moreKids b7x29 (moreKids b7x30 (moreKids b7x31 (moreKids b7x32 (moreKids b7x33 (moreKids b7x34 (moreKids b7x35 (moreKids b7x36 (moreKids b7x37 (noKids 7)))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x1 : loses 8 s8x1 :=
  certify 7 s8x1 [s7x38, s7x39, s7x40, s7x41, s7x42, s7x43, s7x44, s7x45, s7x46, s7x47, s7x48, s7x49, s7x50, s7x51, s7x52, s7x53]
    (moreKids b7x38 (moreKids b7x39 (moreKids b7x40 (moreKids b7x41 (moreKids b7x42 (moreKids b7x43 (moreKids b7x44 (moreKids b7x45 (moreKids b7x46 (moreKids b7x47 (moreKids b7x48 (moreKids b7x49 (moreKids b7x50 (moreKids b7x51 (moreKids b7x52 (moreKids b7x53 (noKids 7)))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x2 : loses 8 s8x2 :=
  certify 7 s8x2 [s7x44, s7x54, s7x55, s7x56, s7x57, s7x58, s7x59, s7x60, s7x61, s7x62]
    (moreKids b7x44 (moreKids b7x54 (moreKids b7x55 (moreKids b7x56 (moreKids b7x57 (moreKids b7x58 (moreKids b7x59 (moreKids b7x60 (moreKids b7x61 (moreKids b7x62 (noKids 7)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x3 : loses 8 s8x3 :=
  certify 7 s8x3 [s7x63, s7x64, s7x65, s7x66, s7x67, s7x68, s7x69, s7x70, s7x71]
    (moreKids b7x63 (moreKids b7x64 (moreKids b7x65 (moreKids b7x66 (moreKids b7x67 (moreKids b7x68 (moreKids b7x69 (moreKids b7x70 (moreKids b7x71 (noKids 7))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x4 : loses 8 s8x4 :=
  certify 7 s8x4 [s7x72, s7x73, s7x74, s7x75, s7x76, s7x77, s7x78, s7x79, s7x80, s7x81, s7x82, s7x83, s7x84, s7x85, s7x86, s7x87, s7x88, s7x89, s7x90, s7x91, s7x92, s7x93, s7x94, s7x95, s7x96, s7x97, s7x98, s7x99, s7x100, s7x101, s7x102, s7x103, s7x104, s7x105, s7x106, s7x107]
    (moreKids b7x72 (moreKids b7x73 (moreKids b7x74 (moreKids b7x75 (moreKids b7x76 (moreKids b7x77 (moreKids b7x78 (moreKids b7x79 (moreKids b7x80 (moreKids b7x81 (moreKids b7x82 (moreKids b7x83 (moreKids b7x84 (moreKids b7x85 (moreKids b7x86 (moreKids b7x87 (moreKids b7x88 (moreKids b7x89 (moreKids b7x90 (moreKids b7x91 (moreKids b7x92 (moreKids b7x93 (moreKids b7x94 (moreKids b7x95 (moreKids b7x96 (moreKids b7x97 (moreKids b7x98 (moreKids b7x99 (moreKids b7x100 (moreKids b7x101 (moreKids b7x102 (moreKids b7x103 (moreKids b7x104 (moreKids b7x105 (moreKids b7x106 (moreKids b7x107 (noKids 7)))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x5 : loses 8 s8x5 :=
  certify 7 s8x5 [s7x108, s7x109, s7x110, s7x111, s7x112, s7x113, s7x114, s7x115, s7x116, s7x117, s7x118, s7x119]
    (moreKids b7x108 (moreKids b7x109 (moreKids b7x110 (moreKids b7x111 (moreKids b7x112 (moreKids b7x113 (moreKids b7x114 (moreKids b7x115 (moreKids b7x116 (moreKids b7x117 (moreKids b7x118 (moreKids b7x119 (noKids 7)))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x6 : loses 8 s8x6 :=
  certify 7 s8x6 [s7x120, s7x121, s7x122, s7x123, s7x124, s7x125, s7x126, s7x127, s7x128, s7x129, s7x130]
    (moreKids b7x120 (moreKids b7x121 (moreKids b7x122 (moreKids b7x123 (moreKids b7x124 (moreKids b7x125 (moreKids b7x126 (moreKids b7x127 (moreKids b7x128 (moreKids b7x129 (moreKids b7x130 (noKids 7))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x7 : loses 8 s8x7 :=
  certify 7 s8x7 [s7x45, s7x63, s7x131, s7x132, s7x133, s7x134, s7x135, s7x136, s7x137, s7x138, s7x139, s7x140, s7x141, s7x142, s7x143, s7x144, s7x145, s7x146, s7x147, s7x148, s7x149, s7x150, s7x151, s7x152, s7x153, s7x154, s7x155, s7x156, s7x157, s7x158, s7x159, s7x160, s7x161, s7x162, s7x163, s7x164, s7x165, s7x166, s7x167, s7x168, s7x169, s7x170, s7x171, s7x172, s7x173, s7x174, s7x175, s7x176, s7x177, s7x178, s7x179]
    (moreKids b7x45 (moreKids b7x63 (moreKids b7x131 (moreKids b7x132 (moreKids b7x133 (moreKids b7x134 (moreKids b7x135 (moreKids b7x136 (moreKids b7x137 (moreKids b7x138 (moreKids b7x139 (moreKids b7x140 (moreKids b7x141 (moreKids b7x142 (moreKids b7x143 (moreKids b7x144 (moreKids b7x145 (moreKids b7x146 (moreKids b7x147 (moreKids b7x148 (moreKids b7x149 (moreKids b7x150 (moreKids b7x151 (moreKids b7x152 (moreKids b7x153 (moreKids b7x154 (moreKids b7x155 (moreKids b7x156 (moreKids b7x157 (moreKids b7x158 (moreKids b7x159 (moreKids b7x160 (moreKids b7x161 (moreKids b7x162 (moreKids b7x163 (moreKids b7x164 (moreKids b7x165 (moreKids b7x166 (moreKids b7x167 (moreKids b7x168 (moreKids b7x169 (moreKids b7x170 (moreKids b7x171 (moreKids b7x172 (moreKids b7x173 (moreKids b7x174 (moreKids b7x175 (moreKids b7x176 (moreKids b7x177 (moreKids b7x178 (moreKids b7x179 (noKids 7))))))))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x8 : loses 8 s8x8 :=
  certify 7 s8x8 [s7x45, s7x54, s7x63, s7x108, s7x156, s7x161, s7x180, s7x181, s7x182, s7x183, s7x184, s7x185, s7x186, s7x187, s7x188, s7x189, s7x190, s7x191, s7x192, s7x193, s7x194, s7x195, s7x196, s7x197, s7x198, s7x199, s7x200, s7x201]
    (moreKids b7x45 (moreKids b7x54 (moreKids b7x63 (moreKids b7x108 (moreKids b7x156 (moreKids b7x161 (moreKids b7x180 (moreKids b7x181 (moreKids b7x182 (moreKids b7x183 (moreKids b7x184 (moreKids b7x185 (moreKids b7x186 (moreKids b7x187 (moreKids b7x188 (moreKids b7x189 (moreKids b7x190 (moreKids b7x191 (moreKids b7x192 (moreKids b7x193 (moreKids b7x194 (moreKids b7x195 (moreKids b7x196 (moreKids b7x197 (moreKids b7x198 (moreKids b7x199 (moreKids b7x200 (moreKids b7x201 (noKids 7)))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x9 : loses 8 s8x9 :=
  certify 7 s8x9 [s7x63, s7x91, s7x146, s7x159, s7x164, s7x202, s7x203, s7x204, s7x205, s7x206, s7x207, s7x208, s7x209, s7x210, s7x211, s7x212, s7x213, s7x214, s7x215, s7x216, s7x217, s7x218, s7x219, s7x220, s7x221, s7x222, s7x223, s7x224, s7x225, s7x226, s7x227, s7x228, s7x229, s7x230, s7x231, s7x232, s7x233, s7x234, s7x235, s7x236, s7x237, s7x238]
    (moreKids b7x63 (moreKids b7x91 (moreKids b7x146 (moreKids b7x159 (moreKids b7x164 (moreKids b7x202 (moreKids b7x203 (moreKids b7x204 (moreKids b7x205 (moreKids b7x206 (moreKids b7x207 (moreKids b7x208 (moreKids b7x209 (moreKids b7x210 (moreKids b7x211 (moreKids b7x212 (moreKids b7x213 (moreKids b7x214 (moreKids b7x215 (moreKids b7x216 (moreKids b7x217 (moreKids b7x218 (moreKids b7x219 (moreKids b7x220 (moreKids b7x221 (moreKids b7x222 (moreKids b7x223 (moreKids b7x224 (moreKids b7x225 (moreKids b7x226 (moreKids b7x227 (moreKids b7x228 (moreKids b7x229 (moreKids b7x230 (moreKids b7x231 (moreKids b7x232 (moreKids b7x233 (moreKids b7x234 (moreKids b7x235 (moreKids b7x236 (moreKids b7x237 (moreKids b7x238 (noKids 7)))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x10 : loses 8 s8x10 :=
  certify 7 s8x10 [s7x122, s7x239, s7x240, s7x241, s7x242, s7x243, s7x244, s7x245, s7x246, s7x247, s7x248, s7x249, s7x250]
    (moreKids b7x122 (moreKids b7x239 (moreKids b7x240 (moreKids b7x241 (moreKids b7x242 (moreKids b7x243 (moreKids b7x244 (moreKids b7x245 (moreKids b7x246 (moreKids b7x247 (moreKids b7x248 (moreKids b7x249 (moreKids b7x250 (noKids 7))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x11 : loses 8 s8x11 :=
  certify 7 s8x11 [s7x156, s7x251, s7x252, s7x253, s7x254, s7x255, s7x256, s7x257, s7x258, s7x259, s7x260, s7x261, s7x262]
    (moreKids b7x156 (moreKids b7x251 (moreKids b7x252 (moreKids b7x253 (moreKids b7x254 (moreKids b7x255 (moreKids b7x256 (moreKids b7x257 (moreKids b7x258 (moreKids b7x259 (moreKids b7x260 (moreKids b7x261 (moreKids b7x262 (noKids 7))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x12 : loses 8 s8x12 :=
  certify 7 s8x12 [s7x46, s7x64, s7x92, s7x123, s7x225, s7x263, s7x264, s7x265, s7x266, s7x267, s7x268, s7x269, s7x270, s7x271, s7x272, s7x273, s7x274, s7x275, s7x276, s7x277, s7x278, s7x279, s7x280, s7x281, s7x282, s7x283, s7x284, s7x285, s7x286, s7x287, s7x288, s7x289, s7x290, s7x291, s7x292, s7x293, s7x294, s7x295, s7x296, s7x297, s7x298, s7x299, s7x300, s7x301, s7x302, s7x303, s7x304, s7x305, s7x306]
    (moreKids b7x46 (moreKids b7x64 (moreKids b7x92 (moreKids b7x123 (moreKids b7x225 (moreKids b7x263 (moreKids b7x264 (moreKids b7x265 (moreKids b7x266 (moreKids b7x267 (moreKids b7x268 (moreKids b7x269 (moreKids b7x270 (moreKids b7x271 (moreKids b7x272 (moreKids b7x273 (moreKids b7x274 (moreKids b7x275 (moreKids b7x276 (moreKids b7x277 (moreKids b7x278 (moreKids b7x279 (moreKids b7x280 (moreKids b7x281 (moreKids b7x282 (moreKids b7x283 (moreKids b7x284 (moreKids b7x285 (moreKids b7x286 (moreKids b7x287 (moreKids b7x288 (moreKids b7x289 (moreKids b7x290 (moreKids b7x291 (moreKids b7x292 (moreKids b7x293 (moreKids b7x294 (moreKids b7x295 (moreKids b7x296 (moreKids b7x297 (moreKids b7x298 (moreKids b7x299 (moreKids b7x300 (moreKids b7x301 (moreKids b7x302 (moreKids b7x303 (moreKids b7x304 (moreKids b7x305 (moreKids b7x306 (noKids 7))))))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x13 : loses 8 s8x13 :=
  certify 7 s8x13 [s7x46, s7x55, s7x64, s7x109, s7x116, s7x123, s7x180, s7x181, s7x239, s7x247, s7x296, s7x307, s7x308, s7x309, s7x310, s7x311, s7x312, s7x313, s7x314, s7x315, s7x316, s7x317, s7x318, s7x319, s7x320, s7x321, s7x322, s7x323, s7x324, s7x325]
    (moreKids b7x46 (moreKids b7x55 (moreKids b7x64 (moreKids b7x109 (moreKids b7x116 (moreKids b7x123 (moreKids b7x180 (moreKids b7x181 (moreKids b7x239 (moreKids b7x247 (moreKids b7x296 (moreKids b7x307 (moreKids b7x308 (moreKids b7x309 (moreKids b7x310 (moreKids b7x311 (moreKids b7x312 (moreKids b7x313 (moreKids b7x314 (moreKids b7x315 (moreKids b7x316 (moreKids b7x317 (moreKids b7x318 (moreKids b7x319 (moreKids b7x320 (moreKids b7x321 (moreKids b7x322 (moreKids b7x323 (moreKids b7x324 (moreKids b7x325 (noKids 7)))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x14 : loses 8 s8x14 :=
  certify 7 s8x14 [s7x64, s7x94, s7x203, s7x227, s7x278, s7x294, s7x298, s7x326, s7x327, s7x328, s7x329, s7x330, s7x331, s7x332, s7x333, s7x334, s7x335, s7x336, s7x337, s7x338, s7x339, s7x340, s7x341, s7x342, s7x343, s7x344, s7x345, s7x346, s7x347, s7x348]
    (moreKids b7x64 (moreKids b7x94 (moreKids b7x203 (moreKids b7x227 (moreKids b7x278 (moreKids b7x294 (moreKids b7x298 (moreKids b7x326 (moreKids b7x327 (moreKids b7x328 (moreKids b7x329 (moreKids b7x330 (moreKids b7x331 (moreKids b7x332 (moreKids b7x333 (moreKids b7x334 (moreKids b7x335 (moreKids b7x336 (moreKids b7x337 (moreKids b7x338 (moreKids b7x339 (moreKids b7x340 (moreKids b7x341 (moreKids b7x342 (moreKids b7x343 (moreKids b7x344 (moreKids b7x345 (moreKids b7x346 (moreKids b7x347 (moreKids b7x348 (noKids 7)))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x15 : loses 8 s8x15 :=
  certify 7 s8x15 [s7x182, s7x255, s7x349, s7x350, s7x351, s7x352, s7x353, s7x354, s7x355]
    (moreKids b7x182 (moreKids b7x255 (moreKids b7x349 (moreKids b7x350 (moreKids b7x351 (moreKids b7x352 (moreKids b7x353 (moreKids b7x354 (moreKids b7x355 (noKids 7))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x16 : loses 8 s8x16 :=
  certify 7 s8x16 [s7x183, s7x307, s7x356, s7x357, s7x358, s7x359, s7x360, s7x361, s7x362, s7x363, s7x364]
    (moreKids b7x183 (moreKids b7x307 (moreKids b7x356 (moreKids b7x357 (moreKids b7x358 (moreKids b7x359 (moreKids b7x360 (moreKids b7x361 (moreKids b7x362 (moreKids b7x363 (moreKids b7x364 (noKids 7))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x17 : loses 8 s8x17 :=
  certify 7 s8x17 [s7x161, s7x296, s7x365, s7x366, s7x367, s7x368, s7x369, s7x370, s7x371, s7x372, s7x373, s7x374, s7x375]
    (moreKids b7x161 (moreKids b7x296 (moreKids b7x365 (moreKids b7x366 (moreKids b7x367 (moreKids b7x368 (moreKids b7x369 (moreKids b7x370 (moreKids b7x371 (moreKids b7x372 (moreKids b7x373 (moreKids b7x374 (moreKids b7x375 (noKids 7))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x18 : loses 8 s8x18 :=
  certify 7 s8x18 [s7x47, s7x65, s7x95, s7x124, s7x228, s7x256, s7x376, s7x377, s7x378, s7x379, s7x380, s7x381, s7x382, s7x383, s7x384, s7x385, s7x386, s7x387, s7x388, s7x389, s7x390, s7x391, s7x392, s7x393, s7x394, s7x395, s7x396, s7x397, s7x398, s7x399, s7x400, s7x401, s7x402, s7x403, s7x404, s7x405, s7x406, s7x407, s7x408, s7x409, s7x410, s7x411, s7x412, s7x413, s7x414, s7x415, s7x416, s7x417, s7x418]
    (moreKids b7x47 (moreKids b7x65 (moreKids b7x95 (moreKids b7x124 (moreKids b7x228 (moreKids b7x256 (moreKids b7x376 (moreKids b7x377 (moreKids b7x378 (moreKids b7x379 (moreKids b7x380 (moreKids b7x381 (moreKids b7x382 (moreKids b7x383 (moreKids b7x384 (moreKids b7x385 (moreKids b7x386 (moreKids b7x387 (moreKids b7x388 (moreKids b7x389 (moreKids b7x390 (moreKids b7x391 (moreKids b7x392 (moreKids b7x393 (moreKids b7x394 (moreKids b7x395 (moreKids b7x396 (moreKids b7x397 (moreKids b7x398 (moreKids b7x399 (moreKids b7x400 (moreKids b7x401 (moreKids b7x402 (moreKids b7x403 (moreKids b7x404 (moreKids b7x405 (moreKids b7x406 (moreKids b7x407 (moreKids b7x408 (moreKids b7x409 (moreKids b7x410 (moreKids b7x411 (moreKids b7x412 (moreKids b7x413 (moreKids b7x414 (moreKids b7x415 (moreKids b7x416 (moreKids b7x417 (moreKids b7x418 (noKids 7))))))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x19 : loses 8 s8x19 :=
  certify 7 s8x19 [s7x47, s7x56, s7x65, s7x110, s7x117, s7x124, s7x184, s7x185, s7x240, s7x248, s7x256, s7x308, s7x309, s7x349, s7x356, s7x364, s7x419, s7x420, s7x421, s7x422, s7x423, s7x424, s7x425, s7x426, s7x427, s7x428, s7x429, s7x430, s7x431, s7x432]
    (moreKids b7x47 (moreKids b7x56 (moreKids b7x65 (moreKids b7x110 (moreKids b7x117 (moreKids b7x124 (moreKids b7x184 (moreKids b7x185 (moreKids b7x240 (moreKids b7x248 (moreKids b7x256 (moreKids b7x308 (moreKids b7x309 (moreKids b7x349 (moreKids b7x356 (moreKids b7x364 (moreKids b7x419 (moreKids b7x420 (moreKids b7x421 (moreKids b7x422 (moreKids b7x423 (moreKids b7x424 (moreKids b7x425 (moreKids b7x426 (moreKids b7x427 (moreKids b7x428 (moreKids b7x429 (moreKids b7x430 (moreKids b7x431 (moreKids b7x432 (noKids 7)))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x20 : loses 8 s8x20 :=
  certify 7 s8x20 [s7x65, s7x97, s7x203, s7x230, s7x344, s7x397, s7x414, s7x417, s7x433, s7x434, s7x435, s7x436, s7x437, s7x438, s7x439, s7x440, s7x441, s7x442, s7x443, s7x444, s7x445, s7x446, s7x447, s7x448, s7x449, s7x450, s7x451, s7x452, s7x453, s7x454]
    (moreKids b7x65 (moreKids b7x97 (moreKids b7x203 (moreKids b7x230 (moreKids b7x344 (moreKids b7x397 (moreKids b7x414 (moreKids b7x417 (moreKids b7x433 (moreKids b7x434 (moreKids b7x435 (moreKids b7x436 (moreKids b7x437 (moreKids b7x438 (moreKids b7x439 (moreKids b7x440 (moreKids b7x441 (moreKids b7x442 (moreKids b7x443 (moreKids b7x444 (moreKids b7x445 (moreKids b7x446 (moreKids b7x447 (moreKids b7x448 (moreKids b7x449 (moreKids b7x450 (moreKids b7x451 (moreKids b7x452 (moreKids b7x453 (moreKids b7x454 (noKids 7)))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x21 : loses 8 s8x21 :=
  certify 7 s8x21 [s7x186, s7x310, s7x369, s7x455, s7x456, s7x457, s7x458, s7x459, s7x460]
    (moreKids b7x186 (moreKids b7x310 (moreKids b7x369 (moreKids b7x455 (moreKids b7x456 (moreKids b7x457 (moreKids b7x458 (moreKids b7x459 (moreKids b7x460 (noKids 7))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x22 : loses 8 s8x22 :=
  certify 7 s8x22 [s7x187, s7x311, s7x323, s7x419, s7x461, s7x462, s7x463, s7x464, s7x465, s7x466, s7x467]
    (moreKids b7x187 (moreKids b7x311 (moreKids b7x323 (moreKids b7x419 (moreKids b7x461 (moreKids b7x462 (moreKids b7x463 (moreKids b7x464 (moreKids b7x465 (moreKids b7x466 (moreKids b7x467 (noKids 7))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x23 : loses 8 s8x23 :=
  certify 7 s8x23 [s7x14, s7x131, s7x263, s7x376, s7x468, s7x469, s7x470, s7x471, s7x472, s7x473, s7x474, s7x475, s7x476, s7x477, s7x478, s7x479, s7x480]
    (moreKids b7x14 (moreKids b7x131 (moreKids b7x263 (moreKids b7x376 (moreKids b7x468 (moreKids b7x469 (moreKids b7x470 (moreKids b7x471 (moreKids b7x472 (moreKids b7x473 (moreKids b7x474 (moreKids b7x475 (moreKids b7x476 (moreKids b7x477 (moreKids b7x478 (moreKids b7x479 (moreKids b7x480 (noKids 7))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x24 : loses 8 s8x24 :=
  certify 7 s8x24 [s7x72, s7x132, s7x203, s7x264, s7x377, s7x474, s7x481, s7x482, s7x483, s7x484, s7x485, s7x486]
    (moreKids b7x72 (moreKids b7x132 (moreKids b7x203 (moreKids b7x264 (moreKids b7x377 (moreKids b7x474 (moreKids b7x481 (moreKids b7x482 (moreKids b7x483 (moreKids b7x484 (moreKids b7x485 (moreKids b7x486 (noKids 7)))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x25 : loses 8 s8x25 :=
  certify 7 s8x25 [s7x15, s7x202, s7x265, s7x378, s7x487, s7x488, s7x489, s7x490, s7x491, s7x492, s7x493, s7x494, s7x495, s7x496]
    (moreKids b7x15 (moreKids b7x202 (moreKids b7x265 (moreKids b7x378 (moreKids b7x487 (moreKids b7x488 (moreKids b7x489 (moreKids b7x490 (moreKids b7x491 (moreKids b7x492 (moreKids b7x493 (moreKids b7x494 (moreKids b7x495 (moreKids b7x496 (noKids 7)))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x26 : loses 8 s8x26 :=
  certify 7 s8x26 [s7x134, s7x326, s7x379, s7x497, s7x498, s7x499, s7x500, s7x501, s7x502, s7x503, s7x504]
    (moreKids b7x134 (moreKids b7x326 (moreKids b7x379 (moreKids b7x497 (moreKids b7x498 (moreKids b7x499 (moreKids b7x500 (moreKids b7x501 (moreKids b7x502 (moreKids b7x503 (moreKids b7x504 (noKids 7))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x27 : loses 8 s8x27 :=
  certify 7 s8x27 [s7x135, s7x267, s7x380, s7x505, s7x506, s7x507, s7x508, s7x509, s7x510, s7x511, s7x512]
    (moreKids b7x135 (moreKids b7x267 (moreKids b7x380 (moreKids b7x505 (moreKids b7x506 (moreKids b7x507 (moreKids b7x508 (moreKids b7x509 (moreKids b7x510 (moreKids b7x511 (moreKids b7x512 (noKids 7))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x28 : loses 8 s8x28 :=
  certify 7 s8x28 [s7x16, s7x48, s7x66, s7x76, s7x112, s7x125, s7x136, s7x188, s7x204, s7x241, s7x257, s7x268, s7x312, s7x327, s7x350, s7x370, s7x420, s7x455, s7x461, s7x475, s7x513, s7x514, s7x515, s7x516, s7x517, s7x518, s7x519, s7x520, s7x521, s7x522, s7x523, s7x524, s7x525, s7x526, s7x527, s7x528, s7x529, s7x530, s7x531, s7x532, s7x533, s7x534, s7x535, s7x536, s7x537, s7x538, s7x539, s7x540, s7x541, s7x542, s7x543, s7x544, s7x545, s7x546, s7x547]
    (moreKids b7x16 (moreKids b7x48 (moreKids b7x66 (moreKids b7x76 (moreKids b7x112 (moreKids b7x125 (moreKids b7x136 (moreKids b7x188 (moreKids b7x204 (moreKids b7x241 (moreKids b7x257 (moreKids b7x268 (moreKids b7x312 (moreKids b7x327 (moreKids b7x350 (moreKids b7x370 (moreKids b7x420 (moreKids b7x455 (moreKids b7x461 (moreKids b7x475 (moreKids b7x513 (moreKids b7x514 (moreKids b7x515 (moreKids b7x516 (moreKids b7x517 (moreKids b7x518 (moreKids b7x519 (moreKids b7x520 (moreKids b7x521 (moreKids b7x522 (moreKids b7x523 (moreKids b7x524 (moreKids b7x525 (moreKids b7x526 (moreKids b7x527 (moreKids b7x528 (moreKids b7x529 (moreKids b7x530 (moreKids b7x531 (moreKids b7x532 (moreKids b7x533 (moreKids b7x534 (moreKids b7x535 (moreKids b7x536 (moreKids b7x537 (moreKids b7x538 (moreKids b7x539 (moreKids b7x540 (moreKids b7x541 (moreKids b7x542 (moreKids b7x543 (moreKids b7x544 (moreKids b7x545 (moreKids b7x546 (moreKids b7x547 (noKids 7))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x29 : loses 8 s8x29 :=
  certify 7 s8x29 [s7x16, s7x17, s7x48, s7x57, s7x66, s7x77, s7x137, s7x189, s7x205, s7x269, s7x313, s7x328, s7x381, s7x421, s7x433, s7x475, s7x481, s7x488, s7x498, s7x543, s7x548, s7x549, s7x550, s7x551, s7x552, s7x553, s7x554, s7x555, s7x556, s7x557, s7x558, s7x559, s7x560, s7x561, s7x562, s7x563]
    (moreKids b7x16 (moreKids b7x17 (moreKids b7x48 (moreKids b7x57 (moreKids b7x66 (moreKids b7x77 (moreKids b7x137 (moreKids b7x189 (moreKids b7x205 (moreKids b7x269 (moreKids b7x313 (moreKids b7x328 (moreKids b7x381 (moreKids b7x421 (moreKids b7x433 (moreKids b7x475 (moreKids b7x481 (moreKids b7x488 (moreKids b7x498 (moreKids b7x543 (moreKids b7x548 (moreKids b7x549 (moreKids b7x550 (moreKids b7x551 (moreKids b7x552 (moreKids b7x553 (moreKids b7x554 (moreKids b7x555 (moreKids b7x556 (moreKids b7x557 (moreKids b7x558 (moreKids b7x559 (moreKids b7x560 (moreKids b7x561 (moreKids b7x562 (moreKids b7x563 (noKids 7)))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x30 : loses 8 s8x30 :=
  certify 7 s8x30 [s7x18, s7x66, s7x78, s7x138, s7x190, s7x206, s7x270, s7x314, s7x329, s7x357, s7x422, s7x528, s7x534, s7x535, s7x541, s7x564, s7x565, s7x566, s7x567, s7x568, s7x569, s7x570, s7x571, s7x572, s7x573, s7x574, s7x575, s7x576, s7x577, s7x578, s7x579, s7x580, s7x581, s7x582]
    (moreKids b7x18 (moreKids b7x66 (moreKids b7x78 (moreKids b7x138 (moreKids b7x190 (moreKids b7x206 (moreKids b7x270 (moreKids b7x314 (moreKids b7x329 (moreKids b7x357 (moreKids b7x422 (moreKids b7x528 (moreKids b7x534 (moreKids b7x535 (moreKids b7x541 (moreKids b7x564 (moreKids b7x565 (moreKids b7x566 (moreKids b7x567 (moreKids b7x568 (moreKids b7x569 (moreKids b7x570 (moreKids b7x571 (moreKids b7x572 (moreKids b7x573 (moreKids b7x574 (moreKids b7x575 (moreKids b7x576 (moreKids b7x577 (moreKids b7x578 (moreKids b7x579 (moreKids b7x580 (moreKids b7x581 (moreKids b7x582 (noKids 7)))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x31 : loses 8 s8x31 :=
  certify 7 s8x31 [s7x18, s7x139, s7x203, s7x271, s7x322, s7x382, s7x507, s7x560, s7x583, s7x584, s7x585, s7x586, s7x587]
    (moreKids b7x18 (moreKids b7x139 (moreKids b7x203 (moreKids b7x271 (moreKids b7x322 (moreKids b7x382 (moreKids b7x507 (moreKids b7x560 (moreKids b7x583 (moreKids b7x584 (moreKids b7x585 (moreKids b7x586 (moreKids b7x587 (noKids 7))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x32 : loses 8 s8x32 :=
  certify 7 s8x32 [s7x140, s7x272, s7x434, s7x548, s7x562, s7x588, s7x589, s7x590, s7x591, s7x592, s7x593]
    (moreKids b7x140 (moreKids b7x272 (moreKids b7x434 (moreKids b7x548 (moreKids b7x562 (moreKids b7x588 (moreKids b7x589 (moreKids b7x590 (moreKids b7x591 (moreKids b7x592 (moreKids b7x593 (noKids 7))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x33 : loses 8 s8x33 :=
  certify 7 s8x33 [s7x141, s7x273, s7x384, s7x543, s7x594, s7x595, s7x596, s7x597, s7x598, s7x599, s7x600]
    (moreKids b7x141 (moreKids b7x273 (moreKids b7x384 (moreKids b7x543 (moreKids b7x594 (moreKids b7x595 (moreKids b7x596 (moreKids b7x597 (moreKids b7x598 (moreKids b7x599 (moreKids b7x600 (noKids 7))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x34 : loses 8 s8x34 :=
  certify 7 s8x34 [s7x19, s7x49, s7x67, s7x79, s7x113, s7x126, s7x142, s7x191, s7x207, s7x242, s7x258, s7x315, s7x351, s7x358, s7x371, s7x385, s7x423, s7x435, s7x456, s7x476, s7x508, s7x601, s7x602, s7x603, s7x604, s7x605, s7x606, s7x607, s7x608, s7x609, s7x610, s7x611, s7x612, s7x613, s7x614, s7x615, s7x616, s7x617, s7x618, s7x619, s7x620, s7x621, s7x622, s7x623, s7x624, s7x625, s7x626, s7x627, s7x628, s7x629, s7x630, s7x631, s7x632, s7x633, s7x634]
    (moreKids b7x19 (moreKids b7x49 (moreKids b7x67 (moreKids b7x79 (moreKids b7x113 (moreKids b7x126 (moreKids b7x142 (moreKids b7x191 (moreKids b7x207 (moreKids b7x242 (moreKids b7x258 (moreKids b7x315 (moreKids b7x351 (moreKids b7x358 (moreKids b7x371 (moreKids b7x385 (moreKids b7x423 (moreKids b7x435 (moreKids b7x456 (moreKids b7x476 (moreKids b7x508 (moreKids b7x601 (moreKids b7x602 (moreKids b7x603 (moreKids b7x604 (moreKids b7x605 (moreKids b7x606 (moreKids b7x607 (moreKids b7x608 (moreKids b7x609 (moreKids b7x610 (moreKids b7x611 (moreKids b7x612 (moreKids b7x613 (moreKids b7x614 (moreKids b7x615 (moreKids b7x616 (moreKids b7x617 (moreKids b7x618 (moreKids b7x619 (moreKids b7x620 (moreKids b7x621 (moreKids b7x622 (moreKids b7x623 (moreKids b7x624 (moreKids b7x625 (moreKids b7x626 (moreKids b7x627 (moreKids b7x628 (moreKids b7x629 (moreKids b7x630 (moreKids b7x631 (moreKids b7x632 (moreKids b7x633 (moreKids b7x634 (noKids 7))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x35 : loses 8 s8x35 :=
  certify 7 s8x35 [s7x19, s7x20, s7x49, s7x58, s7x67, s7x80, s7x143, s7x192, s7x208, s7x274, s7x316, s7x330, s7x386, s7x424, s7x436, s7x476, s7x482, s7x489, s7x499, s7x503, s7x508, s7x549, s7x550, s7x583, s7x589, s7x635, s7x636, s7x637, s7x638, s7x639, s7x640, s7x641, s7x642, s7x643, s7x644, s7x645]
    (moreKids b7x19 (moreKids b7x20 (moreKids b7x49 (moreKids b7x58 (moreKids b7x67 (moreKids b7x80 (moreKids b7x143 (moreKids b7x192 (moreKids b7x208 (moreKids b7x274 (moreKids b7x316 (moreKids b7x330 (moreKids b7x386 (moreKids b7x424 (moreKids b7x436 (moreKids b7x476 (moreKids b7x482 (moreKids b7x489 (moreKids b7x499 (moreKids b7x503 (moreKids b7x508 (moreKids b7x549 (moreKids b7x550 (moreKids b7x583 (moreKids b7x589 (moreKids b7x635 (moreKids b7x636 (moreKids b7x637 (moreKids b7x638 (moreKids b7x639 (moreKids b7x640 (moreKids b7x641 (moreKids b7x642 (moreKids b7x643 (moreKids b7x644 (moreKids b7x645 (noKids 7)))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x36 : loses 8 s8x36 :=
  certify 7 s8x36 [s7x21, s7x67, s7x81, s7x144, s7x193, s7x209, s7x317, s7x387, s7x425, s7x437, s7x462, s7x581, s7x620, s7x626, s7x632, s7x633, s7x646, s7x647, s7x648, s7x649, s7x650, s7x651, s7x652, s7x653, s7x654, s7x655, s7x656, s7x657, s7x658, s7x659, s7x660, s7x661, s7x662, s7x663]
    (moreKids b7x21 (moreKids b7x67 (moreKids b7x81 (moreKids b7x144 (moreKids b7x193 (moreKids b7x209 (moreKids b7x317 (moreKids b7x387 (moreKids b7x425 (moreKids b7x437 (moreKids b7x462 (moreKids b7x581 (moreKids b7x620 (moreKids b7x626 (moreKids b7x632 (moreKids b7x633 (moreKids b7x646 (moreKids b7x647 (moreKids b7x648 (moreKids b7x649 (moreKids b7x650 (moreKids b7x651 (moreKids b7x652 (moreKids b7x653 (moreKids b7x654 (moreKids b7x655 (moreKids b7x656 (moreKids b7x657 (moreKids b7x658 (moreKids b7x659 (moreKids b7x660 (moreKids b7x661 (moreKids b7x662 (moreKids b7x663 (noKids 7)))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x37 : loses 8 s8x37 :=
  certify 7 s8x37 [s7x21, s7x145, s7x203, s7x275, s7x388, s7x432, s7x551, s7x596, s7x645, s7x664, s7x665, s7x666, s7x667]
    (moreKids b7x21 (moreKids b7x145 (moreKids b7x203 (moreKids b7x275 (moreKids b7x388 (moreKids b7x432 (moreKids b7x551 (moreKids b7x596 (moreKids b7x645 (moreKids b7x664 (moreKids b7x665 (moreKids b7x666 (moreKids b7x667 (noKids 7))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x38 : loses 8 s8x38 :=
  certify 7 s8x38 [s7x82, s7x146, s7x276, s7x389, s7x514, s7x602, s7x668, s7x669, s7x670, s7x671, s7x672, s7x673, s7x674, s7x675, s7x676, s7x677, s7x678]
    (moreKids b7x82 (moreKids b7x146 (moreKids b7x276 (moreKids b7x389 (moreKids b7x514 (moreKids b7x602 (moreKids b7x668 (moreKids b7x669 (moreKids b7x670 (moreKids b7x671 (moreKids b7x672 (moreKids b7x673 (moreKids b7x674 (moreKids b7x675 (moreKids b7x676 (moreKids b7x677 (moreKids b7x678 (noKids 7))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x39 : loses 8 s8x39 :=
  certify 7 s8x39 [s7x91, s7x210, s7x277, s7x390, s7x515, s7x603, s7x674, s7x679, s7x680, s7x681, s7x682, s7x683, s7x684]
    (moreKids b7x91 (moreKids b7x210 (moreKids b7x277 (moreKids b7x390 (moreKids b7x515 (moreKids b7x603 (moreKids b7x674 (moreKids b7x679 (moreKids b7x680 (moreKids b7x681 (moreKids b7x682 (moreKids b7x683 (moreKids b7x684 (noKids 7))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x40 : loses 8 s8x40 :=
  certify 7 s8x40 [s7x148, s7x278, s7x391, s7x516, s7x604, s7x685, s7x686, s7x687, s7x688, s7x689, s7x690, s7x691]
    (moreKids b7x148 (moreKids b7x278 (moreKids b7x391 (moreKids b7x516 (moreKids b7x604 (moreKids b7x685 (moreKids b7x686 (moreKids b7x687 (moreKids b7x688 (moreKids b7x689 (moreKids b7x690 (moreKids b7x691 (noKids 7)))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x41 : loses 8 s8x41 :=
  certify 7 s8x41 [s7x22, s7x50, s7x59, s7x68, s7x127, s7x211, s7x243, s7x259, s7x359, s7x372, s7x392, s7x426, s7x438, s7x457, s7x463, s7x477, s7x491, s7x509, s7x517, s7x552, s7x564, s7x584, s7x590, s7x597, s7x635, s7x664, s7x675, s7x692, s7x693, s7x694, s7x695, s7x696, s7x697, s7x698, s7x699, s7x700, s7x701, s7x702, s7x703, s7x704, s7x705, s7x706, s7x707, s7x708, s7x709, s7x710, s7x711, s7x712, s7x713, s7x714]
    (moreKids b7x22 (moreKids b7x50 (moreKids b7x59 (moreKids b7x68 (moreKids b7x127 (moreKids b7x211 (moreKids b7x243 (moreKids b7x259 (moreKids b7x359 (moreKids b7x372 (moreKids b7x392 (moreKids b7x426 (moreKids b7x438 (moreKids b7x457 (moreKids b7x463 (moreKids b7x477 (moreKids b7x491 (moreKids b7x509 (moreKids b7x517 (moreKids b7x552 (moreKids b7x564 (moreKids b7x584 (moreKids b7x590 (moreKids b7x597 (moreKids b7x635 (moreKids b7x664 (moreKids b7x675 (moreKids b7x692 (moreKids b7x693 (moreKids b7x694 (moreKids b7x695 (moreKids b7x696 (moreKids b7x697 (moreKids b7x698 (moreKids b7x699 (moreKids b7x700 (moreKids b7x701 (moreKids b7x702 (moreKids b7x703 (moreKids b7x704 (moreKids b7x705 (moreKids b7x706 (moreKids b7x707 (moreKids b7x708 (moreKids b7x709 (moreKids b7x710 (moreKids b7x711 (moreKids b7x712 (moreKids b7x713 (moreKids b7x714 (noKids 7)))))))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x42 : loses 8 s8x42 :=
  certify 7 s8x42 [s7x23, s7x68, s7x83, s7x84, s7x92, s7x114, s7x116, s7x149, s7x194, s7x212, s7x322, s7x393, s7x427, s7x439, s7x477, s7x483, s7x518, s7x553, s7x565, s7x605, s7x636, s7x646, s7x675, s7x679, s7x681, s7x708, s7x715, s7x716, s7x717, s7x718, s7x719, s7x720, s7x721, s7x722, s7x723, s7x724]
    (moreKids b7x23 (moreKids b7x68 (moreKids b7x83 (moreKids b7x84 (moreKids b7x92 (moreKids b7x114 (moreKids b7x116 (moreKids b7x149 (moreKids b7x194 (moreKids b7x212 (moreKids b7x322 (moreKids b7x393 (moreKids b7x427 (moreKids b7x439 (moreKids b7x477 (moreKids b7x483 (moreKids b7x518 (moreKids b7x553 (moreKids b7x565 (moreKids b7x605 (moreKids b7x636 (moreKids b7x646 (moreKids b7x675 (moreKids b7x679 (moreKids b7x681 (moreKids b7x708 (moreKids b7x715 (moreKids b7x716 (moreKids b7x717 (moreKids b7x718 (moreKids b7x719 (moreKids b7x720 (moreKids b7x721 (moreKids b7x722 (moreKids b7x723 (moreKids b7x724 (noKids 7)))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x43 : loses 8 s8x43 :=
  certify 7 s8x43 [s7x24, s7x68, s7x213, s7x259, s7x331, s7x333, s7x352, s7x394, s7x428, s7x440, s7x500, s7x519, s7x554, s7x566, s7x637, s7x702, s7x710, s7x725, s7x726, s7x727, s7x728, s7x729, s7x730, s7x731, s7x732, s7x733, s7x734, s7x735, s7x736, s7x737]
    (moreKids b7x24 (moreKids b7x68 (moreKids b7x213 (moreKids b7x259 (moreKids b7x331 (moreKids b7x333 (moreKids b7x352 (moreKids b7x394 (moreKids b7x428 (moreKids b7x440 (moreKids b7x500 (moreKids b7x519 (moreKids b7x554 (moreKids b7x566 (moreKids b7x637 (moreKids b7x702 (moreKids b7x710 (moreKids b7x725 (moreKids b7x726 (moreKids b7x727 (moreKids b7x728 (moreKids b7x729 (moreKids b7x730 (moreKids b7x731 (moreKids b7x732 (moreKids b7x733 (moreKids b7x734 (moreKids b7x735 (moreKids b7x736 (moreKids b7x737 (noKids 7)))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x44 : loses 8 s8x44 :=
  certify 7 s8x44 [s7x85, s7x94, s7x150, s7x332, s7x395, s7x520, s7x606, s7x688, s7x738, s7x739, s7x740]
    (moreKids b7x85 (moreKids b7x94 (moreKids b7x150 (moreKids b7x332 (moreKids b7x395 (moreKids b7x520 (moreKids b7x606 (moreKids b7x688 (moreKids b7x738 (moreKids b7x739 (moreKids b7x740 (noKids 7))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x45 : loses 8 s8x45 :=
  certify 7 s8x45 [s7x86, s7x151, s7x280, s7x396, s7x567, s7x607, s7x716, s7x741, s7x742, s7x743, s7x744, s7x745, s7x746]
    (moreKids b7x86 (moreKids b7x151 (moreKids b7x280 (moreKids b7x396 (moreKids b7x567 (moreKids b7x607 (moreKids b7x716 (moreKids b7x741 (moreKids b7x742 (moreKids b7x743 (moreKids b7x744 (moreKids b7x745 (moreKids b7x746 (noKids 7))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x46 : loses 8 s8x46 :=
  certify 7 s8x46 [s7x152, s7x281, s7x397, s7x522, s7x608, s7x708, s7x747, s7x748, s7x749, s7x750, s7x751, s7x752]
    (moreKids b7x152 (moreKids b7x281 (moreKids b7x397 (moreKids b7x522 (moreKids b7x608 (moreKids b7x708 (moreKids b7x747 (moreKids b7x748 (moreKids b7x749 (moreKids b7x750 (moreKids b7x751 (moreKids b7x752 (noKids 7)))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x47 : loses 8 s8x47 :=
  certify 7 s8x47 [s7x25, s7x51, s7x60, s7x69, s7x128, s7x214, s7x244, s7x260, s7x282, s7x318, s7x334, s7x353, s7x360, s7x373, s7x464, s7x478, s7x492, s7x501, s7x510, s7x555, s7x585, s7x598, s7x609, s7x638, s7x647, s7x665, s7x676, s7x689, s7x753, s7x754, s7x755, s7x756, s7x757, s7x758, s7x759, s7x760, s7x761, s7x762, s7x763, s7x764, s7x765, s7x766, s7x767, s7x768, s7x769, s7x770, s7x771, s7x772, s7x773, s7x774]
    (moreKids b7x25 (moreKids b7x51 (moreKids b7x60 (moreKids b7x69 (moreKids b7x128 (moreKids b7x214 (moreKids b7x244 (moreKids b7x260 (moreKids b7x282 (moreKids b7x318 (moreKids b7x334 (moreKids b7x353 (moreKids b7x360 (moreKids b7x373 (moreKids b7x464 (moreKids b7x478 (moreKids b7x492 (moreKids b7x501 (moreKids b7x510 (moreKids b7x555 (moreKids b7x585 (moreKids b7x598 (moreKids b7x609 (moreKids b7x638 (moreKids b7x647 (moreKids b7x665 (moreKids b7x676 (moreKids b7x689 (moreKids b7x753 (moreKids b7x754 (moreKids b7x755 (moreKids b7x756 (moreKids b7x757 (moreKids b7x758 (moreKids b7x759 (moreKids b7x760 (moreKids b7x761 (moreKids b7x762 (moreKids b7x763 (moreKids b7x764 (moreKids b7x765 (moreKids b7x766 (moreKids b7x767 (moreKids b7x768 (moreKids b7x769 (moreKids b7x770 (moreKids b7x771 (moreKids b7x772 (moreKids b7x773 (moreKids b7x774 (noKids 7)))))))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x48 : loses 8 s8x48 :=
  certify 7 s8x48 [s7x26, s7x69, s7x87, s7x88, s7x95, s7x115, s7x117, s7x153, s7x195, s7x215, s7x283, s7x319, s7x335, s7x432, s7x478, s7x484, s7x523, s7x556, s7x568, s7x610, s7x639, s7x648, s7x676, s7x680, s7x682, s7x689, s7x717, s7x718, s7x738, s7x741, s7x746, s7x775, s7x776, s7x777, s7x778, s7x779]
    (moreKids b7x26 (moreKids b7x69 (moreKids b7x87 (moreKids b7x88 (moreKids b7x95 (moreKids b7x115 (moreKids b7x117 (moreKids b7x153 (moreKids b7x195 (moreKids b7x215 (moreKids b7x283 (moreKids b7x319 (moreKids b7x335 (moreKids b7x432 (moreKids b7x478 (moreKids b7x484 (moreKids b7x523 (moreKids b7x556 (moreKids b7x568 (moreKids b7x610 (moreKids b7x639 (moreKids b7x648 (moreKids b7x676 (moreKids b7x680 (moreKids b7x682 (moreKids b7x689 (moreKids b7x717 (moreKids b7x718 (moreKids b7x738 (moreKids b7x741 (moreKids b7x746 (moreKids b7x775 (moreKids b7x776 (moreKids b7x777 (moreKids b7x778 (moreKids b7x779 (noKids 7)))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x49 : loses 8 s8x49 :=
  certify 7 s8x49 [s7x27, s7x69, s7x216, s7x284, s7x320, s7x336, s7x373, s7x441, s7x443, s7x458, s7x557, s7x591, s7x611, s7x640, s7x649, s7x736, s7x771, s7x773, s7x780, s7x781, s7x782, s7x783, s7x784, s7x785, s7x786, s7x787, s7x788, s7x789, s7x790, s7x791]
    (moreKids b7x27 (moreKids b7x69 (moreKids b7x216 (moreKids b7x284 (moreKids b7x320 (moreKids b7x336 (moreKids b7x373 (moreKids b7x441 (moreKids b7x443 (moreKids b7x458 (moreKids b7x557 (moreKids b7x591 (moreKids b7x611 (moreKids b7x640 (moreKids b7x649 (moreKids b7x736 (moreKids b7x771 (moreKids b7x773 (moreKids b7x780 (moreKids b7x781 (moreKids b7x782 (moreKids b7x783 (moreKids b7x784 (moreKids b7x785 (moreKids b7x786 (moreKids b7x787 (moreKids b7x788 (moreKids b7x789 (moreKids b7x790 (moreKids b7x791 (noKids 7)))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x50 : loses 8 s8x50 :=
  certify 7 s8x50 [s7x89, s7x97, s7x154, s7x285, s7x442, s7x524, s7x612, s7x719, s7x750, s7x792, s7x793]
    (moreKids b7x89 (moreKids b7x97 (moreKids b7x154 (moreKids b7x285 (moreKids b7x442 (moreKids b7x524 (moreKids b7x612 (moreKids b7x719 (moreKids b7x750 (moreKids b7x792 (moreKids b7x793 (noKids 7))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x51 : loses 8 s8x51 :=
  certify 7 s8x51 [s7x90, s7x155, s7x286, s7x399, s7x525, s7x650, s7x720, s7x723, s7x776, s7x794, s7x795, s7x796, s7x797]
    (moreKids b7x90 (moreKids b7x155 (moreKids b7x286 (moreKids b7x399 (moreKids b7x525 (moreKids b7x650 (moreKids b7x720 (moreKids b7x723 (moreKids b7x776 (moreKids b7x794 (moreKids b7x795 (moreKids b7x796 (moreKids b7x797 (noKids 7))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x52 : loses 8 s8x52 :=
  certify 7 s8x52 [s7x28, s7x98, s7x217, s7x218, s7x225, s7x245, s7x247, s7x400, s7x429, s7x444, s7x493, s7x526, s7x558, s7x569, s7x614, s7x641, s7x651, s7x681, s7x756, s7x777, s7x781, s7x798, s7x799, s7x800, s7x801, s7x802, s7x803, s7x804, s7x805, s7x806, s7x807, s7x808, s7x809, s7x810]
    (moreKids b7x28 (moreKids b7x98 (moreKids b7x217 (moreKids b7x218 (moreKids b7x225 (moreKids b7x245 (moreKids b7x247 (moreKids b7x400 (moreKids b7x429 (moreKids b7x444 (moreKids b7x493 (moreKids b7x526 (moreKids b7x558 (moreKids b7x569 (moreKids b7x614 (moreKids b7x641 (moreKids b7x651 (moreKids b7x681 (moreKids b7x756 (moreKids b7x777 (moreKids b7x781 (moreKids b7x798 (moreKids b7x799 (moreKids b7x800 (moreKids b7x801 (moreKids b7x802 (moreKids b7x803 (moreKids b7x804 (moreKids b7x805 (moreKids b7x806 (moreKids b7x807 (moreKids b7x808 (moreKids b7x809 (moreKids b7x810 (noKids 7)))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x53 : loses 8 s8x53 :=
  certify 7 s8x53 [s7x219, s7x227, s7x337, s7x401, s7x527, s7x615, s7x726, s7x757, s7x811, s7x812, s7x813, s7x814]
    (moreKids b7x219 (moreKids b7x227 (moreKids b7x337 (moreKids b7x401 (moreKids b7x527 (moreKids b7x615 (moreKids b7x726 (moreKids b7x757 (moreKids b7x811 (moreKids b7x812 (moreKids b7x813 (moreKids b7x814 (noKids 7)))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x54 : loses 8 s8x54 :=
  certify 7 s8x54 [s7x159, s7x288, s7x402, s7x528, s7x616, s7x695, s7x758, s7x815, s7x816, s7x817, s7x818, s7x819, s7x820, s7x821, s7x822, s7x823, s7x824]
    (moreKids b7x159 (moreKids b7x288 (moreKids b7x402 (moreKids b7x528 (moreKids b7x616 (moreKids b7x695 (moreKids b7x758 (moreKids b7x815 (moreKids b7x816 (moreKids b7x817 (moreKids b7x818 (moreKids b7x819 (moreKids b7x820 (moreKids b7x821 (moreKids b7x822 (moreKids b7x823 (moreKids b7x824 (noKids 7))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x55 : loses 8 s8x55 :=
  certify 7 s8x55 [s7x220, s7x289, s7x322, s7x403, s7x570, s7x617, s7x696, s7x759, s7x799, s7x821, s7x825, s7x826, s7x827]
    (moreKids b7x220 (moreKids b7x289 (moreKids b7x322 (moreKids b7x403 (moreKids b7x570 (moreKids b7x617 (moreKids b7x696 (moreKids b7x759 (moreKids b7x799 (moreKids b7x821 (moreKids b7x825 (moreKids b7x826 (moreKids b7x827 (noKids 7))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x56 : loses 8 s8x56 :=
  certify 7 s8x56 [s7x29, s7x99, s7x221, s7x222, s7x228, s7x246, s7x248, s7x290, s7x321, s7x338, s7x494, s7x530, s7x559, s7x571, s7x618, s7x642, s7x652, s7x682, s7x698, s7x721, s7x727, s7x800, s7x801, s7x811, s7x827, s7x828, s7x829, s7x830, s7x831, s7x832, s7x833, s7x834, s7x835, s7x836]
    (moreKids b7x29 (moreKids b7x99 (moreKids b7x221 (moreKids b7x222 (moreKids b7x228 (moreKids b7x246 (moreKids b7x248 (moreKids b7x290 (moreKids b7x321 (moreKids b7x338 (moreKids b7x494 (moreKids b7x530 (moreKids b7x559 (moreKids b7x571 (moreKids b7x618 (moreKids b7x642 (moreKids b7x652 (moreKids b7x682 (moreKids b7x698 (moreKids b7x721 (moreKids b7x727 (moreKids b7x800 (moreKids b7x801 (moreKids b7x811 (moreKids b7x827 (moreKids b7x828 (moreKids b7x829 (moreKids b7x830 (moreKids b7x831 (moreKids b7x832 (moreKids b7x833 (moreKids b7x834 (moreKids b7x835 (moreKids b7x836 (noKids 7)))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x57 : loses 8 s8x57 :=
  certify 7 s8x57 [s7x223, s7x230, s7x291, s7x445, s7x531, s7x619, s7x699, s7x782, s7x802, s7x837, s7x838, s7x839]
    (moreKids b7x223 (moreKids b7x230 (moreKids b7x291 (moreKids b7x445 (moreKids b7x531 (moreKids b7x619 (moreKids b7x699 (moreKids b7x782 (moreKids b7x802 (moreKids b7x837 (moreKids b7x838 (moreKids b7x839 (noKids 7)))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x58 : loses 8 s8x58 :=
  certify 7 s8x58 [s7x164, s7x292, s7x405, s7x532, s7x620, s7x700, s7x760, s7x840, s7x841, s7x842, s7x843, s7x844, s7x845, s7x846, s7x847, s7x848, s7x849]
    (moreKids b7x164 (moreKids b7x292 (moreKids b7x405 (moreKids b7x532 (moreKids b7x620 (moreKids b7x700 (moreKids b7x760 (moreKids b7x840 (moreKids b7x841 (moreKids b7x842 (moreKids b7x843 (moreKids b7x844 (moreKids b7x845 (moreKids b7x846 (moreKids b7x847 (moreKids b7x848 (moreKids b7x849 (noKids 7))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x59 : loses 8 s8x59 :=
  certify 7 s8x59 [s7x224, s7x293, s7x406, s7x432, s7x533, s7x653, s7x701, s7x761, s7x809, s7x829, s7x846, s7x850, s7x851]
    (moreKids b7x224 (moreKids b7x293 (moreKids b7x406 (moreKids b7x432 (moreKids b7x533 (moreKids b7x653 (moreKids b7x701 (moreKids b7x761 (moreKids b7x809 (moreKids b7x829 (moreKids b7x846 (moreKids b7x850 (moreKids b7x851 (noKids 7))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x60 : loses 8 s8x60 :=
  certify 7 s8x60 [s7x30, s7x100, s7x166, s7x198, s7x231, s7x407, s7x430, s7x446, s7x534, s7x560, s7x572, s7x622, s7x643, s7x654, s7x742, s7x763, s7x778, s7x783, s7x822, s7x830, s7x852, s7x853, s7x854, s7x855, s7x856, s7x857, s7x858, s7x859, s7x860, s7x861, s7x862, s7x863, s7x864, s7x865, s7x866, s7x867, s7x868, s7x869, s7x870]
    (moreKids b7x30 (moreKids b7x100 (moreKids b7x166 (moreKids b7x198 (moreKids b7x231 (moreKids b7x407 (moreKids b7x430 (moreKids b7x446 (moreKids b7x534 (moreKids b7x560 (moreKids b7x572 (moreKids b7x622 (moreKids b7x643 (moreKids b7x654 (moreKids b7x742 (moreKids b7x763 (moreKids b7x778 (moreKids b7x783 (moreKids b7x822 (moreKids b7x830 (moreKids b7x852 (moreKids b7x853 (moreKids b7x854 (moreKids b7x855 (moreKids b7x856 (moreKids b7x857 (moreKids b7x858 (moreKids b7x859 (moreKids b7x860 (moreKids b7x861 (moreKids b7x862 (moreKids b7x863 (moreKids b7x864 (moreKids b7x865 (moreKids b7x866 (moreKids b7x867 (moreKids b7x868 (moreKids b7x869 (moreKids b7x870 (noKids 7))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x61 : loses 8 s8x61 :=
  certify 7 s8x61 [s7x167, s7x294, s7x408, s7x535, s7x623, s7x702, s7x764, s7x871, s7x872, s7x873, s7x874, s7x875, s7x876, s7x877, s7x878, s7x879]
    (moreKids b7x167 (moreKids b7x294 (moreKids b7x408 (moreKids b7x535 (moreKids b7x623 (moreKids b7x702 (moreKids b7x764 (moreKids b7x871 (moreKids b7x872 (moreKids b7x873 (moreKids b7x874 (moreKids b7x875 (moreKids b7x876 (moreKids b7x877 (moreKids b7x878 (moreKids b7x879 (noKids 7)))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x62 : loses 8 s8x62 :=
  certify 7 s8x62 [s7x168, s7x339, s7x409, s7x573, s7x624, s7x728, s7x765, s7x877, s7x880, s7x881]
    (moreKids b7x168 (moreKids b7x339 (moreKids b7x409 (moreKids b7x573 (moreKids b7x624 (moreKids b7x728 (moreKids b7x765 (moreKids b7x877 (moreKids b7x880 (moreKids b7x881 (noKids 7)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x63 : loses 8 s8x63 :=
  certify 7 s8x63 [s7x169, s7x340, s7x344, s7x447, s7x537, s7x625, s7x729, s7x736, s7x784, s7x882, s7x883]
    (moreKids b7x169 (moreKids b7x340 (moreKids b7x344 (moreKids b7x447 (moreKids b7x537 (moreKids b7x625 (moreKids b7x729 (moreKids b7x736 (moreKids b7x784 (moreKids b7x882 (moreKids b7x883 (noKids 7))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x64 : loses 8 s8x64 :=
  certify 7 s8x64 [s7x170, s7x298, s7x411, s7x538, s7x626, s7x710, s7x766, s7x884, s7x885, s7x886, s7x887, s7x888]
    (moreKids b7x170 (moreKids b7x298 (moreKids b7x411 (moreKids b7x538 (moreKids b7x626 (moreKids b7x710 (moreKids b7x766 (moreKids b7x884 (moreKids b7x885 (moreKids b7x886 (moreKids b7x887 (moreKids b7x888 (noKids 7)))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x65 : loses 8 s8x65 :=
  certify 7 s8x65 [s7x31, s7x52, s7x61, s7x70, s7x101, s7x118, s7x129, s7x232, s7x249, s7x261, s7x362, s7x374, s7x448, s7x459, s7x479, s7x485, s7x495, s7x511, s7x574, s7x586, s7x592, s7x599, s7x677, s7x683, s7x690, s7x744, s7x751, s7x785, s7x792, s7x823, s7x825, s7x831, s7x837, s7x847, s7x878, s7x889, s7x890, s7x891, s7x892, s7x893, s7x894, s7x895, s7x896, s7x897, s7x898, s7x899, s7x900, s7x901]
    (moreKids b7x31 (moreKids b7x52 (moreKids b7x61 (moreKids b7x70 (moreKids b7x101 (moreKids b7x118 (moreKids b7x129 (moreKids b7x232 (moreKids b7x249 (moreKids b7x261 (moreKids b7x362 (moreKids b7x374 (moreKids b7x448 (moreKids b7x459 (moreKids b7x479 (moreKids b7x485 (moreKids b7x495 (moreKids b7x511 (moreKids b7x574 (moreKids b7x586 (moreKids b7x592 (moreKids b7x599 (moreKids b7x677 (moreKids b7x683 (moreKids b7x690 (moreKids b7x744 (moreKids b7x751 (moreKids b7x785 (moreKids b7x792 (moreKids b7x823 (moreKids b7x825 (moreKids b7x831 (moreKids b7x837 (moreKids b7x847 (moreKids b7x878 (moreKids b7x889 (moreKids b7x890 (moreKids b7x891 (moreKids b7x892 (moreKids b7x893 (moreKids b7x894 (moreKids b7x895 (moreKids b7x896 (moreKids b7x897 (moreKids b7x898 (moreKids b7x899 (moreKids b7x900 (moreKids b7x901 (noKids 7)))))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x66 : loses 8 s8x66 :=
  certify 7 s8x66 [s7x32, s7x70, s7x102, s7x233, s7x261, s7x341, s7x342, s7x354, s7x449, s7x502, s7x503, s7x539, s7x561, s7x575, s7x690, s7x730, s7x731, s7x739, s7x786, s7x812, s7x832, s7x878, s7x880, s7x882, s7x902, s7x903, s7x904, s7x905]
    (moreKids b7x32 (moreKids b7x70 (moreKids b7x102 (moreKids b7x233 (moreKids b7x261 (moreKids b7x341 (moreKids b7x342 (moreKids b7x354 (moreKids b7x449 (moreKids b7x502 (moreKids b7x503 (moreKids b7x539 (moreKids b7x561 (moreKids b7x575 (moreKids b7x690 (moreKids b7x730 (moreKids b7x731 (moreKids b7x739 (moreKids b7x786 (moreKids b7x812 (moreKids b7x832 (moreKids b7x878 (moreKids b7x880 (moreKids b7x882 (moreKids b7x902 (moreKids b7x903 (moreKids b7x904 (moreKids b7x905 (noKids 7)))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x67 : loses 8 s8x67 :=
  certify 7 s8x67 [s7x33, s7x70, s7x103, s7x171, s7x199, s7x234, s7x322, s7x323, s7x412, s7x431, s7x450, s7x465, s7x576, s7x599, s7x655, s7x657, s7x666, s7x723, s7x767, s7x779, s7x787, s7x794, s7x809, s7x833, s7x847, s7x850, s7x899, s7x900, s7x906, s7x907, s7x908, s7x909, s7x910, s7x911]
    (moreKids b7x33 (moreKids b7x70 (moreKids b7x103 (moreKids b7x171 (moreKids b7x199 (moreKids b7x234 (moreKids b7x322 (moreKids b7x323 (moreKids b7x412 (moreKids b7x431 (moreKids b7x450 (moreKids b7x465 (moreKids b7x576 (moreKids b7x599 (moreKids b7x655 (moreKids b7x657 (moreKids b7x666 (moreKids b7x723 (moreKids b7x767 (moreKids b7x779 (moreKids b7x787 (moreKids b7x794 (moreKids b7x809 (moreKids b7x833 (moreKids b7x847 (moreKids b7x850 (moreKids b7x899 (moreKids b7x900 (moreKids b7x906 (moreKids b7x907 (moreKids b7x908 (moreKids b7x909 (moreKids b7x910 (moreKids b7x911 (noKids 7)))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x68 : loses 8 s8x68 :=
  certify 7 s8x68 [s7x172, s7x343, s7x413, s7x432, s7x540, s7x656, s7x732, s7x768, s7x887, s7x905, s7x912]
    (moreKids b7x172 (moreKids b7x343 (moreKids b7x413 (moreKids b7x432 (moreKids b7x540 (moreKids b7x656 (moreKids b7x732 (moreKids b7x768 (moreKids b7x887 (moreKids b7x905 (moreKids b7x912 (noKids 7))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x69 : loses 8 s8x69 :=
  certify 7 s8x69 [s7x173, s7x300, s7x414, s7x541, s7x628, s7x704, s7x771, s7x893, s7x913, s7x914, s7x915, s7x916]
    (moreKids b7x173 (moreKids b7x300 (moreKids b7x414 (moreKids b7x541 (moreKids b7x628 (moreKids b7x704 (moreKids b7x771 (moreKids b7x893 (moreKids b7x913 (moreKids b7x914 (moreKids b7x915 (moreKids b7x916 (noKids 7)))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x70 : loses 8 s8x70 :=
  certify 7 s8x70 [s7x34, s7x53, s7x62, s7x71, s7x104, s7x119, s7x130, s7x235, s7x250, s7x262, s7x345, s7x355, s7x375, s7x466, s7x480, s7x486, s7x496, s7x504, s7x512, s7x600, s7x658, s7x667, s7x678, s7x684, s7x691, s7x733, s7x740, s7x752, s7x795, s7x806, s7x814, s7x824, s7x848, s7x851, s7x866, s7x879, s7x888, s7x894, s7x902, s7x906, s7x912, s7x917, s7x918, s7x919, s7x920, s7x921, s7x922, s7x923]
    (moreKids b7x34 (moreKids b7x53 (moreKids b7x62 (moreKids b7x71 (moreKids b7x104 (moreKids b7x119 (moreKids b7x130 (moreKids b7x235 (moreKids b7x250 (moreKids b7x262 (moreKids b7x345 (moreKids b7x355 (moreKids b7x375 (moreKids b7x466 (moreKids b7x480 (moreKids b7x486 (moreKids b7x496 (moreKids b7x504 (moreKids b7x512 (moreKids b7x600 (moreKids b7x658 (moreKids b7x667 (moreKids b7x678 (moreKids b7x684 (moreKids b7x691 (moreKids b7x733 (moreKids b7x740 (moreKids b7x752 (moreKids b7x795 (moreKids b7x806 (moreKids b7x814 (moreKids b7x824 (moreKids b7x848 (moreKids b7x851 (moreKids b7x866 (moreKids b7x879 (moreKids b7x888 (moreKids b7x894 (moreKids b7x902 (moreKids b7x906 (moreKids b7x912 (moreKids b7x917 (moreKids b7x918 (moreKids b7x919 (moreKids b7x920 (moreKids b7x921 (moreKids b7x922 (moreKids b7x923 (noKids 7)))))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x71 : loses 8 s8x71 :=
  certify 7 s8x71 [s7x35, s7x71, s7x105, s7x174, s7x200, s7x236, s7x301, s7x324, s7x346, s7x363, s7x364, s7x432, s7x512, s7x577, s7x578, s7x587, s7x659, s7x705, s7x722, s7x734, s7x745, s7x746, s7x807, s7x824, s7x826, s7x827, s7x866, s7x867, s7x879, s7x881, s7x895, s7x903, s7x907, s7x924]
    (moreKids b7x35 (moreKids b7x71 (moreKids b7x105 (moreKids b7x174 (moreKids b7x200 (moreKids b7x236 (moreKids b7x301 (moreKids b7x324 (moreKids b7x346 (moreKids b7x363 (moreKids b7x364 (moreKids b7x432 (moreKids b7x512 (moreKids b7x577 (moreKids b7x578 (moreKids b7x587 (moreKids b7x659 (moreKids b7x705 (moreKids b7x722 (moreKids b7x734 (moreKids b7x745 (moreKids b7x746 (moreKids b7x807 (moreKids b7x824 (moreKids b7x826 (moreKids b7x827 (moreKids b7x866 (moreKids b7x867 (moreKids b7x879 (moreKids b7x881 (moreKids b7x895 (moreKids b7x903 (moreKids b7x907 (moreKids b7x924 (noKids 7)))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x72 : loses 8 s8x72 :=
  certify 7 s8x72 [s7x36, s7x71, s7x106, s7x237, s7x347, s7x375, s7x451, s7x453, s7x460, s7x562, s7x593, s7x629, s7x644, s7x660, s7x735, s7x752, s7x788, s7x790, s7x793, s7x808, s7x838, s7x868, s7x883, s7x896, s7x904, s7x908, s7x922, s7x925]
    (moreKids b7x36 (moreKids b7x71 (moreKids b7x106 (moreKids b7x237 (moreKids b7x347 (moreKids b7x375 (moreKids b7x451 (moreKids b7x453 (moreKids b7x460 (moreKids b7x562 (moreKids b7x593 (moreKids b7x629 (moreKids b7x644 (moreKids b7x660 (moreKids b7x735 (moreKids b7x752 (moreKids b7x788 (moreKids b7x790 (moreKids b7x793 (moreKids b7x808 (moreKids b7x838 (moreKids b7x868 (moreKids b7x883 (moreKids b7x896 (moreKids b7x904 (moreKids b7x908 (moreKids b7x922 (moreKids b7x925 (noKids 7)))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x73 : loses 8 s8x73 :=
  certify 7 s8x73 [s7x175, s7x302, s7x322, s7x452, s7x579, s7x630, s7x706, s7x789, s7x868, s7x897, s7x916]
    (moreKids b7x175 (moreKids b7x302 (moreKids b7x322 (moreKids b7x452 (moreKids b7x579 (moreKids b7x630 (moreKids b7x706 (moreKids b7x789 (moreKids b7x868 (moreKids b7x897 (moreKids b7x916 (noKids 7))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x74 : loses 8 s8x74 :=
  certify 7 s8x74 [s7x176, s7x303, s7x416, s7x580, s7x581, s7x661, s7x707, s7x770, s7x869, s7x909, s7x924, s7x926, s7x927, s7x928]
    (moreKids b7x176 (moreKids b7x303 (moreKids b7x416 (moreKids b7x580 (moreKids b7x581 (moreKids b7x661 (moreKids b7x707 (moreKids b7x770 (moreKids b7x869 (moreKids b7x909 (moreKids b7x924 (moreKids b7x926 (moreKids b7x927 (moreKids b7x928 (noKids 7)))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x75 : loses 8 s8x75 :=
  certify 7 s8x75 [s7x37, s7x107, s7x177, s7x201, s7x238, s7x304, s7x325, s7x348, s7x545, s7x563, s7x582, s7x632, s7x645, s7x662, s7x712, s7x724, s7x737, s7x796, s7x810, s7x849, s7x870, s7x899, s7x905, s7x910, s7x927, s7x929, s7x930, s7x931, s7x932, s7x933, s7x934, s7x935, s7x936, s7x937, s7x938, s7x939, s7x940, s7x941, s7x942]
    (moreKids b7x37 (moreKids b7x107 (moreKids b7x177 (moreKids b7x201 (moreKids b7x238 (moreKids b7x304 (moreKids b7x325 (moreKids b7x348 (moreKids b7x545 (moreKids b7x563 (moreKids b7x582 (moreKids b7x632 (moreKids b7x645 (moreKids b7x662 (moreKids b7x712 (moreKids b7x724 (moreKids b7x737 (moreKids b7x796 (moreKids b7x810 (moreKids b7x849 (moreKids b7x870 (moreKids b7x899 (moreKids b7x905 (moreKids b7x910 (moreKids b7x927 (moreKids b7x929 (moreKids b7x930 (moreKids b7x931 (moreKids b7x932 (moreKids b7x933 (moreKids b7x934 (moreKids b7x935 (moreKids b7x936 (moreKids b7x937 (moreKids b7x938 (moreKids b7x939 (moreKids b7x940 (moreKids b7x941 (moreKids b7x942 (noKids 7))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x76 : loses 8 s8x76 :=
  certify 7 s8x76 [s7x178, s7x305, s7x417, s7x546, s7x633, s7x713, s7x773, s7x900, s7x922, s7x943, s7x944, s7x945, s7x946, s7x947, s7x948, s7x949]
    (moreKids b7x178 (moreKids b7x305 (moreKids b7x417 (moreKids b7x546 (moreKids b7x633 (moreKids b7x713 (moreKids b7x773 (moreKids b7x900 (moreKids b7x922 (moreKids b7x943 (moreKids b7x944 (moreKids b7x945 (moreKids b7x946 (moreKids b7x947 (moreKids b7x948 (moreKids b7x949 (noKids 7)))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x77 : loses 8 s8x77 :=
  certify 7 s8x77 [s7x179, s7x306, s7x454, s7x547, s7x663, s7x714, s7x791, s7x911, s7x925, s7x949]
    (moreKids b7x179 (moreKids b7x306 (moreKids b7x454 (moreKids b7x547 (moreKids b7x663 (moreKids b7x714 (moreKids b7x791 (moreKids b7x911 (moreKids b7x925 (moreKids b7x949 (noKids 7)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9x0 : loses 9 s9x0 :=
  certify 8 s9x0 [s8x0, s8x1, s8x2, s8x3, s8x4, s8x5, s8x6, s8x7, s8x8, s8x9, s8x10, s8x11, s8x12, s8x13, s8x14, s8x15, s8x16, s8x17, s8x18, s8x19, s8x20, s8x21, s8x22, s8x23, s8x24, s8x25, s8x26, s8x27, s8x28, s8x29, s8x30, s8x31, s8x32, s8x33, s8x34, s8x35, s8x36, s8x37, s8x38, s8x39, s8x40, s8x41, s8x42, s8x43, s8x44, s8x45, s8x46, s8x47, s8x48, s8x49, s8x50, s8x51, s8x52, s8x53, s8x54, s8x55, s8x56, s8x57, s8x58, s8x59, s8x60, s8x61, s8x62, s8x63, s8x64, s8x65, s8x66, s8x67, s8x68, s8x69, s8x70, s8x71, s8x72, s8x73, s8x74, s8x75, s8x76, s8x77]
    (moreKids b8x0 (moreKids b8x1 (moreKids b8x2 (moreKids b8x3 (moreKids b8x4 (moreKids b8x5 (moreKids b8x6 (moreKids b8x7 (moreKids b8x8 (moreKids b8x9 (moreKids b8x10 (moreKids b8x11 (moreKids b8x12 (moreKids b8x13 (moreKids b8x14 (moreKids b8x15 (moreKids b8x16 (moreKids b8x17 (moreKids b8x18 (moreKids b8x19 (moreKids b8x20 (moreKids b8x21 (moreKids b8x22 (moreKids b8x23 (moreKids b8x24 (moreKids b8x25 (moreKids b8x26 (moreKids b8x27 (moreKids b8x28 (moreKids b8x29 (moreKids b8x30 (moreKids b8x31 (moreKids b8x32 (moreKids b8x33 (moreKids b8x34 (moreKids b8x35 (moreKids b8x36 (moreKids b8x37 (moreKids b8x38 (moreKids b8x39 (moreKids b8x40 (moreKids b8x41 (moreKids b8x42 (moreKids b8x43 (moreKids b8x44 (moreKids b8x45 (moreKids b8x46 (moreKids b8x47 (moreKids b8x48 (moreKids b8x49 (moreKids b8x50 (moreKids b8x51 (moreKids b8x52 (moreKids b8x53 (moreKids b8x54 (moreKids b8x55 (moreKids b8x56 (moreKids b8x57 (moreKids b8x58 (moreKids b8x59 (moreKids b8x60 (moreKids b8x61 (moreKids b8x62 (moreKids b8x63 (moreKids b8x64 (moreKids b8x65 (moreKids b8x66 (moreKids b8x67 (moreKids b8x68 (moreKids b8x69 (moreKids b8x70 (moreKids b8x71 (moreKids b8x72 (moreKids b8x73 (moreKids b8x74 (moreKids b8x75 (moreKids b8x76 (moreKids b8x77 (noKids 8)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Size4732

namespace Size4732
theorem lower : ¬(∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
    C.size ≤ 9 ∧ PEqualNP.Represents.Represents (fun (u : Fin 4) (v : Fin 4) => (4732 : ℕ).testBit (4*u.val+v.val)) C) :=
  initialLoss [s9x0]
    (moreKids b9x0 (noKids 9))
    (by decide +kernel)


end Size4732

namespace PromisePin
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev Ref := Option Nat

def rd (x : List Bool) : Ref → Bool
  | none => false
  | some i => x.getD i false

def args (a : List Ref) (g : Gate) : List Ref := g.inputs.map (fun i => a.getD i none)

def legal (g : Gate) := g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

def drop : GateOp → List Ref → Option Ref
  | .and, [none] => some none
  | .and, [none, _] => some none
  | .and, [_, none] => some none
  | .or, [none] => some none
  | .or, [none, x] => some x
  | .or, [x, none] => some x
  | _, _ => none

def wired (g : Gate) (as : List Ref) (lim : Nat) : Gate :=
  ⟨g.op, as.map (fun x => x.getD lim)⟩

def plan (lim : Nat) (a : List Ref) : List Gate → List Gate × List Ref
  | [] => ([], a)
  | g :: gs =>
    let as := args a g
    match drop g.op as with
    | some z => plan lim (a ++ [z]) gs
    | none =>
      let res := plan (lim + 1) (a ++ [some lim]) gs
      (wired g as lim :: res.1, res.2)

def step (x : List Bool) (g : Gate) : List Bool :=
  x ++ [g.op.eval (g.inputs.map (fun i => x.getD i false))]

def valid (a : List Ref) (lim : Nat) := ∀ i, some i ∈ a → i < lim

private theorem arg_sem (x : List Bool) (a : List Ref) (g : Gate) :
    g.inputs.map (fun i => (a.map (rd x)).getD i false) = (args a g).map (rd x) := by
  simp only [args,List.map_map]
  apply List.map_congr_left
  intro i _
  by_cases h : i<a.length
  · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,h]
  · have hh : a.length ≤ i := by omega
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none,hh,rd]

private theorem drop_sem (x : List Bool) (op : GateOp) (as : List Ref) (z : Ref)
    (h : drop op as = some z) : op.eval (as.map (rd x)) = rd x z := by
  revert h
  fun_cases drop op as <;> simp_all [GateOp.eval,rd] <;> rintro rfl <;> simp

private theorem drop_mem (op : GateOp) (as : List Ref) (i : Nat)
    (h : drop op as = some (some i)) : some i ∈ as := by
  revert h
  fun_cases drop op as <;> simp_all

private theorem getRef_mem {a : List Ref} {j i : Nat} (h : a.getD j none=some i) : some i ∈ a := by
  by_cases hj : j<a.length
  · have hz : a[j]=some i := by simpa [List.getD_eq_getElem?_getD,hj] using h
    exact hz ▸ List.getElem_mem hj
  · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : a.length ≤ j)] at h

private theorem args_valid (a : List Ref) (g : Gate) (lim : Nat)
    (h : valid a lim) : valid (args a g) lim := by
  intro i hi
  obtain ⟨j,_,he⟩ := List.mem_map.mp hi
  exact h i (getRef_mem he)

private theorem wired_sem (x : List Bool) (op : GateOp) (as : List Ref) :
    op.eval ((as.map (fun a => a.getD x.length)).map (fun i => x.getD i false)) =
    op.eval (as.map (rd x)) := by
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro a _
  cases a <;> simp [rd,List.getD_eq_getElem?_getD]

private theorem prefix_rd (x : List Bool) (a : List Ref) (v : Bool) (h : valid a x.length) :
    a.map (rd (x++[v])) = a.map (rd x) := by
  apply List.map_congr_left
  intro k hk
  cases k with
  | none => rfl
  | some i => exact List.getD_append _ _ _ _ (h i hk)

theorem plan_sound (gs : List Gate) (a : List Ref) (x : List Bool) (validity : valid a x.length) :
    gs.foldl step (a.map (rd x)) =
      (plan x.length a gs).2.map (rd ((plan x.length a gs).1.foldl step x)) := by
  induction gs generalizing a x with
  | nil => rfl
  | cons g gs ih =>
    let v := g.op.eval ((args a g).map (rd x))
    have eq : step (a.map (rd x)) g = a.map (rd x) ++ [v] := by simp only [step,v,arg_sem]
    cases hd : drop g.op (args a g) with
    | some z =>
      have vz := drop_sem x _ _ _ hd
      have va : valid (a++[z]) x.length := by
        intro i hi
        rcases List.mem_append.mp hi with ha | hz
        · exact validity _ ha
        · have he : some i = z := by simpa using hz
          subst z
          exact args_valid a g _ validity _ (drop_mem _ _ _ hd)
      simpa only [List.foldl_cons,eq,plan,hd,List.map_append,List.map_cons,List.map_nil,← vz] using ih (a++[z]) x va
    | none =>
      let y := x ++ [v]
      have hy : y.length = x.length+1 := by simp [y]
      have gate : step x (wired g (args a g) x.length) = y := by
        unfold step wired
        simp only [wired_sem]
        rfl
      have mapped : (a++[some x.length]).map (rd y) = a.map (rd x)++[v] := by
        simp [y,prefix_rd x a v validity,rd,List.getD_eq_getElem?_getD]
      have va : valid (a++[some x.length]) y.length := by
        intro i hi
        rcases List.mem_append.mp hi with ha | haz
        · have hi := validity _ ha
          omega
        · have hi : i=x.length := by simpa using haz
          omega
      have next := ih (a++[some x.length]) y va
      rw [mapped,hy] at next
      simpa only [List.foldl_cons,eq,plan,hd,gate] using next


theorem plan_size (gs : List Gate) (a : List Ref) (lim : Nat) :
    (plan lim a gs).1.length ≤ gs.length := by
  induction gs generalizing a lim with
  | nil => exact Nat.le_refl _
  | cons g gs ih =>
    cases hd : drop g.op (args a g) with
    | some z => simpa only [plan,hd,List.length_cons] using (ih (a++[z]) lim).trans (Nat.le_succ _)
    | none => simpa only [plan,hd,List.length_cons] using Nat.succ_le_succ (ih (a++[some lim]) (lim+1))

theorem plan_legal (gs : List Gate) (a : List Ref) (lim : Nat)
    (ok : ∀ g ∈ gs, legal g) : ∀ g ∈ (plan lim a gs).1, legal g := by
  induction gs generalizing a lim with
  | nil => simp [plan]
  | cons g gs ih =>
    have tail : ∀ k∈gs, legal k := fun k hk => ok k (List.mem_cons_of_mem _ hk)
    cases hd : drop g.op (args a g) with
    | some z => simpa only [plan,hd] using ih (a++[z]) lim tail
    | none =>
      simp only [plan,hd,List.mem_cons]
      intro k hk
      rcases hk with rfl | h
      · simpa [legal,wired,args] using ok g (by simp)
      · exact ih _ _ tail k h

private theorem must_drop {op : GateOp} {as : List Ref} (hop : op=.and ∨ op=.or)
    (sz : as.length≤2) (hz : none ∈ as) : ∃ z, drop op as=some z := by
  cases as with
  | nil => simp at hz
  | cons a t =>
    cases t with
    | nil => cases a <;> rcases hop with rfl|rfl <;> simp_all [drop]
    | cons b t =>
      cases t with
      | nil => cases a <;> cases b <;> rcases hop with rfl|rfl <;> simp_all [drop]
      | cons c t => simp at sz

theorem plan_strict (gs : List Gate) (a : List Ref) (lim p : Nat)
    (validp : p < a.length) (pinned : a.getD p none=none)
    (ok : ∀ g∈gs, legal g) (used : ∃ g∈gs, p∈g.inputs) :
    (plan lim a gs).1.length < gs.length := by
  induction gs generalizing lim a with
  | nil => simp at used
  | cons g gs ih =>
    have tail : ∀ k∈gs, legal k := fun k hk => ok k (List.mem_cons_of_mem _ hk)
    by_cases hp : p∈g.inputs
    · have hz : none ∈ args a g := List.mem_map.mpr ⟨p,hp,pinned⟩
      obtain ⟨hop,sz⟩ := ok g (by simp)
      obtain ⟨z, hd⟩ := must_drop (by simpa using hop) (by simpa [args] using sz) hz
      simpa only [plan,hd,List.length_cons] using Nat.lt_succ_of_le (plan_size gs (a++[z]) lim)
    · obtain ⟨k,hk,hit⟩ := used
      have htt : ∃ u∈gs, p∈u.inputs := ⟨k,(List.mem_cons.mp hk).resolve_left (by rintro rfl; exact hp hit),hit⟩
      have go (z : Ref) (l : Nat) : (plan l (a++[z]) gs).1.length < gs.length := by
        apply ih _ _ (by simp; omega) _ tail htt
        exact (List.getD_append _ _ _ _ validp).trans pinned
      cases hd : drop g.op (args a g) with
      | none => simpa only [plan,hd,List.length_cons] using Nat.succ_lt_succ (go _ (lim+1))
      | some z => simpa only [plan,hd,List.length_cons] using (go z lim).trans_le (Nat.le_succ _)


private theorem lookup_map (x : List Bool) (a : List Ref) (i : Nat) :
    (a.map (rd x)).getD i false = rd x (a.getD i none) := by
  simpa [args] using arg_sem x a ⟨.or,[i]⟩

private theorem wire_count (gs : List Gate) (x : List Bool) :
    (gs.foldl step x).length = x.length+gs.length := by
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih => simp [ih,step]; omega

def specialize (lim : Nat) (a : List Ref) (C : Circuit) : Circuit :=
  let w := plan lim a C.gates
  ⟨w.1,(w.2.getD C.output none).getD (lim+w.1.length)⟩

theorem specialize_eval (C : Circuit) (a : List Ref) (x : List Bool) (v : valid a x.length) :
    (specialize x.length a C).eval x = C.eval (a.map (rd x)) := by
  let z := plan x.length a C.gates
  let y := z.1.foldl step x
  change y.getD ((z.2.getD C.output none).getD (x.length+z.1.length)) false =
    (C.gates.foldl step (a.map (rd x))).getD C.output false
  rw [plan_sound C.gates a x v]
  change _ = (z.2.map (rd y)).getD C.output false
  rw [lookup_map]
  cases he : z.2.getD C.output none with
  | none =>
    have hy : y.length = x.length+z.1.length := wire_count _ _
    simp [rd,←hy,List.getD_eq_getElem?_getD]
  | some i => rfl

theorem specialize_mono (C : Circuit) (a : List Ref) (n : Nat) (h : Monotone2 C) :
    Monotone2 (specialize n a C) := plan_legal C.gates a n h

theorem specialize_smaller (C : Circuit) (a : List Ref) (n p : Nat) (h : Monotone2 C)
    (hp : p<a.length) (pin : a.getD p none = none) (used : ∃ g∈C.gates,p∈g.inputs) :
    (specialize n a C).size < C.size := plan_strict _ _ _ p hp pin h used

def leOff (p : Nat) (x y : List Bool) : Prop :=
  x.length=y.length ∧ ∀ i, i≠p → x.getD i false=true → y.getD i false=true

private theorem gate_order (op : GateOp) (w : List Nat) (f h : Nat → Bool)
    (ok : op=.and ∨ op=.or) (asc : ∀ i∈w, f i=true → h i=true) :
    op.eval (w.map f) = true → op.eval (w.map h) = true := by
  rcases ok with rfl|rfl
  · simp [GateOp.eval,List.all_eq_true]
    exact fun hf i hi => asc i hi (hf i hi)
  · simp [GateOp.eval,List.any_eq_true]
    intro i hi hf
    exact ⟨i,hi,asc i hi hf⟩

private theorem step_order {p} {x y : List Bool} (ord : leOff p x y) (g : Gate)
    (ok : legal g) (unread : p∉g.inputs) : leOff p (step x g) (step y g) := by
  obtain ⟨hl,ho⟩ := ord
  constructor
  · simp [step,hl]
  · intro i hi
    by_cases lt : i<x.length
    · simpa only [step,List.getD_append _ _ _ _ lt,List.getD_append _ _ _ _ (hl ▸ lt)] using ho i hi
    · have hx : x.length ≤ i := by omega
      have hy : y.length ≤ i := by omega
      simp only [step,List.getD_append_right _ _ _ _ hx,List.getD_append_right _ _ _ _ hy,hl]
      cases h : i-y.length with
      | zero =>
        apply gate_order _ _ _ _ (by simpa using ok.1)
        intro j hj
        exact ho j (by rintro rfl; exact unread hj)
      | succ k => simp [List.getD_eq_getElem?_getD]

theorem unread_order (C : Circuit) (p : Nat) (x y : List Bool) (h : Monotone2 C)
    (ord : leOff p x y) (unread : ∀g∈C.gates,p∉g.inputs) (out : C.output ≠ p) :
    C.eval x=true → C.eval y=true := by
  have go (gs : List Gate) (hx : ∀g∈gs, legal g) (hu : ∀g∈gs,p∉g.inputs) :
      ∀ a b, leOff p a b → leOff p (gs.foldl step a) (gs.foldl step b) := by
    induction gs with
    | nil => exact fun _ _ hh => hh
    | cons g gs ih =>
      intro a b hh
      exact ih (fun k hk => hx k (by simp [hk])) (fun k hk => hu k (by simp [hk])) _ _
        (step_order hh g (hx g (by simp)) (hu g (by simp)))
  exact (go _ h unread x y ord).2 C.output out


private theorem original_wire (gs : List Gate) (x : List Bool) (p : Nat) (hp : p<x.length) :
    (gs.foldl step x).getD p false = x.getD p false := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons,ih _ (by simp [step]; omega)]
    exact List.getD_append _ _ _ _ hp

theorem needed (C : Circuit) (p : Nat) (x y z : List Bool) (h : Monotone2 C)
    (ord : leOff p x y) (yes : C.eval x=true) (no : C.eval y=false)
    (hz : p<z.length) (diff : C.eval z ≠ z.getD p false) : ∃ g∈C.gates, p∈g.inputs := by
  by_contra! none
  have hout : C.output ≠ p := by
    intro eq
    apply diff
    change (C.gates.foldl step z).getD C.output false = z.getD p false
    rw [eq,original_wire _ _ _ hz]
  have hh := unread_order C p x y h ord none hout yes
  simp [no] at hh

def ordB (p : Nat) (x y : List Bool) : Bool :=
  x.length==y.length && (List.range x.length).all (fun i => (i==p) || !(x.getD i false) || y.getD i false)

theorem ord_of {p x y} (h : ordB p x y = true) : leOff p x y := by
  simp only [ordB,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨hlen,hall⟩ := h
  refine ⟨hlen,?_⟩
  intro i hne yes
  by_cases hi : i<x.length
  · have hu := List.all_eq_true.mp hall i (List.mem_range.mpr hi)
    have on : x[i]?.getD false = true := by simpa [List.getD_eq_getElem?_getD] using yes
    simpa [hne,on,List.getD_eq_getElem?_getD] using hu
  · have hn : x.length ≤ i := Nat.le_of_not_gt hi
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none hn] at yes

def validB (a : List Ref) (n : Nat) : Bool :=
  a.all (fun o => match o with | none => true | some i => decide (i<n))

theorem valid_of {a n} (h : validB a n=true) : valid a n := by
  intro i hi
  simpa using List.all_eq_true.mp h (some i) hi

open PEqualNP.Represents

theorem pin_transfer {n m r c : Nat} (A : Fin n → Fin m → Bool) (B : Fin r → Fin c → Bool)
    (a : List Ref) (p k : Nat) (hp : p<a.length) (pin : a.getD p none=none)
    (validity : validB a (r+c)=true)
    (keep : ∀ i j, ∃ u v, a.map (rd (oneEach i j)) = oneEach u v ∧ A u v = B i j)
    (w : ∃ u v i j, ordB p (oneEach u v) (oneEach i j)=true ∧ A u v=true ∧ A i j=false)
    (diff : ∃ u v, p < (oneEach u v).length ∧ A u v ≠ (oneEach u v).getD p false) :
    RepSizeAtMost A (k+1) → RepSizeAtMost B k := by
  rintro ⟨C, hm, hs, hr⟩
  obtain ⟨u,v,i,j,asc,yes,no⟩ := w
  obtain ⟨z,t,hl,hd⟩ := diff
  have use := needed C p _ _ _ hm (ord_of asc) ((hr u v).trans yes) ((hr i j).trans no) hl (by simpa only [hr z t] using hd)
  have small := specialize_smaller C a (r+c) p hm hp pin use
  refine ⟨specialize (r+c) a C, specialize_mono C a _ hm, by omega,?_⟩
  intro i j
  obtain ⟨u,v,embedding,agree⟩ := keep i j
  have len : (oneEach i j).length=r+c := by simp [oneEach]
  have sv : valid a (oneEach i j).length := len ▸ valid_of validity
  have hev := specialize_eval C a (oneEach i j) sv
  simpa only [len,embedding,hr u v,agree] using hev

end PromisePin

open PEqualNP.Represents PromisePin

def graph35324 (u : Fin 4) (v : Fin 5) := (35324 : Nat).testBit (5 * u.val + v.val)

def graph4732 (u : Fin 4) (v : Fin 4) := (4732 : Nat).testBit (4 * u.val + v.val)

theorem pin35324 : RepSizeAtMost graph35324 10 → RepSizeAtMost graph4732 9 :=
  pin_transfer graph35324 graph4732 [some 0, some 1, some 2, some 3, some 4, some 5, none, some 6, some 7] 6 9
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end PEqualNP.Outside.L_meta_100273

theorem PEqualNP.Outside.L_meta_100273 : (¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 5) => (35324 : ℕ).testBit (5 * u.val + v.val)) 10)) :=
  fun h => PEqualNP.Outside.L_meta_100273.Size4732.lower (PEqualNP.Outside.L_meta_100273.pin35324 h)
