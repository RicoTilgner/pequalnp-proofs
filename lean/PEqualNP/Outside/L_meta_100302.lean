import Mathlib.Data.List.GetD
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_100302.Minor.Checked60769

def unpack (packed width index : Nat) : Nat :=
  (packed >>> (width * index)) &&& ((1 <<< width) - 1)

def treeBlock (start count : Nat) (check : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ next i => check i && next (i + 1)) count) start

theorem treeBlock_at {start count i : Nat} {check : Nat → Bool}
    (h : treeBlock start count check = true) (lo : start ≤ i) (hi : i < start + count) :
    check i = true := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    change (check start && treeBlock (start + 1) count check) = true at h
    rcases Bool.and_eq_true_iff.mp h with ⟨here, rest⟩
    by_cases eq : i = start
    · simpa [eq] using here
    · exact ih rest (by omega) (by omega)

theorem treeBlock_merge {start left right : Nat} {check : Nat → Bool}
    (a : treeBlock start left check = true)
    (b : treeBlock (start + left) right check = true) :
    treeBlock start (left + right) check = true := by
  induction left generalizing start with
  | zero => simpa using b
  | succ left ih =>
    rw [Nat.succ_add]
    change (check start && treeBlock (start + 1) (left + right) check) = true
    change (check start && treeBlock (start + 1) left check) = true at a
    rcases Bool.and_eq_true_iff.mp a with ⟨here, rest⟩
    exact Bool.and_eq_true_iff.mpr ⟨here, ih rest (by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using b)⟩

def rootWords (base : List Nat) (token : Nat) : List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun word _ next bits =>
      let tail := next (bits >>> 1)
      if bits &&& 1 == 0 then tail else word :: tail) base token

def rootState (base : List Nat) (fuel token : Nat) : (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (fuel, rootWords base token, [])

def insertWord (w : Nat) (ws : List Nat) : List Nat :=
  List.rec [w] (fun a tail next => if w ≤ a then w :: a :: tail else a :: next) ws

def childState (mask token : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, history) := state
  let keep := token % 4
  let op := (token / 4) % 3
  let a := token / (4 * 3 * 64)
  let b := (token / (4 * 3)) % 64
  if fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    let w := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
    if w == 0 || w == mask || ws.contains w then none
    else
      let rest := if keep.testBit 0 then ws else ws.erase x
      let rest := if op == 2 || keep.testBit 1 then rest else rest.erase y
      some (fuel - 1, insertWord w rest, (w, x, y) :: history)

def gateToken (a b op keep : Nat) : Nat := ((a * 64 + b) * 3 + op) * 4 + keep

def stockWord (mask : Nat) (stock : List Nat) (needed : List Nat) (word : Nat) : List Nat :=
  let v := word &&& mask
  if v == 0 || v == mask || stock.contains v || needed.contains v then needed
  else v :: needed

def recipeStart (mask : Nat) (stock words : List Nat) : List Nat :=
  (List.rec (motive := fun _ => List Nat → List Nat) id
    (fun word _ next seen => next (stockWord mask stock seen word)) words) []

def recipeClosure (mask : Nat) (stock : List Nat) (history : List (Nat × Nat × Nat))
    (start : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) id
    (fun (out, a, b) _ next seen =>
      next (if seen.contains (out &&& mask) then stockWord mask stock (stockWord mask stock seen a) b else seen))
    history start

def recipeNeeded (mask : Nat) (stock words : List Nat) (history : List (Nat × Nat × Nat)) :
    List Nat :=
  recipeClosure mask stock history (recipeStart mask stock words)

def maskFlat (mask word : Nat) : Bool :=
  let v := word &&& mask
  v == 0 || v == mask

def flatCount (mask : Nat) (words : List Nat) : Nat :=
  List.rec 0 (fun word _ count => if maskFlat mask word then count + 1 else count) words

def availableB (mask : Nat) (bank : List Nat) (w : Nat) : Bool :=
  w == 0 || w == mask || bank.contains w

def recipeGate (mask : Nat) (bank : List Nat) (w a b : Nat) : Bool :=
  availableB mask bank a &&
    ((w == mask ^^^ a) || (availableB mask bank b && (w == a &&& b || w == a ||| b)))

def replayRecipes (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := w &&& mask
      if needed.contains v && !availableB mask bank v &&
          recipeGate mask bank v (a &&& mask) (b &&& mask) then
        v :: next (v :: bank)
      else next bank) recipes bank

def boundCloses (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) : Bool :=
  let (mask, stock, lower, goal) := bound
  let (fuel, ws, history) := state
  (target &&& mask) == goal && goal != 0 && goal != mask &&
    (let remaining := fuel - flatCount mask ws
     if remaining < lower then
       let start := recipeStart mask stock ws
       if start.length + remaining < lower then
         let needed := recipeClosure mask stock history start
         if needed.length + remaining < lower then
           let replay := replayRecipes mask needed history.reverse stock
           (replay.length + remaining < lower) &&
             ws.all (fun w => availableB mask (replay ++ stock) (w &&& mask))
         else false
       else false
     else false)

def knownCloses (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => boundCloses target state bound || later) bounds

def AvailableWord (mask : Nat) (bank : List Nat) (word : Nat) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank

def GateWord (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  (∃ a, AvailableWord mask bank a ∧ out = mask ^^^ a) ∨
  (∃ a b, AvailableWord mask bank a ∧ AvailableWord mask bank b ∧
    (out = a &&& b ∨ out = a ||| b))

def WordBuilds (mask : Nat) (roots : List Nat) : List Nat → Prop
  | [] => True
  | w :: ws => GateWord mask roots w ∧ WordBuilds mask (w :: roots) ws

def Lower (mask : Nat) (roots : List Nat) (target : Nat) (minimum : Nat) : Prop :=
  ∀ values, WordBuilds mask roots values →
    AvailableWord mask (values ++ roots) target → minimum ≤ values.length

def Known (bounds : List (Nat × List Nat × Nat × Nat)) : Prop :=
  ∀ bound ∈ bounds, Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1

theorem restrictWord (mask : Nat) (word : Nat) : word &&& mask &&& mask = word &&& mask := by
  simp

theorem projectGate {mask cut : Nat} (submask : mask &&& cut = cut)
    {roots : List Nat} {out : Nat} (gate : GateWord mask roots out) :
    GateWord cut (roots.map (· &&& cut)) (out &&& cut) := by
  have av {word : Nat} (ha : AvailableWord mask roots word) :
      AvailableWord cut (roots.map (· &&& cut)) (word &&& cut) := by
    rcases ha with rfl | rfl | hm
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl submask)
    · exact Or.inr (Or.inr (List.mem_map_of_mem hm))
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq | eq⟩
  · refine Or.inl ⟨a &&& cut, av ha, ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    have cutAt := congrArg (fun n : Nat => n.testBit i) submask
    simp only [Nat.testBit_and, Nat.testBit_xor] at cutAt ⊢
    cases h : cut.testBit i
    · simp
    · simp [h] at cutAt
      simp [cutAt]
  · subst out
    refine Or.inr ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inl ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and]
    cases cut.testBit i <;> simp
  · subst out
    refine Or.inr ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inr ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases cut.testBit i <;> simp

theorem availableWeaken {mask : Nat} {small big : List Nat} {w : Nat}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (av : AvailableWord mask small w) : AvailableWord mask big w := by
  rcases av with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h

theorem gateWeaken {mask : Nat} {small big : List Nat} {out : Nat}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (gate : GateWord mask small out) : GateWord mask big out := by
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq⟩
  · exact Or.inl ⟨a, availableWeaken sub ha, rfl⟩
  · exact Or.inr ⟨a, b, availableWeaken sub ha, availableWeaken sub hb, eq⟩

theorem extendKnown {bound : (Nat × List Nat × Nat × Nat)} {bounds : List (Nat × List Nat × Nat × Nat)}
    (old : Known bounds)
    (new : Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1) :
    Known (bound :: bounds) := by
  intro x h
  rcases List.mem_cons.mp h with rfl | h
  · exact new
  · exact old _ h

def AgreesAt (i j : Nat) (word : Nat) : Prop :=
  word.testBit i = word.testBit j

theorem buildsWeaken {mask : Nat} {small big values : List Nat}
    (supply : ∀ w ∈ small, AvailableWord mask big w) (build : WordBuilds mask small values) :
    WordBuilds mask big values := by
  induction values generalizing small big with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨gateWeaken supply build.1, ih ?_ build.2⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr (Or.inr List.mem_cons_self)
    · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)

def properWord (mask word : Nat) : Prop := word ≠ 0 ∧ word ≠ mask

def binWord (isOr : Bool) (a b : Nat) : Nat :=
  if isOr then a ||| b else a &&& b

theorem binWord_comm (d : Bool) (a b : Nat) : binWord d a b = binWord d b a := by
  cases d <;> simp [binWord, Nat.land_comm, Nat.lor_comm]

variable {mask : Nat} {target : Nat}

def LiveWord (mask : Nat) (target : Nat) : Nat → Nat → Finset (Nat) → Prop
  | 0,t,S => t=0 ∧ S={target} ∧ properWord mask target
  | k+1,t,S =>
    (∃ (u : Nat) (U : Finset (Nat)) (a : Nat), t=u+1 ∧ S=insert a U ∧ properWord mask a ∧
      (mask ^^^ a) ∉ insert a U ∧ LiveWord mask target k u (insert ((mask ^^^ a)) U)) ∨
    (∃ (U : Finset (Nat)) (a b : Nat) (d : Bool), S=insert a (insert b U) ∧ properWord mask a ∧ properWord mask b ∧ a ≠ b ∧
      binWord d a b ∉ insert a (insert b U) ∧ LiveWord mask target k t (insert (binWord d a b) U))
theorem LiveWord.stop {target : Nat} (hp : properWord mask target) : LiveWord mask target 0 0 {target} := ⟨rfl,rfl,hp⟩
theorem LiveWord.unary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : properWord mask a)
    (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)) :
    LiveWord mask target (k+1) (t+1) (insert a U) :=
  Or.inl ⟨t,U,a,rfl,rfl,ha,hfresh,tail⟩
theorem LiveWord.binary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
    (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
    (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)) :
    LiveWord mask target (k+1) t (insert a (insert b U)) :=
  Or.inr ⟨U,a,b,d,rfl,ha,hb,hab,hfresh,tail⟩
theorem LiveWord.ind {target : Nat} {motive : ∀ (k t : Nat) (S : Finset (Nat)), LiveWord mask target k t S → Prop}
    (stop : ∀ (hp : properWord mask target), motive 0 0 {target} (LiveWord.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : properWord mask a)
      (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)),
      motive k t (insert ((mask ^^^ a)) U) tail → motive (k+1) (t+1) (insert a U) (LiveWord.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
      (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
      (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)),
      motive k t (insert (binWord d a b) U) tail →
      motive (k+1) t (insert a (insert b U)) (LiveWord.binary ha hb hab hfresh tail))
    {k t : Nat} {S : Finset (Nat)} (h : LiveWord mask target k t S) : motive k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl,rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    rcases h with ⟨u,U,a,rfl,rfl,ha,hf,tail⟩ | ⟨U,a,b,d,rfl,ha,hb,hab,hf,tail⟩
    · exact unary ha hf tail (ih tail)
    · exact binary ha hb hab hf tail (ih tail)

theorem liveWordProper {k t S} (h : LiveWord mask target k t S) : ∀ a ∈ S, properWord mask a := by
  induction h using LiveWord.ind with
  | stop hp => simpa using hp
  | unary ha hf _ ih => simpa using And.intro ha (fun a h => ih a (Finset.mem_insert_of_mem h))
  | binary ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

theorem liveWordSize {k t S} (h : LiveWord mask target k t S) : t ≤ k ∧ S.card+t ≤ k+1 := by
  induction h using LiveWord.ind with
  | stop hp => simp
  | @unary k t U a ha hf _ ih =>
    have hu : (mask ^^^ a) ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have hc := Finset.card_insert_le a U
    exact ⟨by omega,by omega⟩
  | @binary k t U a b d ha hb hab hf _ ih =>
    have hu : binWord d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega,by omega⟩

def wordRep (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  w ∈ ws ∨ ¬properWord mask w

def wordWitness (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  (∃ a ∈ ws, properWord mask a ∧ w = mask ^^^ a) ∨
  ∃ d a b, a ∈ ws ∧ b ∈ ws ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ w = binWord d a b

theorem pullWord {w : List (Nat)} {z : Nat} {k t S} (h : LiveWord mask target k t S)
    (hz : wordRep mask w z ∨ wordWitness mask w z) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' t' S', k' ≤ k+1 ∧ LiveWord mask target k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,t,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := liveWordProper h z hm
      rcases hz with hr | (⟨a,ha,hp',eq⟩ | ⟨d,a,b,ha,hb,pa,pb,hab,eq⟩)
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase ((mask ^^^ a))
        have ht : LiveWord mask target k t (insert ((mask ^^^ a)) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : (mask ^^^ a) ∉ insert a U := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,LiveWord.unary hp' hf ht,by simpa using And.intro ha hu⟩
      · subst z
        let U := S.erase (binWord d a b)
        have ht : LiveWord mask target k t (insert (binWord d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : binWord d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,LiveWord.binary pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,t,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

def Masked (mask word : Nat) : Prop := word &&& mask = word

theorem maskedAvailable {bank : List Nat} {word : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (aw : AvailableWord mask bank word) :
    Masked mask word := by
  rcases aw with rfl | rfl | hw
  · simp [Masked]
  · simp [Masked]
  · exact all _ hw

theorem maskedGate {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (g : GateWord mask bank out) :
    Masked mask out := by
  rcases g with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, ea | ea⟩
  · have h := projectGate (mask := mask) (cut := mask) (by simp)
      (roots := bank) (out := mask ^^^ a) (Or.inl ⟨a, ha, rfl⟩)
    have ma := maskedAvailable all ha
    unfold Masked at ma ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bit := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_xor] at bit ⊢
    cases hm : mask.testBit i <;> simp_all
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    simp only [Masked] at ma mb ⊢
    rw [Nat.land_assoc, mb]
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    unfold Masked at ma mb ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bitA := congrArg (fun n : Nat => n.testBit i) ma
    have bitB := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at bitA bitB ⊢
    cases hm : mask.testBit i <;> simp_all

def binaryWitness (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ d a b, a ∈ bank ∧ b ∈ bank ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ out = binWord d a b

theorem classifyBinary {bank : List Nat}
    (all : ∀ w ∈ bank, Masked mask w) (d : Bool) {a b : Nat}
    (ha : AvailableWord mask bank a) (hb : AvailableWord mask bank b) :
    wordRep mask bank (binWord d a b) ∨ binaryWitness mask bank (binWord d a b) := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : AvailableWord mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ properWord mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  have ma : a &&& mask = a := maskedAvailable all ha
  have mb : b &&& mask = b := maskedAvailable all hb
  have absorbA : a ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  have absorbB : b ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  rcases classify ha with rfl | hma | ⟨ha', pa⟩
  · rw [binWord_comm]
    cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, wordRep] using
          (Or.inl hv : wordRep mask bank b))
  · rw [hma, binWord_comm]
    cases d
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, mb, wordRep] using
          (Or.inl hv : wordRep mask bank b))
    · exact Or.inl (by simpa [binWord, absorbB] using cm)
  rcases classify hb with rfl | hmb | ⟨hb', pb⟩
  · cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · exact Or.inl (by simpa [binWord, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
  · rw [hmb]
    cases d
    · exact Or.inl (by simpa [binWord, ma, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
    · exact Or.inl (by simpa [binWord, absorbA] using cm)
  by_cases eq : a = b
  · subst b
    cases d <;> exact Or.inl (by simpa [binWord, wordRep] using
      (Or.inl ha' : wordRep mask bank a))
  exact Or.inr ⟨d, a, b, ha', hb', pa, pb, eq, rfl⟩

theorem classifyWord {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (gate : GateWord mask bank out) :
    wordRep mask bank out ∨ wordWitness mask bank out := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : AvailableWord mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ properWord mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, h | h⟩
  · rcases classify ha with rfl | hma | ⟨hm, hp⟩
    · exact Or.inl (by simpa using cm)
    · exact Or.inl (by simpa [hma] using c0)
    · exact Or.inr (Or.inl ⟨a, hm, hp, rfl⟩)
  · subst out; exact (classifyBinary all false ha hb).imp id Or.inr
  · subst out; exact (classifyBinary all true ha hb).imp id Or.inr

theorem extractWordLive {roots values : List Nat}
    (all : ∀ w ∈ roots, Masked mask w) (builds : WordBuilds mask roots values)
    (hit : AvailableWord mask (values ++ roots) target) (p : properWord mask target) :
    ∃ k t S, k ≤ values.length ∧ LiveWord mask target k t S ∧ ∀ w ∈ S, w ∈ roots := by
  have hm := (hit.resolve_left p.1).resolve_left p.2
  induction values generalizing roots with
  | nil =>
    exact ⟨0, 0, {target}, Nat.zero_le _, LiveWord.stop p, by simpa using hm⟩
  | cons w ws ih =>
    have next : ∀ v ∈ w :: roots, Masked mask v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact maskedGate all builds.1
      · exact all _ hv
    have ht : AvailableWord mask (ws ++ w :: roots) target := by
      exact Or.inr (Or.inr (by simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hm))
    obtain ⟨k, t, S, hk, live, sub⟩ :=
      ih next builds.2 ht ((ht.resolve_left p.1).resolve_left p.2)
    have available : ∀ v ∈ S, v ∈ roots ++ [w] := by
      intro v h
      simpa [or_comm] using sub v h
    obtain ⟨k', t', S', hk', hl, hsub⟩ := pullWord live (classifyWord all builds.1) available
    exact ⟨k', t', S', by simp only [List.length_cons]; omega, hl, hsub⟩

theorem insertWordMem {x w : Nat} {ws : List Nat} :
    x ∈ insertWord w ws ↔ x = w ∨ x ∈ ws := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change x ∈ (if w ≤ a then w :: a :: tail else a :: insertWord w tail) ↔ _
    split <;> simp [ih, or_assoc, or_left_comm]

theorem insertWordNodup {w : Nat} {ws : List Nat} (nd : ws.Nodup) (fresh : w ∉ ws) :
    (insertWord w ws).Nodup := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change (if w ≤ a then w :: a :: tail else a :: insertWord w tail).Nodup
    split
    · exact List.nodup_cons.mpr ⟨fresh, nd⟩
    have hn := List.nodup_cons.mp nd
    have hnot : w ≠ a ∧ w ∉ tail := by simpa using fresh
    exact List.nodup_cons.mpr ⟨by simp [insertWordMem, hnot.1.symm, hn.1], ih hn.2 hnot.2⟩

theorem insertWordSet (w : Nat) (ws : List Nat) :
    (insertWord w ws).toFinset = insert w ws.toFinset := by
  ext x
  simp [insertWordMem]

theorem eraseWordSet {ws : List Nat} (nd : ws.Nodup) (w : Nat) :
    (ws.erase w).toFinset = ws.toFinset.erase w := by
  ext x
  simp [nd.mem_erase_iff, and_comm]

theorem gateTokenFields {a b op keep : Nat} (hb : b < 64) (ho : op < 3) (hk : keep < 4) :
    gateToken a b op keep % 4 = keep ∧
    gateToken a b op keep / 4 % 3 = op ∧
    gateToken a b op keep / (4 * 3 * 64) = a ∧
    gateToken a b op keep / (4 * 3) % 64 = b := by
  unfold gateToken
  omega

def keepWord (save : Bool) (w : Nat) (ws : List Nat) : List Nat :=
  if save then ws else ws.erase w

theorem keepNodup {ws : List Nat} (nd : ws.Nodup) (save : Bool) (w : Nat) :
    (keepWord save w ws).Nodup := by
  cases save
  · exact nd.erase _
  · exact nd

theorem keepSubset (save : Bool) (w : Nat) (ws : List Nat) :
    ∀ v ∈ keepWord save w ws, v ∈ ws := by
  cases save
  · exact fun _ h => List.mem_of_mem_erase h
  · exact fun _ h => h

theorem keepSet {ws : List Nat} (nd : ws.Nodup) {w : Nat} {U : Finset Nat}
    (eq : ws.toFinset = insert w U) :
    (keepWord (decide (w ∈ U)) w ws).toFinset = U := by
  by_cases hw : w ∈ U
  · simp [keepWord, hw, eq, Finset.insert_eq_of_mem hw]
  · simp [keepWord, hw, eraseWordSet nd, eq]

theorem keepPairSet {ws : List Nat} (nd : ws.Nodup) {a b : Nat} {U : Finset Nat}
    (ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U)) :
    (keepWord (decide (b ∈ U)) b (keepWord (decide (a ∈ U)) a ws)).toFinset = U := by
  have x : decide (a ∈ insert b U) = decide (a ∈ U) := by simp [ab]
  have h := keepSet nd eq
  rw [x] at h
  exact keepSet (keepNodup nd _ _) h

theorem getWord {ws : List Nat} {x : Nat} (h : x ∈ ws) :
    ws.getD (ws.idxOf x) 0 = x := by
  have inb := List.idxOf_lt_length_iff.mpr h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inb] using
    List.getElem_idxOf inb

theorem unaryChild {mask fuel a : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x : Nat} {keep : Nat}
    (ha : a < ws.length) (ha64 : a < 64) (hf : fuel ≠ 0) (hk : keep < 2)
    (hx : ws.getD a 0 = x) (p : properWord mask (mask ^^^ x)) (fresh : mask ^^^ x ∉ ws) :
    childState mask (gateToken a a 2 keep) (fuel, ws, history) =
      some (fuel - 1, insertWord (mask ^^^ x) (keepWord (keep.testBit 0) x ws),
        (mask ^^^ x, x, x) :: history) := by
  obtain ⟨ke, op, aa, bb⟩ := gateTokenFields (a := a) ha64 (by decide : 2 < 3) (by omega : keep < 4)
  simp only [childState, ke, op, aa, bb, hx]
  simp [hf, Nat.not_le_of_lt ha, Nat.not_le_of_lt hk, p.1, p.2, fresh, keepWord]

theorem binaryChild {mask fuel a b : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x y : Nat} {keep : Nat}
    (d : Bool) (hab : a < b) (hb : b < ws.length) (hb64 : b < 64)
    (hf : fuel ≠ 0) (hk : keep < 4)
    (hx : ws.getD a 0 = x) (hy : ws.getD b 0 = y)
    (p : properWord mask (binWord d x y)) (fresh : binWord d x y ∉ ws) :
    childState mask (gateToken a b (if d then 1 else 0) keep) (fuel, ws, history) =
      some (fuel - 1, insertWord (binWord d x y)
        (keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws)),
        (binWord d x y, x, y) :: history) := by
  have oh : (if d then 1 else 0) < 3 := by cases d <;> decide
  obtain ⟨ke, op, aa, bb⟩ := gateTokenFields (a := a) hb64 oh hk
  simp only [childState, ke, op, aa, bb, hx, hy]
  cases d <;>
    simp_all [Nat.not_le_of_lt hab, Nat.not_le_of_lt hb, keepWord, binWord, properWord]

def WordViable (mask : Nat) (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  state.2.1.Nodup ∧ ∃ k t, k ≤ state.1 ∧ LiveWord mask target k t state.2.1.toFinset

def HasChild (mask : Nat) (state child : (Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  ∃ a b op keep, a < state.2.1.length ∧
    ((a = b ∧ op = 2 ∧ keep < 2) ∨
      (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4)) ∧
    childState mask (gateToken a b op keep) state = some child

theorem unaryProgress {mask fuel k t : Nat} {x target : Nat} {U : Finset Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x U) (fresh : mask ^^^ x ∉ insert x U)
    (tail : LiveWord mask target k t (insert (mask ^^^ x) U)) :
    ∃ child, HasChild mask (fuel, ws, history) child ∧ WordViable mask target child := by
  let a := ws.idxOf x
  have xm : x ∈ ws := by
    rw [← List.mem_toFinset, he]
    simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hx : ws.getD a 0 = x := getWord xm
  have p := liveWordProper tail (mask ^^^ x) (Finset.mem_insert_self _ _)
  let save := decide (x ∈ U)
  let keep := if save then 1 else 0
  have keepLt : keep < 2 := by dsimp [keep]; split <;> decide
  have keepBit : keep.testBit 0 = save := by
    unfold keep
    cases save <;> decide
  have fn : mask ^^^ x ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := keepWord save x ws
  let child : (Nat × List Nat × List (Nat × Nat × Nat)) := (fuel - 1, insertWord (mask ^^^ x) rest, (mask ^^^ x, x, x) :: history)
  refine ⟨child, ⟨a, a, 2, keep, ha, Or.inl ⟨rfl, rfl, keepLt⟩, ?_⟩, ?_⟩
  · have eq := unaryChild (fuel := fuel) (history := history) ha (by omega) (by omega) keepLt hx p fn
    rw [keepBit] at eq
    exact eq
  · refine ⟨insertWordNodup (keepNodup nd save x) (fun h => fn (keepSubset save x ws _ h)),
      k, t, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k t (insertWord (mask ^^^ x) rest).toFinset
    rw [insertWordSet, keepSet nd he]
    exact tail

theorem binaryProgress {mask fuel k t : Nat} {x y target : Nat} {d : Bool} {U : Finset Nat}
    {ws : List Nat} {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x (insert y U)) (xy : x ≠ y)
    (ordered : ws.idxOf x < ws.idxOf y) (fresh : binWord d x y ∉ insert x (insert y U))
    (tail : LiveWord mask target k t (insert (binWord d x y) U)) :
    ∃ child, HasChild mask (fuel, ws, history) child ∧ WordViable mask target child := by
  let a := ws.idxOf x
  let b := ws.idxOf y
  have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ym : y ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hb : b < ws.length := List.idxOf_lt_length_iff.mpr ym
  have hab : a < b := ordered
  have hx : ws.getD a 0 = x := getWord xm
  have hy : ws.getD b 0 = y := getWord ym
  let v := binWord d x y
  have p := liveWordProper tail v (Finset.mem_insert_self _ _)
  let saveX := decide (x ∈ U)
  let saveY := decide (y ∈ U)
  let keep := (if saveX then 1 else 0) + (if saveY then 2 else 0)
  have fields : keep < 4 ∧ keep.testBit 0 = saveX ∧ keep.testBit 1 = saveY := by
    unfold keep
    cases saveX <;> cases saveY <;> decide
  obtain ⟨keepLt, bx, by'⟩ := fields
  have fn : v ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := keepWord saveY y (keepWord saveX x ws)
  let child : (Nat × List Nat × List (Nat × Nat × Nat)) := (fuel - 1, insertWord v rest, (v, x, y) :: history)
  refine ⟨child, ⟨a, b, if d then 1 else 0, keep, ha, Or.inr ⟨hab, hb, ?_, keepLt⟩, ?_⟩, ?_⟩
  · cases d <;> decide
  · have eq := binaryChild (fuel := fuel) (history := history) d hab hb (by omega) (by omega) keepLt hx hy p fn
    rw [bx, by'] at eq
    exact eq
  · refine ⟨insertWordNodup (keepNodup (keepNodup nd saveX x) saveY y)
      (fun h => fn (keepSubset saveX x ws _ (keepSubset saveY y _ _ h))), k, t, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k t (insertWord v rest).toFinset
    rw [insertWordSet, keepPairSet nd xy he]
    exact tail

theorem wordProgress {mask : Nat} {target : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (width : state.2.1.length ≤ 64) (h : WordViable mask target state) :
    target ∈ state.2.1 ∨ ∃ child, HasChild mask state child ∧ WordViable mask target child := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨nd, k, t, cap, live⟩ := h
  cases k with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    left
    change ws.toFinset = {target} at eq
    rw [← List.mem_toFinset, eq]
    simp
  | succ k =>
    right
    rcases live with ⟨u,U,x,_,eq,px,fresh,tail⟩ | ⟨U,x,y,d,eq,px,py,xy,fresh,tail⟩
    · exact unaryProgress nd width cap eq fresh tail
    have xm : x ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have ym : y ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have diff : ws.idxOf x ≠ ws.idxOf y := by
      intro same
      apply xy
      rw [← getWord xm, same, getWord ym]
    by_cases h : ws.idxOf x < ws.idxOf y
    · exact binaryProgress nd width cap eq xy h fresh tail
    · have eq' : ws.toFinset = insert y (insert x U) := by rw [eq, Finset.insert_comm]
      have fresh' : binWord d y x ∉ insert y (insert x U) := by
        rw [binWord_comm d y x, Finset.insert_comm]; exact fresh
      have tail' : LiveWord mask target k t (insert (binWord d y x) U) := by
        rw [binWord_comm d y x]; exact tail
      exact binaryProgress nd width cap eq' xy.symm (by omega) fresh' tail'

theorem rootWordSublist (base : List Nat) (token : Nat) : (rootWords base token).Sublist base := by
  induction base generalizing token with
  | nil => exact List.Sublist.slnil
  | cons w ws ih =>
    change (if token &&& 1 == 0 then rootWords ws (token >>> 1)
      else w :: rootWords ws (token >>> 1)).Sublist (w :: ws)
    split
    · exact (ih _).cons _
    · exact (ih _).cons₂ _

theorem rootToken (base : List Nat) (S : Finset Nat) :
    ∃ token < 2 ^ base.length, (rootWords base token).toFinset = base.toFinset ∩ S := by
  induction base with
  | nil => exact ⟨0, by simp, by simp [rootWords]⟩
  | cons w ws ih =>
    obtain ⟨token, htoken, ih⟩ := ih
    let bit : Nat := if w ∈ S then 1 else 0
    have hbit : bit < 2 := by dsimp [bit]; split <;> decide
    let code := 2 * token + bit
    have low : code &&& 1 = bit := by
      rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      dsimp [code]
      omega
    have high : code >>> 1 = token := by
      rw [Nat.shiftRight_eq_div_pow]
      change code / 2 = token
      dsimp [code]
      omega
    refine ⟨code, ?_, ?_⟩
    · simp only [List.length_cons, pow_succ]
      dsimp [code]
      omega
    · change (if code &&& 1 == 0 then rootWords ws (code >>> 1)
        else w :: rootWords ws (code >>> 1)).toFinset = _
      rw [low, high]
      by_cases hw : w ∈ S
      · simp [bit, hw, ih]
      · simp [bit, hw, ih]

theorem liveAgrees {i j k t : Nat} {S : Finset Nat}
    (h : LiveWord mask target k t S) (m : AgreesAt i j mask)
    (all : ∀ w ∈ S, AgreesAt i j w) : AgreesAt i j target := by
  induction h using LiveWord.ind with
  | stop => exact all _ (Finset.mem_singleton_self _)
  | @unary k t U a pa fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simp only [AgreesAt, Nat.testBit_xor]
      rw [show mask.testBit i = mask.testBit j from m,
        show a.testBit i = a.testBit j from all a (Finset.mem_insert_self _ _)]
    · exact all _ (Finset.mem_insert_of_mem hw)
  | @binary k t U a b d pa pb ab fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have aa : a.testBit i = a.testBit j := all a (Finset.mem_insert_self _ _)
      have bb : b.testBit i = b.testBit j := all b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      cases d <;> simp [AgreesAt, binWord, Nat.testBit_and, Nat.testBit_or, aa, bb]
    · exact all _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))

theorem positiveInMask {i : Nat} (mt : Masked mask target) (ht : target.testBit i = true) :
    mask.testBit i = true := by
  have h := congrArg (fun n : Nat => n.testBit i) mt
  simpa [Nat.testBit_and, ht] using h

variable {rows : Nat}

def fullMask (rows : Nat) : Nat := 2 ^ rows - 1

theorem notNat (v : BitVec rows) : (~~~v).toNat = fullMask rows ^^^ v.toNat := by
  rw [← BitVec.xor_allOnes, BitVec.toNat_xor, Nat.xor_comm, BitVec.toNat_allOnes]
  rfl

theorem gateOfAvailable {bank : List Nat} {w : Nat}
    (av : AvailableWord mask bank w) : GateWord mask bank w :=
  Or.inr ⟨w, 0, av, Or.inl rfl, Or.inr (by simp)⟩

theorem toNatAvailable (bank : List (BitVec rows)) (i : Nat) :
    AvailableWord (fullMask rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))

def buildable (m g : Nat) : Nat → Finset (Nat) → Prop
  | 0, s => g ∈ s
  | n+1, s => buildable m g n s ∨
    (∃ a ∈ s, buildable m g n (insert (m ^^^ a) s)) ∨
    (∃ a ∈ s, ∃ b ∈ s, ∃ d, buildable m g n (insert (binWord d a b) s))

theorem supplyPool {m g : Nat} {n s q} (sub : s ⊆ q) (h : buildable m g n s) : buildable m g n q := by
  induction n generalizing s q with
  | zero => exact sub h
  | succ n ih =>
    rcases h with h | ⟨a,ha,h⟩ | ⟨a,ha,b,hb,d,h⟩
    · exact Or.inl (ih sub h)
    · exact Or.inr (Or.inl ⟨a,sub ha,ih (Finset.insert_subset_insert _ sub) h⟩)
    · exact Or.inr (Or.inr ⟨a,sub ha,b,sub hb,d,ih (Finset.insert_subset_insert _ sub) h⟩)

abbrev maskedFlat (m a : Nat) : Prop := a &&& m = 0 ∨ a &&& m = m

def flatSet (m : Nat) (s : Finset (Nat)) := s.filter (maskedFlat m)
def visibleWords (m : Nat) (s : Finset (Nat)) := s.image fun w => w &&& m

theorem flIns {m a : Nat} {s : Finset (Nat)} (ha : a ∉ s) :
    (flatSet m (insert a s)).card = (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases f : maskedFlat m a <;> simp [flatSet,Finset.filter_insert,f,ha]

theorem flLe (m a : Nat) (s : Finset (Nat)) :
    (flatSet m (insert a s)).card ≤ (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases old : a ∈ s
  · rw [Finset.insert_eq_of_mem old]
    omega
  · rw [flIns old]

theorem prIns (m a : Nat) (s : Finset (Nat)) :
    visibleWords m (insert a s) = insert (a &&& m) (visibleWords m s) := Finset.image_insert ..

theorem cofNot {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    (mask ^^^ a) &&& m = m ^^^ (a &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun w : Nat => w.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at h ⊢
  cases he : m.testBit i
  · simp
  · have hm : mask.testBit i = true := by simpa [he] using h
    simp [hm]

theorem cofBinary (m a b : Nat) (d : Bool) :
    binWord d a b &&& m = binWord d (a &&& m) (b &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases d <;> simp only [binWord, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or] <;>
    cases m.testBit i <;> simp

theorem flNot {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    maskedFlat m (mask ^^^ a) ↔ maskedFlat m a := by
  unfold maskedFlat
  rw [cofNot sub]
  constructor <;> intro h
  · rcases h with h | h
    · right
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
    · left
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
  · rcases h with h | h <;> simp [h]

theorem flBoth {m a b : Nat} {d : Bool} (ha : maskedFlat m a) (hb : maskedFlat m b) :
    maskedFlat m (binWord d a b) := by
  unfold maskedFlat at *
  rw [cofBinary]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> cases d <;>
    simp [binWord, ha, hb]

theorem simpleBin {m a b : Nat} {d : Bool} (h : maskedFlat m a ∨ maskedFlat m b) :
    binWord d a b &&& m = 0 ∨ binWord d a b &&& m = m ∨
      binWord d a b &&& m = a &&& m ∨ binWord d a b &&& m = b &&& m := by
  rw [cofBinary]
  have top1 (x : Nat) : m &&& (x &&& m) = x &&& m := by
    rw [Nat.land_comm x m, ← Nat.land_assoc]
    simp
  have top2 (x : Nat) : m ||| (x &&& m) = m := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_and]
    cases x.testBit i <;> cases m.testBit i <;> rfl
  have right1 (x : Nat) : (x &&& m) &&& m = x &&& m := restrictWord m x
  have right2 (x : Nat) : (x &&& m) ||| m = m := by rw [Nat.lor_comm, top2]
  rcases h with (ha|ha)|(hb|hb) <;> cases d <;>
    simp [binWord, *, top1, top2, right1, right2]

def projectedStock (m : Nat) (s : Finset (Nat)) := insert 0 (insert m (visibleWords m s))

theorem maskedBuild {goal : Nat} {k t s} (run : LiveWord mask goal k t s) (m : Nat) (submask : mask &&& m = m) (properGoal : ¬ maskedFlat m goal) :
    ∃ n, n+(flatSet m s).card ≤ k ∧ buildable m (goal &&& m) n (projectedStock m s) := by
  induction run using LiveWord.ind with
  | stop =>
    refine ⟨0,?_,?_⟩
    · simp only [flatSet, Finset.filter_singleton, properGoal, ite_false, Finset.card_empty,
        Nat.add_zero, Nat.le_refl]
    · change goal &&& m ∈ projectedStock m {goal}
      simp [projectedStock,visibleWords]
  | @unary k t u a pa fresh tail ih =>
    obtain ⟨n,cap,built⟩ := ih
    have nn : (mask ^^^ a) ∉ u := fun h => fresh (Finset.mem_insert_of_mem h)
    rw [flIns nn] at cap
    have card := flLe m a u
    have old : a &&& m ∈ projectedStock m (insert a u) := by simp [projectedStock,prIns]
    have sub : projectedStock m u ⊆ projectedStock m (insert a u) := by
      exact Finset.insert_subset_insert _ (Finset.insert_subset_insert _ (Finset.image_subset_image (Finset.subset_insert ..)))
    by_cases f : maskedFlat m a
    · have ff := (flNot submask a).mpr f
      simp only [f,ff,ite_true] at cap card
      refine ⟨n,by omega,supplyPool ?_ built⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rcases hw with rfl|rfl|rfl|h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rcases ff with e|e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inr h))
    · have nf := mt (flNot submask a).mp f
      simp only [f,nf,ite_false] at cap card
      refine ⟨n+1,by omega,Or.inr (Or.inl ⟨_,old,supplyPool ?_ built⟩)⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rw [cofNot submask] at hw
      tauto
  | @binary k t u a b d pa pb ab fresh tail ih =>
    let v := binWord d a b
    obtain ⟨n,cap,built⟩ := ih
    have nn : v ∉ u := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    change n+(flatSet m (insert v u)).card ≤ k at cap
    rw [flIns nn] at cap
    have ca := flLe m a (insert b u)
    have cb := flLe m b u
    by_cases simple : maskedFlat m a ∨ maskedFlat m b
    · have budget : n + (flatSet m (insert a (insert b u))).card ≤ k+1 := by
        by_cases fa : maskedFlat m a <;> by_cases fb : maskedFlat m b <;>
          simp only [fa,fb,ite_true,ite_false] at ca cb simple
        all_goals first | have vf : maskedFlat m v := flBoth fa fb; simp only [vf,ite_true] at cap; omega | omega | tauto
      refine ⟨n,budget,supplyPool ?_ built⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rcases hw with e|e|e|e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · subst w
        have cases := simpleBin (d := d) simple
        tauto
      · tauto
    · have fa : ¬maskedFlat m a := fun h => simple (Or.inl h)
      have fb : ¬maskedFlat m b := fun h => simple (Or.inr h)
      simp only [fa,fb,ite_false] at ca cb
      refine ⟨n+1,by omega,Or.inr (Or.inr ⟨a &&& m,?_,b &&& m,?_,d,supplyPool ?_ built⟩)⟩
      · simp [projectedStock,prIns]
      · simp [projectedStock,prIns]
      · intro w hw
        simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
        rw [cofBinary] at hw
        tauto

theorem availableB_spec {mask : Nat} {bank : List Nat} {v : Nat} :
    availableB mask bank v = true ↔ AvailableWord mask bank v := by
  simp [availableB, AvailableWord, or_assoc]

theorem recipeGate_spec {mask : Nat} {bank : List Nat} {v a b : Nat}
    (h : recipeGate mask bank v a b = true) : GateWord mask bank v := by
  simp only [recipeGate, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, availableB_spec] at h
  rcases h with ⟨ha, first | ⟨hb, second⟩⟩
  · exact Or.inl ⟨a, ha, first⟩
  · exact Or.inr ⟨a, b, ha, hb, second⟩

theorem replayRecipesBuilds (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) : WordBuilds mask bank (replayRecipes mask needed recipes bank) := by
  induction recipes generalizing bank with
  | nil => trivial
  | cons recipe recipes ih =>
    obtain ⟨w, a, b⟩ := recipe
    change WordBuilds mask bank
      (if needed.contains (w &&& mask) && !availableB mask bank (w &&& mask) &&
          recipeGate mask bank (w &&& mask) (a &&& mask) (b &&& mask) then
        (w &&& mask) :: replayRecipes mask needed recipes ((w &&& mask) :: bank)
      else replayRecipes mask needed recipes bank)
    split
    · rename_i yes
      exact ⟨recipeGate_spec (Bool.and_eq_true_iff.mp yes).2, ih _⟩
    · exact ih _

theorem flatCountCard (mask : Nat) {words : List Nat} (nodup : words.Nodup) :
    flatCount mask words = (flatSet mask words.toFinset).card := by
  induction words with
  | nil => rfl
  | cons w ws ih =>
    have nd := List.nodup_cons.mp nodup
    have fresh : w ∉ ws.toFinset := by simpa using nd.1
    have bool : maskFlat mask w = true ↔ maskedFlat mask w := by
      simp [maskFlat, maskedFlat]
    change (if maskFlat mask w then flatCount mask ws + 1 else flatCount mask ws) = _
    rw [List.toFinset_cons, flIns fresh, ih nd.2]
    by_cases h : maskedFlat mask w
    · simp [h, bool.mpr h]
    · have no : maskFlat mask w = false := Bool.eq_false_iff.mpr (fun ht => h (bool.mp ht))
      simp [h, no]

theorem buildsAppend {mask : Nat} {roots first second : List Nat}
    (left : WordBuilds mask roots first)
    (right : WordBuilds mask (first ++ roots) second) :
    WordBuilds mask roots (first ++ second) := by
  induction first generalizing roots with
  | nil => exact right
  | cons w ws ih =>
    refine ⟨left.1, ih left.2 ?_⟩
    have same (bank other vals : List Nat) (perm : bank.Perm other)
        (h : WordBuilds mask bank vals) : WordBuilds mask other vals := by
      induction vals generalizing bank other with
      | nil => trivial
      | cons v vs ih =>
        exact ⟨gateWeaken (fun x hx => Or.inr (Or.inr (perm.mem_iff.mp hx))) h.1,
          ih _ _ (perm.cons v) h.2⟩
    exact same _ _ _ (List.perm_middle (a := w) (l₁ := ws) (l₂ := roots)).symm right

theorem buildableWords {mask goal n : Nat} {pool : Finset Nat} {bank : List Nat}
    (h : buildable mask goal n pool) (supply : ∀ w ∈ pool, AvailableWord mask bank w) :
    ∃ values, values.length ≤ n ∧ WordBuilds mask bank values ∧
      AvailableWord mask (values ++ bank) goal := by
  induction n generalizing pool bank with
  | zero => exact ⟨[], Nat.le_refl _, trivial, supply _ h⟩
  | succ n ih =>
    have add {w : Nat} (g : GateWord mask bank w)
        (tail : buildable mask goal n (insert w pool)) :
        ∃ values, values.length ≤ n+1 ∧ WordBuilds mask bank values ∧
          AvailableWord mask (values ++ bank) goal := by
      have growing : ∀ v ∈ insert w pool, AvailableWord mask (w :: bank) v := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact Or.inr (Or.inr List.mem_cons_self)
        · exact availableWeaken (fun _ hh => Or.inr (Or.inr (List.mem_cons_of_mem _ hh))) (supply _ hv)
      obtain ⟨values, budget, build, hit⟩ := ih tail growing
      refine ⟨w :: values, by simp only [List.length_cons]; omega, ⟨g, build⟩, ?_⟩
      rcases hit with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (by simp only [List.mem_append, List.mem_cons] at *; tauto))
    rcases h with h | ⟨a, ha, h⟩ | ⟨a, ha, b, hb, d, h⟩
    · obtain ⟨values, cap, build, hit⟩ := ih h supply
      exact ⟨values, by omega, build, hit⟩
    · exact add (Or.inl ⟨a, supply a ha, rfl⟩) h
    · apply add (w := binWord d a b) ?_ h
      exact Or.inr ⟨a, b, supply a ha, supply b hb, by cases d <;> simp [binWord]⟩

theorem boundClosesSound {state : (Nat × List Nat × List (Nat × Nat × Nat))} {bound : (Nat × List Nat × Nat × Nat)}
    (known : Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1)
    (submask : mask &&& bound.1 = bound.1)
    (viable : WordViable mask target state) :
    boundCloses target state bound = false := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨cut, stock, minimum, goal⟩ := bound
  obtain ⟨nd, k, t, steps, live⟩ := viable
  change k ≤ fuel at steps
  change LiveWord mask target k t ws.toFinset at live
  apply Bool.eq_false_iff.mpr
  intro hc
  let replay := replayRecipes cut (recipeNeeded cut stock ws history) history.reverse stock
  change ((target &&& cut) == goal && goal != 0 && goal != cut &&
    (if fuel - flatCount cut ws < minimum then
      if (recipeStart cut stock ws).length + (fuel - flatCount cut ws) < minimum then
        if (recipeNeeded cut stock ws history).length + (fuel - flatCount cut ws) < minimum then
          (replay.length + (fuel - flatCount cut ws) < minimum) &&
            ws.all (fun w => availableB cut (replay ++ stock) (w &&& cut))
        else false
      else false
    else false)) = true at hc
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
  obtain ⟨⟨⟨goalEq, nonzero⟩, nonflat⟩, scan⟩ := hc
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  rcases Bool.and_eq_true_iff.mp scan with ⟨length, sources⟩
  simp only [decide_eq_true_eq] at length
  have pn : ¬maskedFlat cut target := by simpa [maskedFlat, goalEq] using And.intro nonzero nonflat
  obtain ⟨n, hn, build⟩ := maskedBuild live cut submask pn
  rw [← flatCountCard cut nd] at hn
  change n + flatCount cut ws ≤ k at hn
  have supply : ∀ w ∈ projectedStock cut ws.toFinset, AvailableWord cut (replay ++ stock) w := by
    intro w hw
    simp only [projectedStock, visibleWords, Finset.mem_insert, Finset.mem_image,
      List.mem_toFinset] at hw
    rcases hw with rfl | rfl | ⟨v, hv, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact availableB_spec.mp (List.all_eq_true.mp sources v hv)
  obtain ⟨ys, hy, built, avail⟩ := buildableWords build supply
  have both := buildsAppend (replayRecipesBuilds cut _ history.reverse stock) built
  have hit : AvailableWord cut ((replay ++ ys) ++ stock) goal := by
    rw [← goalEq]
    exact availableWeaken (fun v hv => Or.inr (Or.inr (by
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using hv))) avail
  have enough := known (replay ++ ys) both hit
  simp only [List.length_append] at enough
  omega

theorem knownClosesSound {bounds : List (Nat × List Nat × Nat × Nat)} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (known : Known bounds) (submask : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (viable : WordViable mask target state) :
    knownCloses target bounds state = false := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (boundCloses target state bound || knownCloses target bounds state) = false
    rw [boundClosesSound (known _ List.mem_cons_self) (submask _ List.mem_cons_self) viable]
    exact ih (fun b hb => known b (List.mem_cons_of_mem _ hb))
      (fun b hb => submask b (List.mem_cons_of_mem _ hb))

def encodePoint (f : (Fin rows → Bool)) : BitVec rows :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn

theorem encodeBit (f : (Fin rows → Bool)) (i : Fin rows) :
    (encodePoint f).getLsbD i.val = f i := by
  simp only [encodePoint, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]

theorem encodeAnd (a b : (Fin rows → Bool)) :
    encodePoint (fun i => a i && b i) = encodePoint a &&& encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

theorem encodeOr (a b : (Fin rows → Bool)) :
    encodePoint (fun i => a i || b i) = encodePoint a ||| encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

def pointWord (f : (Fin rows → Bool)) : Nat := (encodePoint f).toNat

def relabel (sourceIndex : Fin rows → Fin rows) (word : Nat) : Nat :=
  pointWord fun i => word.testBit (sourceIndex i).val

theorem pointZero : pointWord (fun _ : Fin rows => false) = 0 := by
  have eq : encodePoint (fun _ : Fin rows => false) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encodeBit _ ⟨i, hi⟩]
    simp
  simp [pointWord, eq]

theorem relabelZero (sourceIndex : Fin rows → Fin rows) : relabel sourceIndex 0 = 0 := by
  simpa [relabel] using (pointZero (rows := rows))

theorem relabelAnd (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a &&& b) = relabel sourceIndex a &&& relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_and, pointWord, encodeAnd, BitVec.toNat_and]

theorem relabelOr (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a ||| b) = relabel sourceIndex a ||| relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_or, pointWord, encodeOr, BitVec.toNat_or]

theorem relabelXor (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a ^^^ b) = relabel sourceIndex a ^^^ relabel sourceIndex b := by
  have eq : encodePoint (fun i => (a ^^^ b).testBit (sourceIndex i).val) =
      encodePoint (fun i => a.testBit (sourceIndex i).val) ^^^
      encodePoint (fun i => b.testBit (sourceIndex i).val) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_xor, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
    exact Nat.testBit_xor ..
  simpa only [relabel, pointWord, BitVec.toNat_xor] using congrArg BitVec.toNat eq

theorem relabelBit (sourceIndex : Fin rows → Fin rows) (word : Nat) (i : Fin rows) :
    (relabel sourceIndex word).testBit i.val = word.testBit (sourceIndex i).val :=
  encodeBit _ i

theorem relabelInj (sourceIndex : Fin rows → Fin rows) (onto : Function.Surjective sourceIndex)
    {a b : Nat} (ba : Masked (fullMask rows) a) (bb : Masked (fullMask rows) b)
    (eq : relabel sourceIndex a = relabel sourceIndex b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · obtain ⟨j, h⟩ := onto ⟨i, inside⟩
    have bit := congrArg (fun w : Nat => w.testBit j.val) eq
    simpa only [relabelBit, h] using bit
  · have ea := congrArg (fun w : Nat => w.testBit i) ba
    have eb := congrArg (fun w : Nat => w.testBit i) bb
    simp only [Nat.testBit_and, fullMask, Nat.testBit_two_pow_sub_one, inside, decide_false,
      Bool.and_false] at ea eb
    rw [← ea, ← eb]

theorem kw_step (goal : Nat) (D D' : Finset Nat) (u v w : ℕ) (c : ℕ → ℕ → Bool) (f : ℕ → ℕ → ℕ)
    (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v) (huD : u ∉ D') (hvD : v ∉ D')
    (hsub : ∀ x ∈ D', x ≠ w → x ∈ D)
    (hf : ∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ D' ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false)
    (hr : ∀ e i e' i', goal.testBit e = true → goal.testBit e' = true → goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)
    (hcu : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = true →
      u.testBit e = true ∧ u.testBit i = false)
    (hcv : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = false →
      v.testBit e = true ∧ v.testBit i = false)
    (hc : ∀ e i e' i', c e i = c e' i' → c e i' = c e i) :
    ∃ g : ℕ → ℕ → ℕ,
      (∀ e i, goal.testBit e = true → goal.testBit i = false →
        g e i ∈ D ∧ (g e i).testBit e = true ∧ (g e i).testBit i = false) ∧
      (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true → goal.testBit i = false → goal.testBit i' = false → g e i = g e' i' → g e i' = g e i) := by
  have hg : ∀ e i, goal.testBit e = true → goal.testBit i = false → f e i = w →
      ((if f e i = w then (cond (c e i) u v) else f e i) = u ∧ c e i = true) ∨
      ((if f e i = w then (cond (c e i) u v) else f e i) = v ∧ c e i = false) := by
    intro e i _ _ h
    rw [ite_eq_left (h)]
    cases c e i
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  refine ⟨fun e i => if f e i = w then (cond (c e i) u v) else f e i, ?_, ?_⟩
  · intro e i he hi
    obtain ⟨h1, h2, h3⟩ := hf e i he hi
    show (if f e i = w then (cond (c e i) u v) else f e i) ∈ D ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit e = true ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit i = false
    by_cases hw : f e i = w
    · rw [hw] at h2 h3
      rcases hg e i he hi hw with ⟨hx, hcc⟩ | ⟨hx, hcc⟩
      · rw [hx]; exact ⟨hu, hcu e i h2 h3 hcc⟩
      · rw [hx]; exact ⟨hv, hcv e i h2 h3 hcc⟩
    · rw [ite_eq_right (hw)]; exact ⟨hsub _ h1 hw, h2, h3⟩
  · intro e i e' i' he he' hi hi' heq
    show (if f e i' = w then (cond (c e i') u v) else f e i') =
      (if f e i = w then (cond (c e i) u v) else f e i)
    have heq' : (if f e i = w then (cond (c e i) u v) else f e i) =
      (if f e' i' = w then (cond (c e' i') u v) else f e' i') := heq
    by_cases h1 : f e i = w
    · by_cases h2 : f e' i' = w
      · have h3 : f e i' = w := (hr e i e' i' he he' hi hi' (h1.trans h2.symm)).trans h1
        have hcc : c e i = c e' i' := by
          rcases hg e i he hi h1 with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;>
            rcases hg e' i' he' hi' h2 with ⟨hy, hy'⟩ | ⟨hy, hy'⟩
          · rw [hx', hy']
          · exact absurd (hx.symm.trans (heq'.trans hy)) huv
          · exact absurd (hy.symm.trans (heq'.symm.trans hx)) huv
          · rw [hx', hy']
        rw [ite_eq_left (h3), ite_eq_left (h1), hc e i e' i' hcc]
      · exfalso
        rw [ite_eq_right (h2)] at heq'
        have hm := (hf e' i' he' hi').1
        rcases hg e i he hi h1 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, heq']; exact hm)
        · exact hvD (by rw [← hx, heq']; exact hm)
    · by_cases h2 : f e' i' = w
      · exfalso
        rw [ite_eq_right (h1)] at heq'
        have hm := (hf e i he hi).1
        rcases hg e' i' he' hi' h2 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, ← heq']; exact hm)
        · exact hvD (by rw [← hx, ← heq']; exact hm)
      · have h1n : (if f e i = w then (cond (c e i) u v) else f e i) = f e i := ite_eq_right h1
        have h2n : (if f e' i' = w then (cond (c e' i') u v) else f e' i') = f e' i' := ite_eq_right h2
        rw [h1n, h2n] at heq'
        have h3 := hr e i e' i' he he' hi hi' heq'
        have h3n : ¬ f e i' = w := by rw [h3]; exact h1
        rw [h1n, ite_eq_right (h3n)]
        exact h3

theorem and_cu (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (_h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_and] at h1
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem and_cv (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_and] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem or_cu (u v e i : ℕ) (_h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_or] at h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem or_cv (u v e i : ℕ) (h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_or] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

def KWPartition (goal : Nat) (ws : Finset Nat) : Prop :=
  ∃ f : Nat → Nat → Nat,
    (∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ ws ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false) ∧
    (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true →
      goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)

theorem kwFromLive {mask goal : Nat} {k : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k 0 S) (tight : S.card = k + 1) : KWPartition goal S := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    subst S
    exact ⟨fun _ _ => goal, fun _ _ hp hn => ⟨by simp, hp, hn⟩, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, eq, _⟩ | ⟨U, a, b, op, rfl, pa, pb, ab, fresh, tail⟩
    · omega
    let w := binWord op a b
    have wU : w ∉ U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have wA : w ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
    have wB : w ≠ b := fun eq => fresh (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl eq)))
    have tailSize := (liveWordSize tail).2
    change (insert w U).card + 0 ≤ k + 1 at tailSize
    rw [Finset.card_insert_of_notMem wU] at tailSize
    have paCard := Finset.card_insert_le a (insert b U)
    have pbCard := Finset.card_insert_le b U
    have aU : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h)] at tight
      omega
    have bU : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight
      have := Finset.card_insert_le a U
      omega
    obtain ⟨f, hf, hr⟩ := ih tail (by
      change (insert w U).card = k + 1
      rw [Finset.card_insert_of_notMem wU]
      omega)
    have keepA : a ∉ insert w U := by simp [wA.symm, aU]
    have keepB : b ∉ insert w U := by simp [wB.symm, bU]
    have other : ∀ x ∈ insert w U, x ≠ w → x ∈ insert a (insert b U) := by
      intro x hx hn
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((Finset.mem_insert.mp hx).resolve_left hn))
    have ha : a ∈ insert a (insert b U) := Finset.mem_insert_self ..
    have hb : b ∈ insert a (insert b U) := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
    cases op
    · exact kw_step goal _ _ a b w (fun _ i => !(a.testBit i)) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => and_cu a b e i h1 h2 h3) (fun e i h1 h2 h3 => and_cv a b e i h1 h2 h3)
        (fun _ _ _ _ h => h.symm)
    · exact kw_step goal _ _ a b w (fun e _ => a.testBit e) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => or_cu a b e i h1 h2 h3) (fun e i h1 h2 h3 => or_cv a b e i h1 h2 h3)
        (fun _ _ _ _ _ => rfl)

theorem liveDirected {mask goal : Nat} {k : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k 0 S) {p n : Nat}
    (hp : goal.testBit p = true) (hn : goal.testBit n = false) :
    ∃ w ∈ S, w.testBit p = true ∧ w.testBit n = false := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_,rfl,_⟩ := live
    exact ⟨goal, by simp, hp, hn⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, ueq, _⟩ | ⟨U,a,b,op,rfl,pa,pb,ab,fresh,tail⟩
    · omega
    obtain ⟨w, hw, wp, wn⟩ := ih tail
    rcases Finset.mem_insert.mp hw with eq | hU
    · subst w
      cases op
      · by_cases ha : a.testBit n = false
        · exact ⟨a, Finset.mem_insert_self .., and_cu a b p n wp wn (by simp [ha])⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            and_cv a b p n wp wn (by cases h : a.testBit n <;> simp_all)⟩
      · by_cases ha : a.testBit p = true
        · exact ⟨a, Finset.mem_insert_self .., or_cu a b p n wp wn ha⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            or_cv a b p n wp wn (by cases h : a.testBit p <;> simp_all)⟩
    · exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU),wp,wn⟩

namespace PackedRect

theorem tb4095 (i : ℕ) : (4095 : ℕ).testBit i = decide (i < 12) := by
  have e : (4095 : ℕ) = 2 ^ 12 - 1 := by norm_num
  rw [e, Nat.testBit_two_pow_sub_one]

def tb (w e : ℕ) : Bool := !(Nat.beq (Nat.land (Nat.shiftRight w e) 1) 0)

theorem tb_eq (w e : ℕ) : tb w e = w.testBit e := by
  have h : Nat.land (Nat.shiftRight w e) 1 = 1 &&& (w >>> e) := Nat.and_comm _ _
  unfold tb Nat.testBit
  rw [h]
  generalize (1 &&& w >>> e) = X
  cases X <;> rfl

def rect (x J : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => Nat.lor (cond (tb x e) (Nat.shiftLeft J (Nat.mul 12 e)) 0) (rect x J e)

def rectW (x : ℕ) : ℕ := rect x (Nat.xor (Nat.shiftRight x 12) 4095) 12

theorem rect_tb (x J i : ℕ) (hJ : J.testBit i = true) : ∀ n e : ℕ, e < n → x.testBit e = true →
    (rect x J n).testBit (12 * e + i) = true := by
  intro n
  induction n with
  | zero => intro e he; omega
  | succ n ih =>
    intro e he hx
    show ((cond (tb x n) (J <<< (12 * n)) 0) ||| rect x J n).testBit (12 * e + i) = true
    rw [Nat.testBit_or]
    by_cases hen : e = n
    · subst hen
      rw [tb_eq, hx]
      simp [Nat.testBit_shiftLeft, hJ]
    · rw [ih e (by omega) hx]
      simp

theorem rectW_tb (x e i : ℕ) (he : e < 12) (hi : i < 12) (h1 : x.testBit e = true)
    (h2 : x.testBit (12 + i) = false) : (rectW x).testBit (12 * e + i) = true := by
  apply rect_tb _ _ _ _ 12 e he h1
  show ((x >>> 12) ^^^ 4095).testBit i = true
  rw [Nat.testBit_xor, Nat.testBit_shiftRight, h2, tb4095]
  simp [hi]

def full : ℕ := 22300745198530623141535718272648361505980415

theorem full_eq : full = 2 ^ 144 - 1 := by norm_num [full]

theorem tb_land (a b q : ℕ) : (Nat.land a b).testBit q = (a.testBit q && b.testBit q) :=
  Nat.testBit_and a b q

theorem tb_lor (a b q : ℕ) : (Nat.lor a b).testBit q = (a.testBit q || b.testBit q) :=
  Nat.testBit_or a b q

theorem tb_xor (a b q : ℕ) : (Nat.xor a b).testBit q = Bool.xor (a.testBit q) (b.testBit q) :=
  Nat.testBit_xor a b q

theorem full_tb (q : ℕ) : full.testBit q = decide (q < 144) := by
  rw [full_eq, Nat.testBit_two_pow_sub_one]

theorem land_sub (h a : ℕ) (H : ∀ q, h.testBit q = true → a.testBit q = true) :
    Nat.land h a = h := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land]
  cases hh : h.testBit q
  · rfl
  · rw [H q hh]; rfl

theorem land_disj (a h : ℕ) (H : ∀ q, a.testBit q = true → h.testBit q = true → False) :
    Nat.land a h = 0 := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land, Nat.zero_testBit]
  cases ha : a.testBit q
  · rfl
  · cases hh : h.testBit q
    · rfl
    · exact (H q ha hh).elim

def orS (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftRight x s)

def orSL (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftLeft x s)

theorem orS_tb (x s q : ℕ) : (orS x s).testBit q = (x.testBit q || x.testBit (s + q)) := by
  show (x ||| x >>> s).testBit q = _
  rw [Nat.testBit_or, Nat.testBit_shiftRight]

theorem orSL_tb (x s q : ℕ) :
    (orSL x s).testBit q = (x.testBit q || (decide (s ≤ q) && x.testBit (q - s))) := by
  show (x ||| x <<< s).testBit q = _
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]

theorem orS_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ p.testBit (k * j + q) = true) (q : ℕ)
    (h : (orS x (k * s)).testBit q = true) : ∃ j, j < n + s ∧ p.testBit (k * j + q) = true := by
  rw [orS_tb, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨j, hj, hp⟩ := hx q h
    exact ⟨j, by omega, hp⟩
  · obtain ⟨j, hj, hp⟩ := hx _ h
    refine ⟨j + s, by omega, ?_⟩
    rw [Nat.mul_add, Nat.add_assoc]; exact hp

theorem orSL_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true)
    (q : ℕ) (h : (orSL x (k * s)).testBit q = true) :
    ∃ j, j < n + s ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true := by
  rw [orSL_tb, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨hs, h⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx q h
    exact ⟨j, by omega, hq, hp⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx _ h
    have e : q - k * (j + s) = q - k * s - k * j := by rw [Nat.mul_add]; omega
    refine ⟨j + s, by omega, ?_, ?_⟩
    · rw [Nat.mul_add]; omega
    · rw [e]; exact hp

def rowM : ℕ := 5445847423328601499764522166702896582657

theorem rowM_tb (q : ℕ) (h : rowM.testBit q = true) : q < 144 ∧ q % 12 = 0 := by
  have hlt : q < 144 := by
    by_contra hq
    have h0 : rowM.testBit q = false := by
      apply Nat.testBit_lt_two_pow
      have h1 : rowM < 2 ^ 144 := by norm_num [rowM]
      have h2 : (2 : ℕ) ^ 144 ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [h0] at h
    exact Bool.noConfusion h
  have hall : ∀ q : ℕ, q < 144 → rowM.testBit q = true → q % 12 = 0 := by decide +kernel
  exact ⟨hlt, hall q hlt h⟩

def rowsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 6) 3) 1) 1) rowM

def colsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 96) 48) 24) 12) 4095

def hullC (p : ℕ) : ℕ :=
  Nat.land (orSL (orSL (orSL (orSL (rowsOf p) 6) 3) 1) 1)
    (orSL (orSL (orSL (orSL (colsOf p) 96) 48) 24) 12)

def hull (p : ℕ) : ℕ := hullC (Nat.land p full)

theorem rowsOf_tb (p q : ℕ) (h : (rowsOf p).testBit q = true) :
    (q < 144 ∧ q % 12 = 0) ∧ ∃ j, j < 12 ∧ p.testBit (j + q) = true := by
  unfold rowsOf at h
  rw [tb_land, Bool.and_eq_true] at h
  refine ⟨rowM_tb q h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (1 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 1 p _ 1 6 h0
  have h2 := orS_ex 1 p _ _ 3 h1
  have h3 := orS_ex 1 p _ _ 1 h2
  have h4 := orS_ex 1 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, by simpa using hp⟩

theorem colsOf_tb (p q : ℕ) (h : (colsOf p).testBit q = true) :
    q < 12 ∧ ∃ j, j < 16 ∧ p.testBit (12 * j + q) = true := by
  unfold colsOf at h
  rw [tb_land, Bool.and_eq_true, tb4095, decide_eq_true_eq] at h
  refine ⟨h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (12 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 12 p _ 1 8 h0
  have h2 := orS_ex 12 p _ _ 4 h1
  have h3 := orS_ex 12 p _ _ 2 h2
  have h4 := orS_ex 12 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, hp⟩

theorem hullC_spec (p : ℕ) (hp : ∀ q, p.testBit q = true → q < 144) (q : ℕ)
    (h : (hullC p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  unfold hullC at h
  rw [tb_land, Bool.and_eq_true] at h
  obtain ⟨hR, hC⟩ := h
  have r0 : ∀ q, (rowsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 1 * j ≤ q ∧ (rowsOf p).testBit (q - 1 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have r1 := orSL_ex 1 (rowsOf p) _ 1 6 r0
  have r2 := orSL_ex 1 (rowsOf p) _ _ 3 r1
  have r3 := orSL_ex 1 (rowsOf p) _ _ 1 r2
  have r4 := orSL_ex 1 (rowsOf p) _ _ 1 r3
  obtain ⟨j, hj, hjq, hr⟩ := r4 q hR
  obtain ⟨⟨hb, hm⟩, i, hi, hpi⟩ := rowsOf_tb p _ hr
  have c0 : ∀ q, (colsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 12 * j ≤ q ∧ (colsOf p).testBit (q - 12 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have c1 := orSL_ex 12 (colsOf p) _ 1 8 c0
  have c2 := orSL_ex 12 (colsOf p) _ _ 4 c1
  have c3 := orSL_ex 12 (colsOf p) _ _ 2 c2
  have c4 := orSL_ex 12 (colsOf p) _ _ 1 c3
  obtain ⟨j', hj', hjq', hc⟩ := c4 q hC
  obtain ⟨hlt, e', he', hpe⟩ := colsOf_tb p _ hc
  have e1 : i + (q - 1 * j) = 12 * (q / 12) + i := by omega
  have e2 : q - 12 * j' = q % 12 := by omega
  rw [e1] at hpi
  rw [e2] at hpe
  have hb' := hp _ hpe
  exact ⟨by omega, i, e', hi, by omega, hpi, hpe⟩

theorem hull_spec (p q : ℕ) (h : (hull p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  have hp : ∀ q, (Nat.land p full).testBit q = true → q < 144 := by
    intro q hq
    rw [tb_land, full_tb, Bool.and_eq_true, decide_eq_true_eq] at hq
    exact hq.2
  obtain ⟨h1, i, e', hi, he, ha, hb⟩ := hullC_spec _ hp q h
  rw [tb_land, Bool.and_eq_true] at ha hb
  exact ⟨h1, i, e', hi, he, ha.1, hb.1⟩

def tw : List ℕ → ℕ → ℕ → ℕ
  | [], _, t => t
  | a :: l, o, t => tw l (Nat.lor o a) (Nat.lor t (Nat.land o a))

def priv (t a : ℕ) : ℕ := hull (Nat.land a (Nat.xor t full))

def hullsOK (t : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: l, acc => Nat.beq (Nat.land (priv t a) a) (priv t a) &&
      (Nat.beq (Nat.land acc (priv t a)) 0 && hullsOK t l (Nat.lor acc (priv t a)))

def avOK1 (as : List ℕ) : Bool := hullsOK (tw as 0 0) as 0

def rectOK1 (l : List ℕ) : Bool := avOK1 (l.map rectW)

def IsRect (R : ℕ → Prop) : Prop :=
  ∀ e i e' i' : ℕ, e < 12 → i < 12 → e' < 12 → i' < 12 →
    R (12 * e + i) → R (12 * e' + i') → R (12 * e + i')

def Part (zs : List ((ℕ → Prop) × ℕ)) : Prop :=
  (∀ z ∈ zs, IsRect z.1) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → q < 144) ∧
  (zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False)) ∧
  (∀ q, q < 144 → ∃ z ∈ zs, z.1 q) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true)

theorem Part.rect {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, IsRect z.1 := h.1

theorem Part.bnd {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, ∀ q, z.1 q → q < 144 := h.2.1

theorem Part.disj {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) := h.2.2.1

theorem Part.cov {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ q, q < 144 → ∃ z ∈ zs, z.1 q := h.2.2.2.1

theorem Part.sub {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true := h.2.2.2.2

theorem pw_forall {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) :
    ∀ l : List α, l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b := by
  intro l
  induction l with
  | nil => intro _ a ha; simp at ha
  | cons x l ih =>
    intro h a ha b hb hab
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with ha' | ha'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab
      · rw [ha']; exact h.1 b hb'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · rw [hb']; exact hs _ _ (h.1 a ha')
      · exact ih h.2 a ha' b hb' hab

theorem tw_spec (q : ℕ) : ∀ (as : List ℕ) (o t : ℕ), (tw as o t).testBit q = false →
    t.testBit q = false ∧ (o.testBit q = true → ∀ a ∈ as, a.testBit q = false) ∧
    as.Pairwise (fun a b => ¬ (a.testBit q = true ∧ b.testBit q = true)) := by
  intro as
  induction as with
  | nil => intro o t h; exact ⟨h, fun _ a ha => by simp at ha, List.Pairwise.nil⟩
  | cons a l ih =>
    intro o t h
    obtain ⟨h1, h2, h3⟩ := ih (Nat.lor o a) (Nat.lor t (Nat.land o a)) h
    rw [tb_lor, Bool.or_eq_false_iff, tb_land] at h1
    refine ⟨h1.1, ?_, ?_⟩
    · intro ho b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · have h4 := h1.2
        rw [ho] at h4
        simpa using h4
      · exact h2 (by rw [tb_lor, ho]; rfl) b hb
    · refine List.pairwise_cons.mpr ⟨?_, h3⟩
      intro b hb hab
      have h4 := h2 (by rw [tb_lor, hab.1]; simp) b hb
      rw [h4] at hab
      exact Bool.noConfusion hab.2

theorem priv_in {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) : ∀ z ∈ zs, ∀ q,
    (priv (tw (zs.map Prod.snd) 0 0) z.2).testBit q = true → z.1 q := by
  intro z hz q hq
  obtain ⟨hq144, i, e', hi, he', ha, hb⟩ := hull_spec _ q hq
  have key : ∀ x, x < 144 →
      (Nat.land z.2 (Nat.xor (tw (zs.map Prod.snd) 0 0) full)).testBit x = true → z.1 x := by
    intro x hx hbit
    rw [tb_land, tb_xor, full_tb, Bool.and_eq_true] at hbit
    obtain ⟨hzx, ht⟩ := hbit
    have ht' : (tw (zs.map Prod.snd) 0 0).testBit x = false := by simpa [hx] using ht
    obtain ⟨_, _, hpw⟩ := tw_spec x _ 0 0 ht'
    rw [List.pairwise_map] at hpw
    obtain ⟨z', hz', hzq⟩ := hP.cov x hx
    by_cases hzz : z' = z
    · rw [← hzz]; exact hzq
    · exfalso
      exact pw_forall (fun a b h h' => h ⟨h'.2, h'.1⟩) zs hpw z' hz' z hz hzz
        ⟨hP.sub z' hz' x hzq, hzx⟩
  have h1 := key _ (by omega) ha
  have h2 := key _ (by omega) hb
  have h3 := hP.rect z hz (q / 12) i e' (q % 12) (by omega) hi he' (Nat.mod_lt _ (by norm_num))
    h1 h2
  rwa [Nat.div_add_mod] at h3

theorem hullsOK_sound (t : ℕ) : ∀ (zs : List ((ℕ → Prop) × ℕ)) (acc : ℕ),
    (∀ z ∈ zs, ∀ q, (priv t z.2).testBit q = true → z.1 q) →
    (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true) →
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) →
    (∀ q, acc.testBit q = true → ∀ z ∈ zs, ¬ z.1 q) →
    hullsOK t (zs.map Prod.snd) acc = true := by
  intro zs
  induction zs with
  | nil => intros; rfl
  | cons z zs ih =>
    intro acc hh hs hd ha
    rw [List.pairwise_cons] at hd
    have hz := hh z List.mem_cons_self
    have e1 := land_sub _ _ (fun q hq => hs z List.mem_cons_self q (hz q hq))
    have e2 := land_disj acc (priv t z.2) (fun q h1 h2 => ha q h1 z List.mem_cons_self (hz q h2))
    have e3 := ih (Nat.lor acc (priv t z.2)) (fun z' hz' => hh z' (List.mem_cons_of_mem _ hz'))
      (fun z' hz' => hs z' (List.mem_cons_of_mem _ hz')) hd.2 (fun q hq z' hz' hz'q => by
        rw [tb_lor, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · exact ha q hq z' (List.mem_cons_of_mem _ hz') hz'q
        · exact hd.1 z' hz' q (hz q hq) hz'q)
    show (Nat.beq (Nat.land (priv t z.2) z.2) (priv t z.2) &&
      (Nat.beq (Nat.land acc (priv t z.2)) 0 &&
        hullsOK t (zs.map Prod.snd) (Nat.lor acc (priv t z.2)))) = true
    rw [e1, e2, e3, Nat.beq_refl]
    rfl

theorem avOK1_sound {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) :
    avOK1 (zs.map Prod.snd) = true :=
  hullsOK_sound _ zs 0 (priv_in hP) hP.sub hP.disj (fun q hq => by simp at hq)

end PackedRect

def witnessWord (w : (Nat × Nat × Nat)) : Nat := w.1

def essentialB (mask target : Nat) (stock : List Nat) (entry : (Nat × Nat × Nat)) : Bool :=
  let (w,p,n) := entry
  mask.testBit p && mask.testBit n && target.testBit p && !target.testBit n &&
    (w.testBit p != w.testBit n) &&
    stock.all (fun x => x == w || x.testBit p == x.testBit n)

theorem essentialRequired {stock : List Nat} {entry : (Nat × Nat × Nat)} {S : Finset Nat} {k t : Nat}
    (ok : essentialB mask target stock entry = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k t S) :
    witnessWord entry ∈ S := by
  obtain ⟨w,p,n⟩ := entry
  simp only [essentialB, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨mp,mn⟩,tp⟩,tn⟩,unequal⟩,rest⟩ := ok
  by_contra no
  have all : ∀ x ∈ S, AgreesAt p n x := by
    intro x hx
    have h := List.all_eq_true.mp rest x (sub x hx)
    have hw : x ≠ w := fun e => no (by simpa [witnessWord, e] using hx)
    simpa [hw, AgreesAt] using h
  have agree := liveAgrees live (mp.trans mn.symm) all
  have falseBit : target.testBit n = false := by simpa using tn
  simp [AgreesAt, tp, falseBit] at agree

def DagAuto (mask goal : Nat) (select : Fin rows → Fin rows) : Prop :=
  Function.Surjective select ∧ relabel select mask = mask ∧ relabel select goal = goal

def mixStep (m : (List (Nat × Nat) × List (Nat × Nat))) (w : Nat) : Nat :=
  let left := List.rec 0 (fun (part,n) _ acc => ((w &&& part) <<< n) ||| acc) m.1
  let right := List.rec 0 (fun (part,n) _ acc => ((w &&& part) >>> n) ||| acc) m.2
  left ||| right

def mixMove (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (w : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) id
    (fun step _ next w => next (mixStep step w)) move) w

theorem maskedBelow {mask w : Nat} (bm : Masked (fullMask rows) mask)
    (bw : Masked mask w) : Masked (fullMask rows) w := by
  unfold Masked at *
  rw [← bw, Nat.land_assoc, bm, bw]

theorem liveMaskedImage {mask goal : Nat} {select : Fin rows → Fin rows}
    (auto : DagAuto mask goal select) (maskBounds : Masked (fullMask rows) mask)
    {k t : Nat} {S : Finset Nat} (live : LiveWord mask goal k t S)
    (masked : ∀ w ∈ S, Masked mask w) :
    LiveWord mask goal k t (S.image (relabel select)) := by
  let f := relabel select
  have hmask : f mask = mask := auto.2.1
  have inj {a b : Nat} (ma : Masked mask a) (mb : Masked mask b) :
      f a = f b → a = b :=
    relabelInj select auto.1 (maskedBelow maskBounds ma) (maskedBelow maskBounds mb)
  have proper {a : Nat} (ma : Masked mask a) (ha : properWord mask a) :
      properWord mask (f a) := by
    exact ⟨fun eq => ha.1 (inj ma (by simp [Masked]) (eq.trans (relabelZero select).symm)),
      fun eq => ha.2 (inj ma (by simp [Masked]) (eq.trans hmask.symm))⟩
  have freshImage {S : Finset Nat} {v : Nat} (hv : v ∉ S) (mv : Masked mask v)
      (ms : ∀ w ∈ S, Masked mask w) : f v ∉ S.image f := by
    intro hw
    obtain ⟨w,hs,eq⟩ := Finset.mem_image.mp hw
    exact hv (inj (ms w hs) mv eq ▸ hs)
  induction live using LiveWord.ind with
  | stop hp =>
    rw [Finset.image_singleton, auto.2.2]
    exact LiveWord.stop hp
  | @unary k t U a ha fresh tail ih =>
    let v := mask ^^^ a
    have ma := masked a (Finset.mem_insert_self ..)
    have mv : Masked mask v := by
      apply maskedGate (bank := [a]) (by simpa using ma)
      exact Or.inl ⟨a, Or.inr (Or.inr (by simp)), rfl⟩
    have hnew : ∀ w ∈ insert v U, Masked mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem hU)
    have fve : f v = mask ^^^ f a := by
      change relabel select (mask ^^^ a) = _
      rw [relabelXor, auto.2.1]
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) (t+1) ((insert a U).image f)
    rw [Finset.image_insert] at ht hf
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht hf
    rw [Finset.image_insert]
    exact LiveWord.unary (proper ma ha) hf ht
  | @binary k t U a b op pa pb ab fresh tail ih =>
    let v := binWord op a b
    have ma := masked a (Finset.mem_insert_self ..)
    have mb := masked b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have mv : Masked mask v := by
      apply maskedGate (bank := [a,b]) (by simpa using And.intro ma mb)
      exact Or.inr ⟨a,b,Or.inr (Or.inr (by simp)),Or.inr (Or.inr (by simp)),by
        cases op <;> simp [v, binWord]⟩
    have hnew : ∀ w ∈ insert v U, Masked mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU))
    have fve : f v = binWord op (f a) (f b) := by
      cases op
      · exact relabelAnd ..
      · exact relabelOr ..
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) t ((insert a (insert b U)).image f)
    rw [Finset.image_insert] at ht
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht
    rw [Finset.image_insert, Finset.image_insert, fve] at hf
    rw [Finset.image_insert, Finset.image_insert]
    exact LiveWord.binary (proper ma pa) (proper mb pb) (fun h => ab (inj ma mb h)) hf ht

def dagMoveWords (m : (List (List (Nat × Nat) × List (Nat × Nat)))) (ws : List Nat) : List Nat :=
  List.rec [] (fun w _ next => insertWord (mixMove m w) next) ws

theorem dagMoveSet {m : (List (List (Nat × Nat) × List (Nat × Nat)))} {ws : List Nat} {select : Fin rows → Fin rows}
    (agree : ∀ w ∈ ws, mixMove m w = relabel select w) :
    (dagMoveWords m ws).toFinset = ws.toFinset.image (relabel select) := by
  induction ws with
  | nil => simp [dagMoveWords]
  | cons w ws ih =>
    change (insertWord (mixMove m w) (dagMoveWords m ws)).toFinset = _
    rw [insertWordSet, ih (fun w hw => agree _ (List.mem_cons_of_mem _ hw)),
      agree _ List.mem_cons_self, List.toFinset_cons, Finset.image_insert]

def chartRow (chart : ({ rows : List Nat // rows.length = 24 })) (i : Nat) : Nat :=
  chart.val.getD i 0

def chartBits (w : Nat) (rows : List Nat) : Nat :=
  List.rec 0 (fun r _ packed => ((w >>> r) &&& 1) ||| (packed <<< 1)) rows

theorem chartBitsBit (w : Nat) (rows : List Nat) (i : Nat) (hi : i < rows.length) :
    (chartBits w rows).testBit i = w.testBit (rows.getD i 0) := by
  induction rows generalizing i with
  | nil => simp at hi
  | cons row rows ih =>
    change (((w >>> row) &&& 1) ||| (chartBits w rows <<< 1)).testBit i = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have lt : i < rows.length := by simpa using hi
      simp [ih i lt, Nat.testBit_succ]

def chartWord (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) : Nat := chartBits w chart.val

def ChartOK (goal : Nat) (chart : ({ rows : List Nat // rows.length = 24 })) : Prop :=
  (∀ i : Fin 12, goal.testBit (chartRow chart i.val) = true) ∧
  (∀ i : Fin 12, goal.testBit (chartRow chart (12+i.val)) = false)

def chartCheck (goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) : Bool :=
  chart.all fun c => @decide (ChartOK goal c) (by unfold ChartOK; infer_instance)

theorem chartOfCheck {goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    (ok : chartCheck goal chart = true) (c : ({ rows : List Nat // rows.length = 24 })) (eq : chart = some c) :
    ChartOK goal c := by
  subst chart
  unfold ChartOK
  exact of_decide_eq_true ok

theorem chartWordBit (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) {i : Nat} (hi : i < 24) :
    (chartWord chart w).testBit i = w.testBit (chartRow chart i) := by
  exact chartBitsBit w chart.val i (by rw [chart.property]; exact hi)

theorem chartPos {goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} (ok : ChartOK goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (chartRow chart i) = true := ok.1 ⟨i,hi⟩

theorem chartNeg {goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} (ok : ChartOK goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (chartRow chart (12+i)) = false := ok.2 ⟨i,hi⟩

theorem chartRectangles {goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat}
    (ok : ChartOK goal chart) (nd : ws.Nodup) (kw : KWPartition goal ws.toFinset) :
    PackedRect.rectOK1 (ws.map (chartWord chart)) = true := by
  obtain ⟨f, good, rectangle⟩ := kw
  let label := fun p n => f (chartRow chart p) (chartRow chart (12+n))
  let part := fun w => ((fun q : Nat => q < 144 ∧ label (q/12) (q % 12) = w),
    PackedRect.rectW (chartWord chart w))
  have partition : PackedRect.Part (ws.map part) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro z hz
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      intro p n p' n' hp hn hp' hn' h h'
      have divmod (a b : Nat) (lt : b < 12) :
          (12*a+b)/12 = a ∧ (12*a+b)%12 = b := by omega
      have h1 := h.2
      have h2 := h'.2
      rw [(divmod p n hn).1, (divmod p n hn).2] at h1
      rw [(divmod p' n' hn').1, (divmod p' n' hn').2] at h2
      refine ⟨by omega,?_⟩
      rw [(divmod p n' hn').1, (divmod p n' hn').2]
      exact (rectangle _ _ _ _ (chartPos ok hp) (chartPos ok hp') (chartNeg ok hn)
        (chartNeg ok hn') (h1.trans h2.symm)).trans h1
    · intro z hz q hq
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) nd
    · intro q hq
      have member := (good _ _ (chartPos ok (show q/12 < 12 by omega))
        (chartNeg ok (Nat.mod_lt q (by decide : 0 < 12)))).1
      exact ⟨_, List.mem_map.mpr ⟨_,List.mem_toFinset.mp member,rfl⟩,hq,rfl⟩
    · intro z hz q hq
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      obtain ⟨bound, same⟩ := hq
      have hp : q/12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt _ (by decide)
      have h := (good _ _ (chartPos ok hp) (chartNeg ok hn)).2
      change (label (q/12) (q % 12)).testBit (chartRow chart (q/12)) = true ∧
        (label (q/12) (q % 12)).testBit (chartRow chart (12+q % 12)) = false at h
      rw [same] at h
      have bit := PackedRect.rectW_tb (chartWord chart w) (q/12) (q % 12) hp hn
        ((chartWordBit chart w (by omega)).trans h.1)
        ((chartWordBit chart w (by omega)).trans h.2)
      rwa [Nat.div_add_mod] at bit
  have hw := PackedRect.avOK1_sound partition
  simpa only [PackedRect.rectOK1, List.map_map, Function.comp_def, part] using hw

theorem tightChart {goal mask : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat} {fuel : Nat}
    (ok : ChartOK goal chart) (tight : ws.length = fuel + 1)
    (viable : WordViable mask goal (fuel,ws,[])) : PackedRect.rectOK1 (ws.map (chartWord chart)) = true := by
  obtain ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel at cap
  have card := (liveWordSize live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change (ws : List Nat).length + t ≤ k + 1 at card
  have ht : t = 0 := by omega
  have hk : ws.toFinset.card = k + 1 := by
    have q : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    omega
  subst t
  exact chartRectangles ok nd (kwFromLive live hk)

def dagForceWord {α : Type} (word : Nat) (cont : Nat → α) : α :=
  Nat.rec (cont 0) (fun k _ => cont (k + 1)) word

theorem dagForceWordEq {α : Type} (word : Nat) (cont : Nat → α) :
    dagForceWord word cont = cont word := by cases word <;> rfl

def dagForceWords (words : List Nat) (cont : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => dagForceWord w (fun v => next (fun rest => k (v :: rest)))) words) cont

theorem dagForceWordsEq (words : List Nat) (cont : List Nat → Bool) :
    dagForceWords words cont = cont words := by
  induction words generalizing cont with
  | nil => rfl
  | cons w ws ih =>
    change dagForceWord w (fun v => dagForceWords ws (fun rest => cont (v :: rest))) = _
    rw [dagForceWordEq, ih]

def dagBoundCloses (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) : Bool :=
  let (mask, stock, lower, goal) := bound
  let (fuel, ws, history) := state
  (target &&& mask) == goal && goal != 0 && goal != mask &&
    dagForceWord (fuel - flatCount mask ws) (fun remaining =>
      if Nat.blt remaining lower then
        dagForceWords (recipeStart mask stock ws) (fun start =>
          if Nat.blt (start.length + remaining) lower then
            dagForceWords (recipeClosure mask stock history start) (fun needed =>
              if Nat.blt (needed.length + remaining) lower then
                dagForceWords (replayRecipes mask needed history.reverse stock) (fun replay =>
                  decide (replay.length + remaining < lower) &&
                    ws.all (fun w => availableB mask (replay ++ stock) (w &&& mask)))
              else false)
          else false)
      else false)

theorem dagBoundClosesEq (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) :
    dagBoundCloses target state bound = boundCloses target state bound := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨mask, stock, lower, goal⟩ := bound
  simp [dagBoundCloses, boundCloses, dagForceWordsEq, dagForceWordEq, Nat.blt_eq]

def dagKnownCloses (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => dagBoundCloses target state bound || later) bounds

theorem dagKnownClosesEq (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) :
    dagKnownCloses target bounds state = knownCloses target bounds state := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (dagBoundCloses target state bound || dagKnownCloses target bounds state) =
      (boundCloses target state bound || knownCloses target bounds state)
    rw [dagBoundClosesEq, ih]

def dagAllowedRoot (witnesses : List (Nat × Nat × Nat)) (ws : List Nat) : Bool :=
  witnesses.all (fun entry => ws.contains (witnessWord entry))

def dagTrace (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ previous j =>
      let (parent, token) := forest j
      if parent == 0 then
        if token < 2 ^ stock.length then some (rootState stock fuel token) else none
      else (previous (parent - 1)).bind (childState mask token)) (fuel + 1)) i

def dagRef (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) (links : (Nat → Nat → Option (Nat × Nat))) (parent token : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  match links parent token with
  | none => false
  | some (destination, auto) =>
    Nat.blt destination count &&
      match states destination with
      | none => false
      | some saved =>
        saved.1 == state.1 &&
          if auto == 0 then saved.2.1 == state.2.1
          else match moves[auto-1]? with
               | none => false
               | some m => saved.2.1 == dagMoveWords m state.2.1

def dagPartition (directed : Bool) (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      Nat.beq p 0 || Nat.beq n 0 ||
      dagForceWord (p &&& w) (fun up =>
        dagForceWord (n &&& w) (fun down =>
          rest up down &&
            dagForceWord (p ^^^ up) (fun offP =>
              dagForceWord (if directed then n else n ^^^ down) (rest offP))))) ws

theorem dagOffBits {v w : Nat} {i : Nat} (bit : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at bit
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at bit ⊢

theorem dagPartitionSound {directed : Bool} {ws : List Nat} {positive negative : Nat}
    (fail : dagPartition directed ws positive negative = false) :
    ∃ p n, positive.testBit p = true ∧ negative.testBit n = true ∧
      ∀ w ∈ ws, if directed then w.testBit p = true → w.testBit n = true
                  else w.testBit p = w.testBit n := by
  have nonempty {w : Nat} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! all
    apply hn
    apply Nat.eq_of_testBit_eq
    intro i
    simp [all i]
  induction ws generalizing positive negative with
  | nil =>
    change (Nat.beq positive 0 || Nat.beq negative 0) = false at fail
    simp only [Bool.or_eq_false_iff] at fail
    obtain ⟨p,hp⟩ := nonempty (w := positive) (fun eq => by simp [eq] at fail)
    obtain ⟨n,hn⟩ := nonempty (w := negative) (fun eq => by simp [eq] at fail)
    exact ⟨p,n,hp,hn,by simp⟩
  | cons w ws ih =>
    change (Nat.beq positive 0 || Nat.beq negative 0 ||
      dagForceWord (positive &&& w) (fun up =>
        dagForceWord (negative &&& w) (fun down =>
          dagPartition directed ws up down &&
            dagForceWord (positive ^^^ up) (fun offP =>
              dagForceWord (if directed then negative else negative ^^^ down)
                (dagPartition directed ws offP))))) = false at fail
    simp only [dagForceWordEq, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at fail
    rcases fail.2 with on | off
    · obtain ⟨p,n,hp,hn,agree⟩ := ih on
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p,n,hp.1,hn.1,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | tail
      · simp [hp.2, hn.2]
      · exact agree _ tail
    · obtain ⟨p,n,hp,hn,agree⟩ := ih off
      have hp' := dagOffBits hp
      cases mode : directed
      · have hn' : negative.testBit n = true ∧ w.testBit n = false := by
          apply dagOffBits
          simpa [mode] using hn
        refine ⟨p,n,hp'.1,hn'.1,?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · simp [hp'.2, hn'.2]
        · simpa [mode] using agree _ tail
      · have hn' : negative.testBit n = true := by simpa [mode] using hn
        refine ⟨p,n,hp'.1,hn',?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · simp [hp'.2]
        · simpa [mode] using agree _ tail

theorem dagPartitionLive {mask goal : Nat} {ws : List Nat} {k t : Nat} {directed : Bool}
    (goalMask : Masked mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) :
    dagPartition directed ws goal (mask ^^^ goal) = true := by
  by_contra fail
  have openPair : dagPartition directed ws goal (mask ^^^ goal) = false := by
    cases h : dagPartition directed ws goal (mask ^^^ goal) <;> simp_all
  obtain ⟨p,n,hp,hn,agree⟩ := dagPartitionSound openPair
  have pm := positiveInMask goalMask hp
  have nm : mask.testBit n = true ∧ goal.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have implied := fun ht : goal.testBit n = true => positiveInMask goalMask ht
    cases hm : mask.testBit n <;> cases ht : goal.testBit n <;> simp_all
  cases mode : directed with
  | false =>
    have same := liveAgrees live (pm.trans nm.1.symm) (fun w hw => by
      simpa [mode,AgreesAt] using agree w (List.mem_toFinset.mp hw))
    simp [AgreesAt, hp, nm.2] at same
  | true =>
    have ht := noNot mode
    subst t
    obtain ⟨w,hw,a,b⟩ := liveDirected live hp nm.2
    have same := agree w (List.mem_toFinset.mp hw)
    simp [mode, a, b] at same

def dagForceCache (tags : List (Nat × Nat)) (use : List (Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => (List (Nat × Nat) → Bool) → Bool) (fun k => k [])
    (fun tag _ next k =>
      dagForceWord tag.1 (fun up => dagForceWord tag.2 (fun down =>
        next (fun tail => k ((up,down)::tail))))) tags) use

theorem dagForceCacheEq (tags : List (Nat × Nat)) (use : List (Nat × Nat) → Bool) :
    dagForceCache tags use = use tags := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag rest ih =>
    obtain ⟨a,b⟩ := tag
    change dagForceWord a (fun up => dagForceWord b (fun down =>
      dagForceCache rest (fun tail => use ((up,down)::tail)))) = _
    simp only [dagForceWordEq, ih]

def dagSignalContrast (directed : Bool) (full : Nat) (tag : (Nat × Nat)) : Nat :=
  if directed then tag.1 &&& (tag.2 ^^^ full) else tag.1 ^^^ tag.2

def dagCountStep (acc : (Nat × Nat × Nat)) (column : Nat) : (Nat × Nat × Nat) :=
  (acc.1 ||| column, acc.2.1 ||| (acc.1 &&& column), acc.2.2 ||| (acc.2.1 &&& column))

def dagCountSigns (directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => ((Nat × Nat × Nat) → Bool) → Bool) (fun k => k (0,0,0))
    (fun tag _ more k =>
      dagForceWord (dagSignalContrast directed full tag) (fun column =>
        more (fun acc =>
          dagForceWord (acc.1 ||| column) (fun once =>
            dagForceWord (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
              dagForceWord (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => k (once,twice,thrice)))))))
    tags) use

theorem dagCountSignsEq (directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : dagCountSigns directed full tags use =
    use (tags.foldr (fun tag acc => dagCountStep acc (dagSignalContrast directed full tag)) (0,0,0)) := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag tags ih =>
    change dagForceWord (dagSignalContrast directed full tag) (fun column =>
      dagCountSigns directed full tags (fun acc =>
        dagForceWord (acc.1 ||| column) (fun once =>
          dagForceWord (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
            dagForceWord (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => use (once,twice,thrice)))))) = _
    simp only [dagForceWordEq, ih]
    rfl

def dagHighest (value : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ offset => offset)
    (fun i next w offset =>
      let shift := 1 <<< i
      dagForceWord (w >>> shift) (fun upper =>
        if Nat.beq upper 0 then next w offset else next upper (offset+shift))) 8) value 0

def dagSampleMiss (sample : (Nat × Nat)) (full : Nat) (normal tight : (Nat × Nat × Nat))
    (x y out : (Nat × Nat)) (directed : Bool) (op keep : Nat) : List Nat :=
  let counts := if directed then tight else normal
  let dx := if keep.testBit 0 then 0 else dagSignalContrast directed full x
  let dy := if op == 2 || keep.testBit 1 then 0 else dagSignalContrast directed full y
  let rest := counts.2.2 ||| (counts.2.1 ^^^ (counts.2.1 &&& dx &&& dy)) |||
    (counts.1 ^^^ (counts.1 &&& (dx ||| dy)))
  dagForceWord ((rest ||| dagSignalContrast directed full out) ^^^ full) (fun missing =>
    if Nat.beq missing 0 then [] else [unpack sample.1 18 (dagHighest missing)])

def dagPairReject (mask goal : Nat) (directed : Bool) (ws : List Nat) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    let p := code &&& 511
    let n := code >>> 9
    goal.testBit p && mask.testBit n && !goal.testBit n &&
      ws.all (fun w => if directed then !(w.testBit p) || w.testBit n
                       else w.testBit p == w.testBit n)

theorem dagPairsOpen {mask goal : Nat} {ws : List Nat} {pairs : List Nat} {k t : Nat} {directed : Bool}
    (masked : Masked mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) : dagPairReject mask goal directed ws pairs = false := by
  apply Bool.eq_false_iff.mpr
  intro close
  obtain ⟨code,_,check⟩ := List.any_eq_true.mp close
  simp only [Bool.and_eq_true, Bool.not_eq_true, List.all_eq_true] at check
  obtain ⟨⟨⟨hp, mn⟩, hn⟩, bank⟩ := check
  have neg : goal.testBit (code >>> 9) = false := by simpa using hn
  cases mode : directed
  · have h := liveAgrees live ((positiveInMask masked hp).trans mn.symm) (fun w hw => by
      have pair := bank _ (List.mem_toFinset.mp hw)
      simpa [mode, AgreesAt] using pair)
    simp [AgreesAt, hp, neg] at h
  · have ht := noNot mode
    subst t
    obtain ⟨word,mem,on,off⟩ := liveDirected live hp neg
    have pair := bank _ (List.mem_toFinset.mp mem)
    simp [mode,on,off] at pair

def dagLocal (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  let (fuel,ws,_) := state
  ws.length > fuel + 1 ||
    (!ws.contains goal &&
      (fuel == 0 ||
        (if ws.length == fuel + 1 then
           chart.any (fun c => !PackedRect.rectOK1 (ws.map (chartWord c)))
         else false) ||
        cut state ||
        (if ws.length == fuel + 1 then !dagPartition true ws goal (mask ^^^ goal)
         else !dagPartition false ws goal (mask ^^^ goal))))

def dagSizeFloor (n op keep : Nat) : Nat :=
  (n - (if keep.testBit 0 then 0 else 1) -
    (if op == 2 || keep.testBit 1 then 0 else 1)) + 1

def dagTooWide (n fuel token : Nat) : Bool :=
  dagSizeFloor n (token / 4 % 3) (token % 4) > (fuel-1) + 1

def dagKept (ws : List Nat) (op keep x y : Nat) : List Nat :=
  keepWord (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)

def dagGateWord (mask op x y : Nat) : Nat :=
  if Nat.beq op 0 then x &&& y else if Nat.beq op 1 then x ||| y else mask ^^^ x

def dagDirectChild (mask : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (a b op keep x y out : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, history) := state
  if fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
  else if out == 0 || out == mask || ws.contains out then none
  else
    some (fuel-1, insertWord out (dagKept ws op keep x y), (out,x,y) :: history)

theorem dagDirectChildEq {mask a b op keep : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (hb : b < 64) (hop : op < 3) (hk : keep < 4) :
    let x := state.2.1.getD a 0
    let y := state.2.1.getD b 0
    dagDirectChild mask state a b op keep x y (dagGateWord mask op x y) =
      childState mask (gateToken a b op keep) state := by
  obtain ⟨fuel,ws,history⟩ := state
  obtain ⟨keepEq,opEq,aEq,bEq⟩ := gateTokenFields (a := a) hb hop hk
  simp only [childState, keepEq, opEq, aEq, bEq]
  rfl

def dagTagBases (stock : List Nat) (positive negative width : Nat) : List (Nat × (Nat × Nat)) :=
  (List.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun w _ next i => (w, unpack positive width i, unpack negative width i) :: next (i+1)) stock) 0

def dagTagRoot (bank : List (Nat × (Nat × Nat))) (token : Nat) : List (Nat × (Nat × Nat)) :=
  (List.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun tag _ next k =>
      if Nat.beq (k &&& 1) 0 then next (k >>> 1) else tag :: next (k >>> 1)) bank) token

def dagTagKeep (keep : Bool) (w : Nat) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  if keep then bank
  else List.rec [] (fun tag tail next => if Nat.beq tag.1 w then tail else tag :: next) bank

def dagTagInsert (tag : (Nat × (Nat × Nat))) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  List.rec [tag] (fun old tail next => if Nat.ble tag.1 old.1 then tag :: old :: tail else old :: next) bank

def dagTagStep (mask full token : Nat) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  let keep := token % 4
  let op := token / 4 % 3
  let x := bank.getD (token / (4*3*64)) (0,0,0)
  let y := bank.getD (token / (4*3) % 64) (0,0,0)
  let tag := (dagGateWord mask op x.1 y.1, dagGateWord full op x.2.1 y.2.1, dagGateWord full op x.2.2 y.2.2)
  dagTagInsert tag (dagTagKeep (op == 2 || keep.testBit 1) y.1 (dagTagKeep (keep.testBit 0) x.1 bank))

def dagTraceTags (mask width : Nat) (root : List (Nat × (Nat × Nat))) (fuel : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : List (Nat × Nat) :=
  let tags := (Nat.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun _ previous j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then dagTagRoot root token
      else dagTagStep mask (fullMask width) token (previous (parent-1))) (fuel+1)) i
  List.rec [] (fun tag _ rest => tag.2 :: rest) tags

def dagPackWords (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ tail => (w &&& fullMask 512) ||| (tail <<< 512)) ws

def dagLaneMarks (n : Nat) : Nat :=
  Nat.rec 0 (fun _ more => 1 ||| (more <<< 512)) n

def dagOmitted (a b : Nat) (left right : Bool) : Nat :=
  (if left then 0 else 1 <<< (512*a)) ||| (if right then 0 else 1 <<< (512*b))

def dagPackedPair (mask goal packed marks erased out : Nat) (directed : Bool) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    dagForceWord code (fun code =>
      dagForceWord (code &&& 511) (fun p =>
        dagForceWord (code >>> 9) (fun n =>
          let up := (packed >>> p) &&& marks
          let down := (packed >>> n) &&& marks
          let contrast := if directed then up &&& (down ^^^ marks) else up ^^^ down
          let gateOK := if directed then !out.testBit p || out.testBit n else out.testBit p == out.testBit n
          goal.testBit p && mask.testBit n && !goal.testBit n && Nat.blt p 512 && Nat.blt n 512 &&
            gateOK && Nat.beq (contrast &&& (marks ^^^ erased)) 0)))

theorem dagPackBits {ws : List Nat} {i row : Nat} (inside : i < ws.length) (width : row < 512) :
    (dagPackWords ws).testBit (512*i+row) = (ws.getD i 0).testBit row := by
  induction ws generalizing i with
  | nil => simp at inside
  | cons w ws ih =>
    change ((w &&& fullMask 512) ||| (dagPackWords ws <<< 512)).testBit (512*i+row) = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp [fullMask, Nat.testBit_two_pow_sub_one, width, Nat.not_le.mpr width]
    | succ i =>
      have hi : i < ws.length := by simpa using inside
      have crossed : 512 ≤ 512*i.succ+row := by omega
      have offset : 512*i.succ+row-512 = 512*i+row := by omega
      have past : ¬ 512*i.succ+row < 512 := by omega
      simp [crossed, offset, fullMask, Nat.testBit_two_pow_sub_one, past, ih hi]

theorem dagMarkBits {length i : Nat} (inside : i < length) :
    (dagLaneMarks length).testBit (512*i) = true := by
  induction length generalizing i with
  | zero => omega
  | succ length ih =>
    change (1 ||| (dagLaneMarks length <<< 512)).testBit (512*i) = true
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have hi : i < length := by omega
      have crossed : 512 ≤ 512*i.succ := by omega
      have offset : 512*i.succ-512 = 512*i := by omega
      simp [crossed, offset, ih hi]

def dagCheckChildren (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (reference : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (sample : (Nat × Nat)) (tags : List (Nat × Nat)) : Bool :=
  let n := state.2.1.length
  (n ≤ 64) && !state.2.1.contains goal &&
  dagForceWord (dagPackWords state.2.1) (fun packed =>
    dagForceWord (dagLaneMarks n) (fun marks =>
      dagForceCache tags (fun tags =>
    dagForceWord (fullMask sample.2) (fun full =>
      dagCountSigns false full tags (fun normal =>
        dagCountSigns true full tags (fun tight =>
          let visit := fun a b op retains =>
            dagForceWord (state.2.1.getD a 0) (fun x =>
              dagForceWord (state.2.1.getD b 0) (fun y =>
                dagForceWord (dagGateWord mask op x y) (fun out =>
                  let xs := tags.getD a (0,0)
                  let ys := tags.getD b (0,0)
                  dagForceWord (dagGateWord full op xs.1 ys.1) (fun up =>
                    dagForceWord (dagGateWord full op xs.2 ys.2) (fun down =>
                      treeBlock 0 retains (fun keep =>
                        let token := gateToken a b op keep
                        if dagTooWide n state.1 token then true else
                          let directed := dagSizeFloor n op keep == (state.1-1)+1
                          let pairs := dagSampleMiss sample full normal tight xs ys (up,down) directed op keep
                          let erased := dagOmitted a b (keep.testBit 0) (op == 2 || keep.testBit 1)
                          if dagPackedPair mask goal packed marks erased out directed pairs then true
                          else match dagDirectChild mask state a b op keep x y out with
                          | none => true
                          | some (fuel, ws, history) => dagForceWords ws (fun forced =>
                            let child := (fuel, forced, history)
                            reference token child || dagLocal mask goal chart cut child)))))))
          treeBlock 0 n (fun a =>
            visit a a 2 2 && treeBlock (a+1) (n-(a+1)) (fun b =>
              treeBlock 0 2 (fun op => visit a b op 4)))))))))

def dagStateOK (mask : Nat) (ws : List Nat) : Bool :=
  (ws.dedup.length == ws.length) && ws.all (fun w => w &&& mask == w)

theorem dagStateOKSpec {mask : Nat} {ws : List Nat} (ok : dagStateOK mask ws = true) :
    ws.Nodup ∧ ∀ w ∈ ws, Masked mask w := by
  simp only [dagStateOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  exact ⟨List.nodup_iff_length_dedup_eq.mpr ok.1, ok.2⟩

def dagCheckNode (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) (links : (Nat → Nat → Option (Nat × Nat)))
    (sample : (Nat × Nat)) (tags : Nat → List (Nat × Nat)) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, ws, history) => dagForceWords ws (fun forced =>
      dagStateOK mask forced && dagCheckChildren mask goal chart cut
        (dagRef count states moves links (i+1)) (fuel, forced, history) sample (tags i))

def dagCheckRoots (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (witnesses : List (Nat × Nat × Nat)) (reference : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool) (stock : List Nat)
    (fuel : Nat) : Bool :=
  treeBlock 0 (2^stock.length) fun token =>
    let state := rootState stock fuel token
    !dagAllowedRoot witnesses state.2.1 || dagLocal mask goal chart cut state || reference token state

theorem dagLocalOpen {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (masked : Masked mask goal) (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (viable : WordViable mask goal state) (noCut : cut state = false) :
    dagLocal mask goal chart cut state = false := by
  obtain ⟨fuel,ws,history⟩ := state
  have ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel at cap
  have card := (liveWordSize live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length + t ≤ k + 1 at card
  have fit : ¬ ws.length > fuel + 1 := by omega
  by_cases hz : fuel = 0
  · have kz : k = 0 := by omega
    subst k
    obtain ⟨_,eq,_⟩ := live
    have hm : goal ∈ ws := List.mem_toFinset.mp (by rw [eq]; simp)
    simp [dagLocal, fit, hm]
  by_cases tight : ws.length = fuel + 1
  · have ht : t = 0 := by omega
    subst t
    have dir := dagPartitionLive (directed := true) masked live (fun _ => rfl)
    have noChart : chart.any (fun c => !PackedRect.rectOK1 (ws.map (chartWord c))) = false := by
      cases opt : chart with
      | none => rfl
      | some c =>
        have vt : WordViable mask goal (fuel,ws,[]) := viable
        have ok := tightChart (chartOK c opt) tight vt
        simp [ok]
    simp [dagLocal, fit, hz, tight, dir, noCut, noChart]
  · have sep := dagPartitionLive (directed := false) masked live (by simp)
    simp [dagLocal, fit, hz, tight, sep, noCut]

theorem dagInsertLength (w : Nat) (ws : List Nat) :
    (insertWord w ws).length = ws.length + 1 := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    change (if w ≤ a then w :: a :: ws else a :: insertWord w ws).length = _
    split <;> simp [ih]

theorem dagKeepLength (keep : Bool) (w : Nat) (ws : List Nat) :
    ws.length - (if keep then 0 else 1) ≤ (keepWord keep w ws).length := by
  cases keep
  · exact List.le_length_erase
  · simp [keepWord]

theorem dagWideChild {mask token : Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : childState mask token state = some child)
    (wide : dagTooWide state.2.1.length state.1 token = true) :
    child.2.1.length > child.1 + 1 := by
  obtain ⟨fuel,ws,history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let i := token / (4 * 3 * 64)
  let j := token / (4 * 3) % 64
  let x := ws.getD i 0
  let y := ws.getD j 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let a := keep.testBit 0
  let b := op == 2 || keep.testBit 1
  let rest := keepWord b y (keepWord a x ws)
  let bad : Bool := fuel == 0 || j ≥ ws.length || (if op == 2 then i != j || keep ≥ 2 else i ≥ j)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, insertWord z rest, (z,x,y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb,hs] at eval
  have eq : (fuel-1, insertWord z rest, (z,x,y) :: history) = child := by simpa [hb,hs] using eval
  rw [← eq]
  change (insertWord z rest).length > fuel - 1 + 1
  rw [dagInsertLength]
  have h1 := dagKeepLength a x ws
  have h2 := dagKeepLength b y (keepWord a x ws)
  have h : ws.length - (if a then 0 else 1) - (if b then 0 else 1) + 1 > fuel - 1 + 1 :=
    of_decide_eq_true wide
  dsimp only [rest]
  omega

theorem dagKeepMem {ws : List Nat} {x w : Nat} {keep : Bool}
    (nd : ws.Nodup) (h : w ∈ keepWord keep x ws) : w ∈ ws ∧ (keep = true ∨ w ≠ x) := by
  cases keep
  · simpa [keepWord, nd.mem_erase_iff, and_comm] using h
  · simpa [keepWord] using h

theorem dagKeepNodup {ws : List Nat} (nd : ws.Nodup) (keep : Bool) (x : Nat) :
    (keepWord keep x ws).Nodup := by
  cases keep
  · exact nd.erase x
  · exact nd

theorem dagPackedPairSound {mask goal out : Nat} {ws : List Nat} {directed : Bool}
    {pairs : List Nat} {a b : Nat} {left right : Bool}
    (nd : ws.Nodup)
    (checked : dagPackedPair mask goal (dagPackWords ws) (dagLaneMarks ws.length)
      (dagOmitted a b left right) out directed pairs = true) :
    dagPairReject mask goal directed
      (out :: keepWord right (ws.getD b 0) (keepWord left (ws.getD a 0) ws)) pairs = true := by
  obtain ⟨code,mem,verdict⟩ := List.any_eq_true.mp checked
  apply List.any_eq_true.mpr
  refine ⟨code,mem,?_⟩
  simp only [dagForceWordEq, Bool.and_eq_true, Nat.blt_eq] at verdict
  obtain ⟨⟨⟨⟨⟨⟨hp, hn⟩, neg⟩, wp⟩, wn⟩, output⟩, closure⟩ := verdict
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨
    Bool.and_eq_true_iff.mpr ⟨hp,hn⟩,neg⟩,List.all_eq_true.mpr ?_⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl | later
  · exact output
  have rightMem := dagKeepMem (dagKeepNodup nd left (ws.getD a 0)) later
  have leftMem := dagKeepMem nd rightMem.1
  obtain ⟨i,inside,eq⟩ := List.mem_iff_getElem.mp leftMem.1
  have atIndex : ws.getD i 0 = w := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside] using eq
  have omitted : (dagOmitted a b left right).testBit (512*i) = false := by
    have cleared (j : Nat) (keep : Bool) (h : keep = true ∨ w ≠ ws.getD j 0) :
        (if keep then 0 else 1 <<< (512*j)).testBit (512*i) = false := by
      rcases h with yes | diff
      · simp [yes]
      · have ne : i ≠ j := fun same => diff (same ▸ atIndex).symm
        cases keep <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, show 512*j ≠ 512*i by omega]
    simp [dagOmitted, Nat.testBit_or, cleared a left leftMem.2, cleared b right rightMem.2]
  let p := code &&& 511
  let n := code >>> 9
  let marks := dagLaneMarks ws.length
  let signal := dagPackWords ws
  have mark : marks.testBit (512*i) = true := dagMarkBits inside
  have test {j : Nat} (within : j < 512) :
      ((signal >>> j) &&& marks).testBit (512*i) = w.testBit j := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, mark, Bool.and_true,
      Nat.add_comm j, dagPackBits inside within, atIndex]
  have h := congrArg (fun word => Nat.testBit word (512*i)) (Nat.beq_eq.mp closure)
  simp only [Nat.zero_testBit] at h
  change (((if directed then (signal >>> p &&& marks) &&& ((signal >>> n &&& marks) ^^^ marks)
      else (signal >>> p &&& marks) ^^^ (signal >>> n &&& marks)) &&&
    (marks ^^^ dagOmitted a b left right)).testBit (512*i)) = false at h
  have pt := test (j := p) wp
  have nt := test (j := n) wn
  cases directed <;> cases px : w.testBit p <;> cases nx : w.testBit n <;>
    simp [px,nx,pt,nt,Nat.testBit_and,Nat.testBit_xor,mark,omitted,p,n] at h ⊢

theorem dagEarlyOpen {mask goal a b op keep out : Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (masked : Masked mask goal) (viable : WordViable mask goal child)
    (parent : state.2.1.Nodup) (eval : dagDirectChild mask state a b op keep
      (state.2.1.getD a 0) (state.2.1.getD b 0) out = some child) (pairs : List Nat) :
    dagPackedPair mask goal (dagPackWords state.2.1) (dagLaneMarks state.2.1.length)
      (dagOmitted a b (keep.testBit 0) (op == 2 || keep.testBit 1)) out
      (dagSizeFloor state.2.1.length op keep == (state.1-1)+1) pairs = false := by
  obtain ⟨fuel,ws,history⟩ := state
  let x := ws.getD a 0
  let y := ws.getD b 0
  apply Bool.eq_false_iff.mpr
  intro closed
  have closed := dagPackedPairSound parent closed
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := out == 0 || out == mask || ws.contains out
  let bank := dagKept ws op keep x y
  change (if bad then none else if stale then none else
    some (fuel-1, insertWord out bank, (out,x,y)::history)) = some child at eval
  by_cases h : bad = true
  · simp [h] at eval
  by_cases h' : stale = true
  · simp [h,h'] at eval
  have eq : (fuel-1,insertWord out bank,(out,x,y)::history) = child := by simpa [h,h'] using eval
  subst child
  obtain ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel-1 at cap
  have size := (liveWordSize live).2
  change (insertWord out bank : List Nat).toFinset.card + t ≤ k+1 at size
  rw [List.toFinset_card_of_nodup nd, dagInsertLength] at size
  have same : (out::bank).toFinset = (insertWord out bank).toFinset := by
    ext w
    simp only [List.mem_toFinset, List.mem_cons, insertWordMem]
  have openBank := dagPairsOpen (pairs := pairs)
    (directed := dagSizeFloor ws.length op keep == (fuel-1)+1) masked (show LiveWord mask goal k t (out::bank).toFinset by rwa [same])
  have available : (dagSizeFloor ws.length op keep == (fuel-1)+1) = true → t = 0 := by
    intro directed
    have exactBudget := beq_iff_eq.mp directed
    have first := dagKeepLength (keep.testBit 0) x ws
    have second := dagKeepLength (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)
    change dagSizeFloor ws.length op keep = (fuel-1)+1 at exactBudget
    unfold dagSizeFloor at exactBudget
    dsimp only [bank, dagKept] at size
    omega
  have refuses := openBank available
  exact Bool.noConfusion (closed.symm.trans refuses)

theorem dagChildAt {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool} {state child : (Nat × List Nat × List (Nat × Nat × Nat))} {sample : (Nat × Nat)} {tags : List (Nat × Nat)} {a b op keep : Nat}
    (checked : dagCheckChildren mask goal chart cut ref state sample tags = true)
    (ha : a < state.2.1.length)
    (legal : (a = b ∧ op = 2 ∧ keep < 2) ∨ (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4))
    (eval : childState mask (gateToken a b op keep) state = some child)
    (masked : Masked mask goal) (viable : WordViable mask goal child) (nd : state.2.1.Nodup)
    (openChild : dagLocal mask goal chart cut child = false) :
    ref (gateToken a b op keep) child = true := by
  have narrow : dagTooWide state.2.1.length state.1 (gateToken a b op keep) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have tooMany := dagWideChild eval h
    obtain ⟨f,w,path⟩ := child
    simp [dagLocal, tooMany] at openChild
  simp only [dagCheckChildren, dagForceCacheEq, dagForceWordEq, dagCountSignsEq,
    Bool.and_eq_true, decide_eq_true_eq] at checked
  have width := checked.1.1
  have atA := treeBlock_at checked.2 (i := a) (Nat.zero_le _) (by simpa using ha)
  rcases Bool.and_eq_true_iff.mp atA with ⟨unary,binary⟩
  rcases legal with ⟨rfl,rfl,hk⟩ | ⟨ab,hb,hop,hk⟩
  · have atKeep := treeBlock_at unary (i := keep) (Nat.zero_le _) (by simpa using hk)
    have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := a) (op := 2)
      (keep := keep) (by omega) (by decide) (by omega)
    have direct := fields.trans eval
    have early := dagEarlyOpen masked viable nd direct
    rcases child with ⟨fuel,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,early,openChild,Bool.or_false] using atKeep
  · have atB := treeBlock_at binary (i := b) (by omega) (by omega)
    have atOp := treeBlock_at atB (i := op) (Nat.zero_le _) (by simpa using hop)
    have atKeep := treeBlock_at atOp (i := keep) (Nat.zero_le _) (by simpa using hk)
    have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := b) (op := op)
      (keep := keep) (by omega) (by omega) hk
    have direct := fields.trans eval
    have early := dagEarlyOpen masked viable nd direct
    rcases child with ⟨fuel,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,early,openChild,Bool.or_false] using atKeep

theorem childStateData {mask token : Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : childState mask token state = some child)
    (masked : ∀ w ∈ state.2.1, Masked mask w) :
    child.1 < state.1 ∧ ∀ w ∈ child.2.1, Masked mask w := by
  obtain ⟨fuel,ws,history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let a := token / (4 * 3 * 64)
  let b := token / (4 * 3) % 64
  let x := ws.getD a 0
  let y := ws.getD b 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let rest := keepWord (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, insertWord z rest, (z,x,y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb,hs] at eval
  have eq : (fuel-1, insertWord z rest, (z,x,y) :: history) = child := by simpa [hb,hs] using eval
  subst child
  have pos : 0 < fuel := by
    by_contra! h
    have he : fuel = 0 := by omega
    simp [bad, he] at hb
  refine ⟨by dsimp; omega,?_⟩
  have read (i : Nat) : AvailableWord mask ws (ws.getD i 0) := by
    simp only [List.getD_eq_getElem?_getD]
    cases h : ws[i]? with
    | none => exact Or.inl rfl
    | some a => exact Or.inr (Or.inr (List.mem_of_getElem? h))
  have hm : Masked mask z := by
    apply maskedGate masked
    unfold z
    split
    · exact Or.inr ⟨x,y,read _,read _,Or.inl rfl⟩
    split
    · exact Or.inr ⟨x,y,read _,read _,Or.inr rfl⟩
    · exact Or.inl ⟨x,read _,rfl⟩
  intro w hw
  rcases insertWordMem.mp hw with rfl | other
  · exact hm
  · apply masked w
    apply keepSubset (keep.testBit 0) x ws w
    exact keepSubset (op == 2 || keep.testBit 1) y _ w other

def DagMovesOK (mask goal : Nat) (width : Nat) (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) : Prop :=
  ∀ (i : Nat) (m : (List (List (Nat × Nat) × List (Nat × Nat)))), moves[i]? = some m →
    ∃ select : Fin width → Fin width, DagAuto mask goal select ∧
      ∀ w, Masked mask w → mixMove m w = relabel select w

theorem dagLinked {mask goal : Nat} {width count : Nat} {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {parent token : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (bounds : Masked (fullMask width) mask)
    (valid : DagMovesOK mask goal width moves)
    (masked : ∀ w ∈ state.2.1, Masked mask w)
    (ok : dagRef count states moves links parent token state = true)
    {k t : Nat} (live : LiveWord mask goal k t state.2.1.toFinset) :
    ∃ i saved, i < count ∧ states i = some saved ∧ saved.1 = state.1 ∧
      LiveWord mask goal k t saved.2.1.toFinset := by
  unfold dagRef at ok
  split at ok
  · contradiction
  next destination auto h =>
    have hd := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp ok).1
    have finish := (Bool.and_eq_true_iff.mp ok).2
    cases eq : states destination with
    | none => simp [eq] at finish
    | some saved =>
      simp only [eq, Bool.and_eq_true, beq_iff_eq] at finish
      refine ⟨destination,saved,hd,eq,finish.1,?_⟩
      have last := finish.2
      split at last
      · have same : saved.2.1 = state.2.1 := beq_iff_eq.mp last
        rwa [same]
      · split at last
        · contradiction
        next m hm =>
          obtain ⟨select,auto,agree⟩ := valid _ _ hm
          have same : saved.2.1 = dagMoveWords m state.2.1 := beq_iff_eq.mp last
          rw [same, dagMoveSet (fun w hw => agree w (masked w hw))]
          exact liveMaskedImage auto bounds live (fun w hw => masked _ (List.mem_toFinset.mp hw))

theorem dagAllNodes {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (cutSound : ∀ s, WordViable mask goal s → cut s = false)
    (autos : DagMovesOK mask goal width moves)
    (verified : treeBlock 0 count (dagCheckNode mask goal chart cut count
      (dagTrace mask stock fuel forest) moves links sample tags) = true):
    ∀ cap i saved, i < count → dagTrace mask stock fuel forest i = some saved →
      saved.1 = cap → ∀ k t, k ≤ cap → ¬LiveWord mask goal k t saved.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i s iBound stateEq sFuel k t kBound live
    rcases s with ⟨remaining, words, history⟩
    let s : (Nat × List Nat × List (Nat × Nat × Nat)) := (remaining, words, history)
    let states := dagTrace mask stock fuel forest
    change states i = some s at stateEq
    have checked := treeBlock_at verified (Nat.zero_le i) (by simpa using iBound)
    change dagCheckNode mask goal chart cut count states moves links sample tags i = true at checked
    simp only [dagCheckNode, stateEq, dagForceWordsEq, Bool.and_eq_true] at checked
    obtain ⟨nd,masked⟩ := dagStateOKSpec checked.1
    have ok := checked.2
    have viable : WordViable mask goal s := ⟨nd,k,t,sFuel ▸ kBound,live⟩
    have scanned := ok
    simp only [dagCheckChildren, Bool.and_eq_true, decide_eq_true_eq] at scanned
    have wide := scanned.1.1
    have absent := scanned.1.2
    rcases wordProgress wide viable with hit | ⟨child, possible, cv⟩
    · simpa [hit] using absent
    obtain ⟨a,b,op,keep,ha,legal,eval⟩ := possible
    have r := dagChildAt ok ha legal eval goalMask cv nd (dagLocalOpen goalMask chartOK cv (cutSound _ cv))
    have ⟨less,cm⟩ := childStateData eval masked
    have below : child.1 < cap := sFuel ▸ less
    obtain ⟨_,k',t',fits,clive⟩ := cv
    obtain ⟨j,dest,bound,restore,fuelEq,tail⟩ :=
      dagLinked maskBounds autos cm r clive
    exact ih child.1 below j dest bound restore fuelEq k' t' fits tail

theorem lowerDag {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    {bounds : List (Nat × List Nat × Nat × Nat)} {witnesses : List (Nat × Nat × Nat)}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal) (proper : properWord mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (autos : DagMovesOK mask goal width moves)
    (stockMasked : ∀ w ∈ stock, Masked mask w) (stockNd : stock.Nodup)
    (essential : witnesses.all (essentialB mask goal stock) = true)
    (known : Known bounds) (submasks : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (rootCheck : dagCheckRoots mask goal chart (dagKnownCloses goal bounds) witnesses
      (dagRef count (dagTrace mask stock fuel forest) moves links 0)
      stock fuel = true)
    (nodeCheck : treeBlock 0 count (dagCheckNode mask goal chart (dagKnownCloses goal bounds)
      count (dagTrace mask stock fuel forest) moves links sample tags) = true) :
    Lower mask stock goal (fuel+1) := by
  intro values build hit
  by_contra! small
  obtain ⟨k,t,S,hk,live,sub⟩ := extractWordLive stockMasked build hit proper
  have included : S ⊆ stock.toFinset := fun w hw => List.mem_toFinset.mpr (sub w hw)
  obtain ⟨token,tokenBound,eq⟩ := rootToken stock S
  rw [Finset.inter_eq_right.mpr included] at eq
  let state := rootState stock fuel token
  have eq' : state.2.1.toFinset = S := eq
  have v : WordViable mask goal state := by
    refine ⟨(rootWordSublist stock token).nodup stockNd,k,t,?_,?_⟩
    · change k ≤ fuel
      omega
    · rwa [eq']
  have cutOpen (s : (Nat × List Nat × List (Nat × Nat × Nat))) (h : WordViable mask goal s) : dagKnownCloses goal bounds s = false := by
    rw [dagKnownClosesEq]
    exact knownClosesSound known submasks h
  have openRoot := dagLocalOpen goalMask chartOK v (cutOpen _ v)
  have allowed : dagAllowedRoot witnesses state.2.1 = true := by
    apply List.all_eq_true.mpr
    intro entry mem
    apply List.contains_iff_mem.mpr
    rw [← List.mem_toFinset, eq']
    exact essentialRequired (List.all_eq_true.mp essential entry mem) sub live
  have checked := treeBlock_at rootCheck (Nat.zero_le token) (by simpa using tokenBound)
  change (!dagAllowedRoot witnesses state.2.1 || dagLocal mask goal chart (dagKnownCloses goal bounds) state ||
    dagRef count (dagTrace mask stock fuel forest) moves links 0 token state) = true at checked
  simp only [allowed,openRoot,Bool.not_true,Bool.false_or] at checked
  have finish := dagAllNodes maskBounds goalMask chartOK cutOpen autos nodeCheck
  have fits : k ≤ fuel := by omega
  have still : LiveWord mask goal k t state.2.1.toFinset := by rwa [eq']
  have stateMask : ∀ w ∈ state.2.1, Masked mask w := by
    intro w hw
    exact stockMasked _ ((rootWordSublist stock token).subset hw)
  obtain ⟨i,s,hi,restore,cap,plan⟩ := dagLinked maskBounds autos stateMask checked still
  exact finish fuel i s hi restore cap k t fits plan

def dagLookupLinks (index data indexWidth sizeBits tokenBits destinationBits autoBits trials : Nat) :
    (Nat → Nat → Option (Nat × Nat)) := fun parent token =>
  let entry := unpack index indexWidth parent
  let size := entry &&& ((1 <<< sizeBits) - 1)
  let offset := entry >>> sizeBits
  let width := tokenBits + destinationBits + autoBits
  (Nat.rec (motive := fun _ => Nat → Nat → Option (Nat × Nat)) (fun _ _ => none)
    (fun _ next lo hi =>
      if Nat.blt lo hi then
        let mid := (lo+hi)/2
        let code := unpack data width mid
        let key := code &&& ((1 <<< tokenBits) - 1)
        if Nat.beq token key then
          some ((code >>> tokenBits) &&& ((1 <<< destinationBits) - 1),
            code >>> (tokenBits + destinationBits))
        else if Nat.blt token key then next lo mid else next (mid+1) hi
      else none) trials) offset (offset+size)

theorem stockMaskedOfCheck {mask : Nat} {stock : List Nat}
    (h : stock.all (fun w => w &&& mask == w) = true) :
    ∀ w ∈ stock, Masked mask w := by
  intro w hw
  exact beq_iff_eq.mp (List.all_eq_true.mp h w hw)

def hcsGateVal {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    BitVec rows :=
  let args := g.inputs.map fun i => bank.getD i 0
  match g.op with
  | PEqualNP.CircuitLowerBounds.GateOp.and => args.foldr (· &&& ·) (BitVec.allOnes rows)
  | PEqualNP.CircuitLowerBounds.GateOp.or => args.foldr (· ||| ·) 0
  | PEqualNP.CircuitLowerBounds.GateOp.not => ~~~(args.headD 0)
  | _ => 0

def hcsStep {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    List (BitVec rows) :=
  bank ++ [hcsGateVal bank g]

theorem hcsGetDBit {rows : Nat} (bank : List (BitVec rows)) (i : Nat) (k : Nat) :
    (bank.getD k 0).getLsbD i = (bank.map fun w => w.getLsbD i).getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[k]? <;> simp

theorem hcsAndBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· &&& ·) (BitVec.allOnes rows)).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).all id := by
  induction xs with
  | nil => simp [i.isLt]
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_and, List.map_cons, List.all_cons, id_eq, ih]

theorem hcsOrBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· ||| ·) 0).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).any id := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_or, List.map_cons, List.any_cons, id_eq, ih]

theorem hcsGateBit {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp)) :
    (hcsGateVal bank g).getLsbD i.val =
      g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsAndBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsOrBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, BitVec.getLsbD_not, i.isLt,
      decide_true, Bool.true_and]
    cases ins with
    | nil => simp
    | cons k _ => simp only [List.map_cons, List.headD_cons, hcsGetDBit]

theorem hcsFoldBits {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    (gs.foldl hcsStep bank).map (fun w => w.getLsbD i.val) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
        (bank.map fun w => w.getLsbD i.val) := by
  induction gs generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hstep : (hcsStep bank g).map (fun w => w.getLsbD i.val) =
        (bank.map fun w => w.getLsbD i.val) ++
          [g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false)] := by
      simp only [hcsStep, List.map_append, List.map_cons, List.map_nil,
        hcsGateBit bank i g (hfan g List.mem_cons_self).1]
    rw [ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')), hstep]

theorem hcsGateWord {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp))
    (hlen : g.inputs.length ≤ 2) :
    GateWord (fullMask rows) (bank.map BitVec.toNat) (hcsGateVal bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  have zeroAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  have maskAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) (fullMask rows) :=
    Or.inr (Or.inl rfl)
  rcases hop with rfl | rfl | rfl
  · cases ins with
    | nil => exact gateOfAvailable (by simpa [hcsGateVal, fullMask] using maskAv)
    | cons a t =>
      cases t with
      | nil => exact gateOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact Or.inr ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inl (by simp [hcsGateVal, BitVec.toNat_and])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact gateOfAvailable (by simpa [hcsGateVal] using zeroAv)
    | cons a t =>
      cases t with
      | nil => exact gateOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact Or.inr ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inr (by simp [hcsGateVal, BitVec.toNat_or])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact Or.inl ⟨0, zeroAv, by simpa [hcsGateVal] using notNat (0 : BitVec rows)⟩
    | cons a _ => exact Or.inl ⟨_, toNatAvailable bank a, by simpa [hcsGateVal] using notNat (bank.getD a 0)⟩

theorem hcsBuilds {rows : Nat} (bank : List (BitVec rows))
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    ∃ vs, vs.length = gs.length ∧ WordBuilds (fullMask rows) (bank.map BitVec.toNat) vs ∧
      ∀ v ∈ gs.foldl hcsStep bank, v.toNat ∈ vs ++ bank.map BitVec.toNat := by
  induction gs generalizing bank with
  | nil => exact ⟨[], rfl, trivial, fun _ h => List.mem_map_of_mem h⟩
  | cons g gs ih =>
    let v := hcsGateVal bank g
    have hg := hfan g List.mem_cons_self
    obtain ⟨xs, len, build, sub⟩ := ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))
    have eq : (hcsStep bank g).map BitVec.toNat = bank.map BitVec.toNat ++ [v.toNat] := by
      simp [hcsStep, v]
    rw [eq] at build
    refine ⟨v.toNat :: xs, by simp [len], ⟨hcsGateWord bank g hg.1 hg.2, buildsWeaken ?_ build⟩, ?_⟩
    · intro u hu; exact Or.inr (Or.inr (by simpa [or_comm] using hu))
    · intro u hu; have m := sub u hu; rw [eq] at m
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m

theorem promiseLowerStock {mask goal min : Nat} {raw stock : List Nat}
    (sub : raw.all (fun w => w == 0 || w == mask || stock.contains w) = true)
    (bound : Lower mask stock goal min) : Lower mask raw goal min := by
  have hs : ∀ w ∈ raw, AvailableWord mask stock w := by
    intro w hw
    have h := List.all_eq_true.mp sub w hw
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    rcases h with (rfl | rfl) | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr h)
  intro values built available
  exact bound values (buildsWeaken hs built) (availableWeaken (by
    intro w hw
    rcases List.mem_append.mp hw with h | h
    · exact Or.inr (Or.inr (List.mem_append_left _ h))
    · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_append_right _ hx))) (hs w h)
  ) available)

theorem twolitLower {n rows budget : Nat} (pair : Fin rows → Fin n × Fin n)
    (raw : List (BitVec rows)) (goal : BitVec rows) (mask : Nat)
    (hraw : ∀ r, raw.map (fun w => w.getLsbD r.val) =
      List.ofFn (fun k : Fin n => decide (k = (pair r).1 ∨ k = (pair r).2)))
    (hgoal : ∀ r, goal.getLsbD r.val =
      mask.testBit (n * min (pair r).1.val (pair r).2.val + max (pair r).1.val (pair r).2.val))
    (claim : Lower (fullMask rows) (raw.map BitVec.toNat) goal.toNat (budget + 1))
    (C : PEqualNP.CircuitLowerBounds.Circuit)
    (fan : PEqualNP.MetaComplexity.FanInTwo C) (size : C.size ≤ budget)
    (eval : ∀ i j : Fin n, C.eval (List.ofFn (fun k : Fin n => decide (k = i ∨ k = j))) =
      mask.testBit (n * min i.val j.val + max i.val j.val)) : False := by
  obtain ⟨vs, len, built, sub⟩ := hcsBuilds raw C.gates fan
  let bank := C.gates.foldl hcsStep raw
  have same : bank.getD C.output 0 = goal := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    let r : Fin rows := ⟨i, hi⟩
    have he := eval (pair r).1 (pair r).2
    change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
      (List.ofFn (fun k : Fin n => decide (k = (pair r).1 ∨ k = (pair r).2)))).getD C.output false =
      _ at he
    rw [← hraw r, ← hcsFoldBits raw r C.gates fan] at he
    rw [hgoal r, ← he, ← hcsGetDBit]
  have hit : AvailableWord (fullMask rows) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : bank[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have h := claim vs built hit
  have hs : C.gates.length ≤ budget := size
  omega




def noMoves : Array (List (List (Nat × Nat) × List (Nat × Nat))) := #[]

theorem noAutos (m g w : Nat) : DagMovesOK m g w noMoves := by simp [DagMovesOK,noMoves]

def compactToken (t : Nat) := ((t / 768) * 10 + t / 12 % 64) * 12 + t%12

def wideToken (t : Nat) := (t / 120 * 64 + t / 12 % 10) * 12 + t%12

def forestStripe (metadata field data parentBits i : Nat) : Nat × Nat :=
  let row := unpack metadata field (i / 16)
  let dw := row &&& 15
  let step := (row >>> 4) &&& 31
  let base := (row >>> 9) &&& ((1 <<< parentBits)-1)
  let offset := row >>> (9+parentBits)
  let code := (data >>> (offset + (i%16)*step)) &&& ((1 <<< step)-1)
  (base + (code &&& ((1 <<< dw)-1)), wideToken (code >>> dw))

def c0Stock : List Nat := [7, 98, 580]
def c0Fact : (Nat × List Nat × Nat × Nat) := (0x267,c0Stock,3,0x223)
def c0Cuts : List (Nat × List Nat × Nat × Nat) := []

def c0Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 5, 9, 0, 1, 5, 9, 0, 1, 5, 9, 2, 6, 2, 6, 2, 6, 2, 6, 2, 6, 2, 6], rfl⟩

theorem c0Known : Known c0Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))

def c0Data (_ : Nat) : Nat × Nat := (0,0)

def c0Links (_ _ : Nat) : Option (Nat × Nat) := none

def c0Tags := dagTraceTags 0x267 8 (dagTagBases c0Stock 0xc03c0f 0xffaa55 8) 2 c0Data
def c0States := dagTrace 0x267 c0Stock 2 c0Data

def c0Check := dagCheckNode 0x267 0x223 c0Chart (dagKnownCloses 0x223 c0Cuts) 0 c0States noMoves c0Links (0x30240409030140405030040401030000400, 8) c0Tags

def c0Root (t : Nat) : Bool :=
  let st := rootState c0Stock 2 t
  !dagAllowedRoot [] st.2.1 || dagLocal 0x267 0x223 c0Chart (dagKnownCloses 0x223 c0Cuts) st || (dagRef 0 c0States noMoves c0Links 0) t st

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0RootB0 : treeBlock 0 8 c0Root = true := by decide +kernel

theorem c0Roots : dagCheckRoots 0x267 0x223 c0Chart (dagKnownCloses 0x223 c0Cuts) [] (dagRef 0 c0States noMoves c0Links 0) c0Stock 2 = true := c0RootB0
theorem c0All : treeBlock 0 0 c0Check = true := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Lower : Lower 0x267 c0Stock 0x223 3 := by
  apply lowerDag _ _ _ _ (noAutos 0x267 0x223 15) _ _ _ c0Known _ c0Roots c0All
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp [c0Cuts]

def c1Stock : List Nat := [13, 1540, 5128]
def c1Fact : (Nat × List Nat × Nat × Nat) := (0x160d,c1Stock,5,0x601)
def c1Cuts : List (Nat × List Nat × Nat × Nat) := []

def c1Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 9, 10, 0, 9, 10, 0, 9, 10, 0, 9, 10, 2, 3, 12, 2, 3, 12, 2, 3, 12, 2, 3, 12], rfl⟩

theorem c1Known : Known c1Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))

def c1Data (i : Nat) : Nat × Nat := forestStripe 0xd4 8 0x640614388942880a5451821e10c88384102070 4 (i - 0)

def c1Links (i t : Nat) : Option (Nat × Nat) := dagLookupLinks 0x60c183059b1628c99104781 0xb065062439094788325551881e30c9038410007 7 3 9 4 0 3 (i - 0) (compactToken t)

def c1Tags := dagTraceTags 0x160d 9 (dagTagBases c1Stock 0x703f007 0x6d892db 9) 4 c1Data
def c1States := dagTrace 0x160d c1Stock 4 c1Data

def c1Check := dagCheckNode 0x160d 0x601 c1Chart (dagKnownCloses 0x601 c1Cuts) 12 c1States noMoves c1Links (0x180a01828040a060240609010241800018000400, 9) c1Tags

def c1Root (t : Nat) : Bool :=
  let st := rootState c1Stock 4 t
  !dagAllowedRoot [] st.2.1 || dagLocal 0x160d 0x601 c1Chart (dagKnownCloses 0x601 c1Cuts) st || (dagRef 12 c1States noMoves c1Links 0) t st

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1RootB0 : treeBlock 0 8 c1Root = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1NodeB0 : treeBlock 0 12 c1Check = true := by decide +kernel

theorem c1Roots : dagCheckRoots 0x160d 0x601 c1Chart (dagKnownCloses 0x601 c1Cuts) [] (dagRef 12 c1States noMoves c1Links 0) c1Stock 4 = true := c1RootB0
theorem c1All : treeBlock 0 12 c1Check = true := c1NodeB0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Lower : Lower 0x160d c1Stock 0x601 5 := by
  apply lowerDag _ _ _ _ (noAutos 0x160d 0x601 15) _ _ _ c1Known _ c1Roots c1All
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp [c1Cuts]

def c2Stock : List Nat := [21, 2564, 18448]
def c2Fact : (Nat × List Nat × Nat × Nat) := (0x4a15,c2Stock,5,0x211)
def c2Cuts : List (Nat × List Nat × Nat × Nat) := []

def c2Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 4, 9, 0, 4, 9, 0, 4, 9, 0, 4, 9, 2, 11, 14, 2, 11, 14, 2, 11, 14, 2, 11, 14], rfl⟩

theorem c2Known : Known c2Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))

def c2Data (i : Nat) : Nat × Nat := forestStripe 0xd4 8 0x484061c20c945880a5852228c10e88344102070 4 (i - 0)

def c2Links (i t : Nat) : Option (Nat × Nat) := dagLookupLinks 0x60c183059a3260c08100781 0xb485062421094788325952288c30e9034410007 7 3 9 4 0 3 (i - 0) (compactToken t)

def c2Tags := dagTraceTags 0x4a15 9 (dagTagBases c2Stock 0xe3803f 0x6d9b649 9) 4 c2Data
def c2States := dagTrace 0x4a15 c2Stock 4 c2Data

def c2Check := dagCheckNode 0x4a15 0x211 c2Chart (dagKnownCloses 0x211 c2Cuts) 12 c2States noMoves c2Links (0x1c09058240409070101604010101c00058000400, 9) c2Tags

def c2Root (t : Nat) : Bool :=
  let st := rootState c2Stock 4 t
  !dagAllowedRoot [] st.2.1 || dagLocal 0x4a15 0x211 c2Chart (dagKnownCloses 0x211 c2Cuts) st || (dagRef 12 c2States noMoves c2Links 0) t st

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2RootB0 : treeBlock 0 8 c2Root = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2NodeB0 : treeBlock 0 12 c2Check = true := by decide +kernel

theorem c2Roots : dagCheckRoots 0x4a15 0x211 c2Chart (dagKnownCloses 0x211 c2Cuts) [] (dagRef 12 c2States noMoves c2Links 0) c2Stock 4 = true := c2RootB0
theorem c2All : treeBlock 0 12 c2Check = true := c2NodeB0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2Lower : Lower 0x4a15 c2Stock 0x211 5 := by
  apply lowerDag _ _ _ _ (noAutos 0x4a15 0x211 15) _ _ _ c2Known _ c2Roots c2All
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp [c2Cuts]

def c3Stock : List Nat := [224, 1600, 5248]
def c3Fact : (Nat × List Nat × Nat × Nat) := (0x16e0,c3Stock,4,0x6a0)
def c3Cuts : List (Nat × List Nat × Nat × Nat) := []

def c3Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 7, 9, 10, 5, 7, 9, 10, 5, 7, 9, 10, 6, 12, 6, 12, 6, 12, 6, 12, 6, 12, 6, 12], rfl⟩

theorem c3Known : Known c3Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))

def c3Data (i : Nat) : Nat × Nat := forestStripe 0x91 8 0x8c8441c06 3 (i - 0)

def c3Links (i t : Nat) : Option (Nat × Nat) := dagLookupLinks 0x1084142 0x71882083803 5 2 8 3 0 2 (i - 0) (compactToken t)

def c3Tags := dagTraceTags 0x16e0 8 (dagTagBases c3Stock 0xccf00f 0xaa5555 8) 3 c3Data
def c3States := dagTrace 0x16e0 c3Stock 3 c3Data

def c3Check := dagCheckNode 0x16e0 0x6a0 c3Chart (dagKnownCloses 0x6a0 c3Cuts) 4 c3States noMoves c3Links (0x60280c0a060240c090601c0c07060140c05, 8) c3Tags

def c3Root (t : Nat) : Bool :=
  let st := rootState c3Stock 3 t
  !dagAllowedRoot [] st.2.1 || dagLocal 0x16e0 0x6a0 c3Chart (dagKnownCloses 0x6a0 c3Cuts) st || (dagRef 4 c3States noMoves c3Links 0) t st

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3RootB0 : treeBlock 0 8 c3Root = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3NodeB0 : treeBlock 0 4 c3Check = true := by decide +kernel

theorem c3Roots : dagCheckRoots 0x16e0 0x6a0 c3Chart (dagKnownCloses 0x6a0 c3Cuts) [] (dagRef 4 c3States noMoves c3Links 0) c3Stock 3 = true := c3RootB0
theorem c3All : treeBlock 0 4 c3Check = true := c3NodeB0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3Lower : Lower 0x16e0 c3Stock 0x6a0 4 := by
  apply lowerDag _ _ _ _ (noAutos 0x16e0 0x6a0 15) _ _ _ c3Known _ c3Roots c3All
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp [c3Cuts]

def c4Stock : List Nat := [352, 2624, 18688]
def c4Fact : (Nat × List Nat × Nat × Nat) := (0x4b60,c4Stock,3,0x220)
def c4Cuts : List (Nat × List Nat × Nat × Nat) := []

def c4Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 9, 5, 9, 5, 9, 5, 9, 5, 9, 5, 9, 6, 8, 11, 14, 6, 8, 11, 14, 6, 8, 11, 14], rfl⟩

theorem c4Known : Known c4Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))

def c4Data (_ : Nat) : Nat × Nat := (0,0)

def c4Links (_ _ : Nat) : Option (Nat × Nat) := none

def c4Tags := dagTraceTags 0x4b60 8 (dagTagBases c4Stock 0xf00f 0xee5533 8) 2 c4Data
def c4States := dagTrace 0x4b60 c4Stock 2 c4Data

def c4Check := dagCheckNode 0x4b60 0x220 c4Chart (dagKnownCloses 0x220 c4Cuts) 0 c4States noMoves c4Links (0x70241609040240c09070141605040140c05, 8) c4Tags

def c4Root (t : Nat) : Bool :=
  let st := rootState c4Stock 2 t
  !dagAllowedRoot [] st.2.1 || dagLocal 0x4b60 0x220 c4Chart (dagKnownCloses 0x220 c4Cuts) st || (dagRef 0 c4States noMoves c4Links 0) t st

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4RootB0 : treeBlock 0 8 c4Root = true := by decide +kernel

theorem c4Roots : dagCheckRoots 0x4b60 0x220 c4Chart (dagKnownCloses 0x220 c4Cuts) [] (dagRef 0 c4States noMoves c4Links 0) c4Stock 2 = true := c4RootB0
theorem c4All : treeBlock 0 0 c4Check = true := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4Lower : Lower 0x4b60 c4Stock 0x220 3 := by
  apply lowerDag _ _ _ _ (noAutos 0x4b60 0x220 15) _ _ _ c4Known _ c4Roots c4All
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp [c4Cuts]

def c5Stock : List Nat := [15, 226, 1604, 5256]
def c5Fact : (Nat × List Nat × Nat × Nat) := (0x16ef,c5Stock,7,0x6a3)
def c5Cuts : List (Nat × List Nat × Nat × Nat) := [c1Fact, c3Fact, c0Fact]

def c5Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 5, 7, 9, 10, 0, 1, 5, 7, 9, 10, 2, 3, 6, 12, 2, 3, 6, 12, 2, 3, 6, 12], rfl⟩

theorem c5Known : Known c5Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) c0Lower) c3Lower) c1Lower)

def c5Data (i : Nat) : Nat × Nat := forestStripe 0x901172ae03350b009860000b2 25 0x21d505821088212a846203a8042228250094004e5469c34f945132a5103899839218a0f2851520f165022009d0464cc3923ca28ca882152082ca18c98814e94610f18804e84ac8cb2ae518db1962ec458822b45487d0d21141083c 6 (i - 0)

def c5Links (i t : Nat) : Option (Nat × Nat) := dagLookupLinks 0xa4148290520a4148290520a4148290520a4144688510a21442885019e33c2784f09e13c270ce09a330658ca192324222c408630c218430825041f93e17c0f45bb37060eb8952246480810e998524c3900e801 0x3a08721ce541c0432086210dc21b0435086f10d92baa3340ee608c43994531505f18c1417a7211a4b94ba34e09ad0d2e11441166527885626743ad8696089e08a92948728cc4f249850d0625ca49157c5518795089c088b290c4204ebe8c7b30ec9120839946e32d44191530105f28b465588289d4d189079188209d3d2a7230dca99942e36546498b91111e2030ac515081f0c341044104000f 11 4 9 6 0 4 (i - 0) (compactToken t)

def c5Tags := dagTraceTags 0x16ef 24 (dagTagBases c5Stock 0xf0f000ff000000fff00000ff 0xaaaaaa555555444444333333 24) 6 c5Data
def c5States := dagTrace 0x16ef c5Stock 6 c5Data

def c5Check := dagCheckNode 0x16ef 0x6a3 c5Chart (dagKnownCloses 0x6a3 c5Cuts) 59 c5States noMoves c5Links (0x60280c0a01828040a060240c090182404090601c0c070181c0407060140c05018140405060040c01018040401060000c00018000400, 24) c5Tags

def c5Root (t : Nat) : Bool :=
  let st := rootState c5Stock 6 t
  !dagAllowedRoot [] st.2.1 || dagLocal 0x16ef 0x6a3 c5Chart (dagKnownCloses 0x6a3 c5Cuts) st || (dagRef 59 c5States noMoves c5Links 0) t st

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5RootB0 : treeBlock 0 16 c5Root = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5NodeB0 : treeBlock 0 59 c5Check = true := by decide +kernel

theorem c5Roots : dagCheckRoots 0x16ef 0x6a3 c5Chart (dagKnownCloses 0x6a3 c5Cuts) [] (dagRef 59 c5States noMoves c5Links 0) c5Stock 6 = true := c5RootB0
theorem c5All : treeBlock 0 59 c5Check = true := c5NodeB0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5Lower : Lower 0x16ef c5Stock 0x6a3 7 := by
  apply lowerDag _ _ _ _ (noAutos 0x16ef 0x6a3 15) _ _ _ c5Known _ c5Roots c5All
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [c5Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel

def c6Stock : List Nat := [23, 354, 2628, 18704]
def c6Fact : (Nat × List Nat × Nat × Nat) := (0x4b77,c6Stock,6,0x233)
def c6Cuts : List (Nat × List Nat × Nat × Nat) := [c2Fact, c0Fact, c4Fact]

def c6Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 4, 5, 9, 0, 1, 4, 5, 9, 0, 1, 2, 6, 8, 11, 14, 2, 6, 8, 11, 14, 2, 6], rfl⟩

theorem c6Known : Known c6Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) c4Lower) c0Lower) c2Lower)

def c6Data (_ : Nat) : Nat × Nat := (0,0)

def c6Links (_ _ : Nat) : Option (Nat × Nat) := none

def c6Tags := dagTraceTags 0x4b77 25 (dagTagBases c6Stock 0x3e007c000001f07c0007fff 0xe739ce2d6b5acc6318c108421 25) 5 c6Data
def c6States := dagTrace 0x4b77 c6Stock 5 c6Data

def c6Check := dagCheckNode 0x4b77 0x233 c6Chart (dagKnownCloses 0x233 c6Cuts) 0 c6States noMoves c6Links (0x1c09058241009030240409070141605040140c05010141c04058101004030100404070041601040040c01010041c00058001000030000400, 25) c6Tags

def c6Root (t : Nat) : Bool :=
  let st := rootState c6Stock 5 t
  !dagAllowedRoot [] st.2.1 || dagLocal 0x4b77 0x233 c6Chart (dagKnownCloses 0x233 c6Cuts) st || (dagRef 0 c6States noMoves c6Links 0) t st

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6RootB0 : treeBlock 0 16 c6Root = true := by decide +kernel

theorem c6Roots : dagCheckRoots 0x4b77 0x233 c6Chart (dagKnownCloses 0x233 c6Cuts) [] (dagRef 0 c6States noMoves c6Links 0) c6Stock 5 = true := c6RootB0
theorem c6All : treeBlock 0 0 c6Check = true := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6Lower : Lower 0x4b77 c6Stock 0x233 6 := by
  apply lowerDag _ _ _ _ (noAutos 0x4b77 0x233 15) _ _ _ c6Known _ c6Roots c6All
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [c6Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel

def c7Stock : List Nat := [27, 418, 12424, 24848]
def c7Fact : (Nat × List Nat × Nat × Nat) := (0x71bb,c7Stock,5,0xb3)
def c7Cuts : List (Nat × List Nat × Nat × Nat) := []

def c7Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 4, 5, 7, 0, 1, 4, 5, 7, 0, 1, 3, 8, 12, 13, 14, 3, 8, 12, 13, 14, 3, 8], rfl⟩

theorem c7Known : Known c7Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))

def c7Data (i : Nat) : Nat × Nat := forestStripe 0x51 7 0x1e 1 (i - 0)

def c7Links (i t : Nat) : Option (Nat × Nat) := dagLookupLinks 0x9 0xf 2 1 4 1 0 1 (i - 0) (compactToken t)

def c7Tags := dagTraceTags 0x71bb 25 (dagTagBases c7Stock 0x3e007c00003ff07c0007fff 0xd6b5ad35ad6b4421084108421 25) 4 c7Data
def c7States := dagTrace 0x71bb c7Stock 4 c7Data

def c7Check := dagCheckNode 0x71bb 0xb3 c7Chart (dagKnownCloses 0xb3 c7Cuts) 1 c7States noMoves c7Links (0x1c070681c18070401c0607070141a05060141005018141c04068101804040100604070041a01060041001018041c00068001800040000600, 25) c7Tags

def c7Root (t : Nat) : Bool :=
  let st := rootState c7Stock 4 t
  !dagAllowedRoot [] st.2.1 || dagLocal 0x71bb 0xb3 c7Chart (dagKnownCloses 0xb3 c7Cuts) st || (dagRef 1 c7States noMoves c7Links 0) t st

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c7RootB0 : treeBlock 0 16 c7Root = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c7NodeB0 : treeBlock 0 1 c7Check = true := by decide +kernel

theorem c7Roots : dagCheckRoots 0x71bb 0xb3 c7Chart (dagKnownCloses 0xb3 c7Cuts) [] (dagRef 1 c7States noMoves c7Links 0) c7Stock 4 = true := c7RootB0
theorem c7All : treeBlock 0 1 c7Check = true := c7NodeB0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c7Lower : Lower 0x71bb c7Stock 0xb3 5 := by
  apply lowerDag _ _ _ _ (noAutos 0x71bb 0xb3 15) _ _ _ c7Known _ c7Roots c7All
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp [c7Cuts]

def c8Stock : List Nat := [29, 3588, 13320, 26640]
def c8Fact : (Nat × List Nat × Nat × Nat) := (0x7e1d,c8Stock,6,0x611)
def c8Cuts : List (Nat × List Nat × Nat × Nat) := [c1Fact, c2Fact]

def c8Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 4, 9, 10, 0, 4, 9, 10, 0, 4, 9, 10, 2, 3, 11, 12, 13, 14, 2, 3, 11, 12, 13, 14], rfl⟩

theorem c8Known : Known c8Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) c2Lower) c1Lower)

def c8Data (_ : Nat) : Nat × Nat := (0,0)

def c8Links (_ _ : Nat) : Option (Nat × Nat) := none

def c8Tags := dagTraceTags 0x7e1d 24 (dagTagBases c8Stock 0xfc0fc0000fff000000fff 0xd34d3469a69a1451450c30c3 24) 5 c8Data
def c8States := dagTrace 0x7e1d c8Stock 5 c8Data

def c8Check := dagCheckNode 0x7e1d 0x611 c8Chart (dagKnownCloses 0x611 c8Cuts) 0 c8States noMoves c8Links (0x70281a0a06028160a01828040a070241a09060241609018240409070101a04060101604018100404070001a00060001600018000400, 24) c8Tags

def c8Root (t : Nat) : Bool :=
  let st := rootState c8Stock 5 t
  !dagAllowedRoot [] st.2.1 || dagLocal 0x7e1d 0x611 c8Chart (dagKnownCloses 0x611 c8Cuts) st || (dagRef 0 c8States noMoves c8Links 0) t st

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8RootB0 : treeBlock 0 16 c8Root = true := by decide +kernel

theorem c8Roots : dagCheckRoots 0x7e1d 0x611 c8Chart (dagKnownCloses 0x611 c8Cuts) [] (dagRef 0 c8States noMoves c8Links 0) c8Stock 5 = true := c8RootB0
theorem c8All : treeBlock 0 0 c8Check = true := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8Lower : Lower 0x7e1d c8Stock 0x611 6 := by
  apply lowerDag _ _ _ _ (noAutos 0x7e1d 0x611 15) _ _ _ c8Known _ c8Roots c8All
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [c8Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def c9Stock : List Nat := [480, 3648, 13440, 26880]
def c9Fact : (Nat × List Nat × Nat × Nat) := (0x7fe0,c9Stock,5,0x6a0)
def c9Cuts : List (Nat × List Nat × Nat × Nat) := [c3Fact, c4Fact]

def c9Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 7, 9, 10, 5, 7, 9, 10, 5, 7, 9, 10, 6, 8, 11, 12, 13, 14, 6, 8, 11, 12, 13, 14], rfl⟩

theorem c9Known : Known c9Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) c4Lower) c3Lower)

def c9Data (_ : Nat) : Nat × Nat := (0,0)

def c9Links (_ _ : Nat) : Option (Nat × Nat) := none

def c9Tags := dagTraceTags 0x7fe0 24 (dagTagBases c9Stock 0xfc0fc0fff000000fff 0xdb6db66186181451450c30c3 24) 4 c9Data
def c9States := dagTrace 0x7fe0 c9Stock 4 c9Data

def c9Check := dagCheckNode 0x7fe0 0x6a0 c9Chart (dagKnownCloses 0x6a0 c9Cuts) 0 c9States noMoves c9Links (0x70281a0a06028160a040280c0a070241a09060241609040240c090701c1a070601c16070401c0c07070141a05060141605040140c05, 24) c9Tags

def c9Root (t : Nat) : Bool :=
  let st := rootState c9Stock 4 t
  !dagAllowedRoot [] st.2.1 || dagLocal 0x7fe0 0x6a0 c9Chart (dagKnownCloses 0x6a0 c9Cuts) st || (dagRef 0 c9States noMoves c9Links 0) t st

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c9RootB0 : treeBlock 0 16 c9Root = true := by decide +kernel

theorem c9Roots : dagCheckRoots 0x7fe0 0x6a0 c9Chart (dagKnownCloses 0x6a0 c9Cuts) [] (dagRef 0 c9States noMoves c9Links 0) c9Stock 4 = true := c9RootB0
theorem c9All : treeBlock 0 0 c9Check = true := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c9Lower : Lower 0x7fe0 c9Stock 0x6a0 5 := by
  apply lowerDag _ _ _ _ (noAutos 0x7fe0 0x6a0 15) _ _ _ c9Known _ c9Roots c9All
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [c9Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def c10Stock : List Nat := [31, 482, 3652, 13448, 26896]
def c10Fact : (Nat × List Nat × Nat × Nat) := (0x7fff,c10Stock,10,0x6b3)
def c10Cuts : List (Nat × List Nat × Nat × Nat) := [c5Fact, c6Fact, c8Fact, c1Fact, c2Fact, c7Fact, c9Fact, c3Fact, c0Fact, c4Fact]

def c10Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 4, 5, 7, 9, 10, 0, 1, 4, 5, 7, 2, 3, 6, 8, 11, 12, 13, 14, 2, 3, 6, 8], rfl⟩

theorem c10Known : Known c10Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) c4Lower) c0Lower) c3Lower) c9Lower) c7Lower) c2Lower) c1Lower) c8Lower) c6Lower) c5Lower)

def c10Data (i : Nat) : Nat × Nat := (if i < 6144 then (if i < 3072 then (if i < 1536 then (if i < 768 then (if i < 384 then forestStripe 0xf10003543cc00062c76c000b58e800014b1c50002563740004ac6c0000950d280010b19b0002143200003ac614000758bd8000ea1700001962ca0002ac56c000550a880008a1460000d62780001a84cc0003489400004b11e0000942260000ac424000150800000091 35 0xd5b54d4b2899a6493a4690a368ca22881765d15e2864bc8c88710a20c40c3067cce99532849c9291015e2ba51c9f92f2364643786d0ae0ec13811a71111ab354676cad94a652e656c428810aa1441cc3067ccf19532849e9351ba212b61b4358570aa14c2883d0760469c44688910a194306accf99b332660ca9942664c89392624a9224688a205d9745795a559464f92e4a9264691810e214418810de1b433863a7111a224428650c1ab354cfb3aca2669924e92a468da22881725795c51944286214418810de1b43586907e0f41d8390234e2234448850c1ab35467cce9953284cc9912724c4849011b2348ba2c88a205d15c56954519444f118218842086e0da18c308570aa13c26c3067ccf19d32849c9311b232446884af94728a4ec979272364642983f07a0461833ecf33acab2893a4c8da328ba228815e571464f93a4bd2746d191bc6b15c4f12c3f0f437ceb2aca17228e4ac408690aa1462143c860d49a834e67ccf19d32aca26297a5a93a4c8da328ba22881725b96c5a15eae51a853e9749a3518361a8d0562a130903e07a0d4138250460840ec3267ccd19424e498929242468da348ca228815e559465112e4a926469181b86a0ce1942b85507e0ec1b82703e04c08c3067ccf19d32aca24e932368ca2e88a205795c519424f92e4991a8c9bcd6572a93c963f1b89c4a230f84c223e 14 (i - 0) else forestStripe 0xff000a563ea0014287a8002758ef8004cb1d300091858e001130aec002061580003eb1a4000758532000e2c638001b58c180034b1780006562dc000c2858c001758ab8002ac24b0004d84800009ac4d80012509580020b2200003d622c0007a842c000e58800001ab1 35 0x6aad4519a210d20f41cc3c860d51a9350678ce99425c936438ce215b55d51543464831f46d15453d5350466884968690a30f21c2644c0900a912a2302104003804b0c99b33466493922232440578ae15a2b04f09712c2562320de0ce09e07e07a04e046026022a74a704cc4bc4b42ee10e0fe0f686586149d48d2bd0dd0cd0c586486049c48c2be0de0cea716a96a14850c50c186067866446445c28409c09a12c24d3aa70d59aa34e674ca99417610c1f83e07a0f286586149d49948d4454412bd0dd0cd0c9a7088c888864862d5daab5365299d3295f2aa544378670c70c19f33c656ca527a4d28e4fc9e85709e12e9c4446acd519d2644c24a41d8398850c1a934e698d219f33c674ca99424e49a8dd1aa334628b4b996f1061fc3dc3267cce99424e91e458de358ce238855f55c6f19f3aca24a9223646688d10c3049c931112202bc508a012e2544988d1180dea718896a94cd4c94654454412e986067c67865049c49846e4464422ba0ae0aa0966756556512e1289281045041a7088d112214306acd51a533e678ce99c32a6509993224e9364b88e215d55d56c5713c4bceb288d17056022085a465ac6588b10540a591ea3c73a6509111b23446444255ca394525e4ac8d9190d619c32d386acd219d32aca26696a4a8da328ba22881765d15a561465092e2330ca1833e66ccd19532849c9191b23245c8891015e2ba55ca394327e4bc9391b2334e22344488510219430 14 (i - 384)) else (if i < 1152 then forestStripe 0xfc0013d43e00026b0b98004c50ee00096a1d20012d438c0023b0ee4004069d68007cc2a1000f1852a001d30a28003958c000070a175000dd62d4001b2c5780034612a00068a149000cd627e0019284d4003050958005ea120000b5642c0016a8428002b610000056a1 35 0x20c7d1b45308c11ceb288ca20509181a054140240424811018848788606a46a06786746504c44b4498464440575454ed394b52520c811b45514c4d0f4350473aca65b8ce214ed191a4550f734ca2468da348ca228815a559465112e4a92646918198561503e0d83209c07c04c8cb8832031a31430f30e31a21520f20920828c848b334d946ca2459220a1e30c16a0a4c52424a98784301aa09884c24ba2a666d65565128d27d0ad86467c66c66865465049c49628e27e0ae8798616996914c94c149949127586467c66865248e48646a45625624e0764654410f18788708606a46a067aced94a634c2574a294328246411c3c8750e2182629864d8ce215b736ccb2aca15a56156519444f91a23215e1e430698cf1942644c49812e24c494880b615c09a1261933e668ca12724646c8d1112202bc558aa14628a07e06e06a8798616a96a16794994652b92b1041878698ceb28992629824a912408d232881745b1444b12a25249435c3267ccd99524e4888d9192202bc570ad15855d474fd3d4bd2d4ad1b4645713e328816a4a918cd7298de358ce2155d475152f4ad1b467508ca205c4510f734ca24a922368d23288156519444b92a46c8c85507609c08a62cc18cb10542a814aa8c480e68ca15a561565194446918198560e83809822078120228798616a16794c94c14992b92552310d986467c66865093a4a922368d22057956519444b91a4606e1a854 14 (i - 768) else forestStripe 0x8480110b27f0010eb1798010cb1748010ca16f0010ab16880100d363000f8b25c000e8e456000e0c250000dac249800d2d344000d0b13e000ccc238000c4c331800bcd32b800b8c225800b2c220800b0a11b000acb216000aca110000a8c20b000a6a105800a2b200000a0b1 36 0x54c9d91910a20c40b3ae5192b105589011522872a65046e8bd11a210aa1469c4448850c1993306509912624a492884ba9532864ec9191910a20c4086d0ca1861833ecf33acab2893a368ba2a88a205795c519445094027e46c8c86f0da15c2784b06e0cc1381f03604c08c42862b3b594a90d442945440a1b50d2c310368ce3674b285a80620cef94e21a8b8cd11a2107e08d116208d50fb9d338650496124844204180461197445d1070d5c1f76755a44a805a81a8022c08778630db88687a8768728626a60da0ca8a16d16a188487886369767b66746728709b676652a81491a708888848604c849a24909580eca81a70e1d50c249922083651416d0a704a8310887b0c5a9b4b67aca531a5d4b29349e85509b16130128072a816d16914f14618746a46986746504c44c04884684648841b4194cebca38cb883562ce9ca19698c98815098c888844202312470c24992208b5450a28112a88c41b26d0c4221e10c06a667a6524c64b649a4422e62ba0aa8b12e12810418b06c04e38b22e22b2042a816d16913112818748706a469867465098e61916358ce215cd6b5152b4646b19632881424ac8c8530a20ec08b28cb58cb10568a854632524848c8da228815a559464b92a4991a46066190561503e07606e04e03e0260228811018848788606786746704c44c09364b885735ad5d4ed2b464831f46d0ec118ca202043483d07208511620a5d4623443c8710939824830010310a1e4306a4d419e33a6508a91415c288508a0118 14 (i - 1152))) else (if i < 2304 then (if i < 1920 then forestStripe 0xfd0029d63e600532879c00a4616e80148a1d40028d2390005030af0009d615800136c2a4002658532004c2c638009758c18012cb1780025562da004a2c588009258ab80122b14c0024162820047ac4d8008e58960011ca12100235622a0045b082c008b508000114b1 35 0x442574a293b2724b492885864cf99424e498929242368d6338855f55d475152f4ad1b4646f1b6228812e24e2362326756716514954412852752452310d186067c678ceb2893a428da3288a205795c519445091a4606e2b95496371989c3e1b09846551a8c1884c1e027a714b52d50f90f186486049c48c2bc2ac2a40dc0c80c086686249e48e2be2ae0de0ce0caa716a96a14852a586067866646645e27e27609ea716a96756512d586486049c49848c4464422be2ae0dea718898616a96a56514c92a92a52a186067ecf595b2949e9349f93d27615c27d38888d519d2644c24ac9483b07310a18352698d219e33a6509311a2324628b4b996b1061f43cc3267cce99424e48c9111b23446688d1095f2ae1bc33865a70d31a433a650969252324430ca1824e48c911112202bc558a112e2544988d118a7311618b556a6ca532a4548690519a212eb4e222354676ca532a4b2ea5c4a2941860cf99e32a6509392615e2ba56ca394528646413d3888910a1834a664cc19426449a92d109752ba54e9c4448850c1aa33a668ca1322444868d519a312ea5ccb895d2b65648c8258850c1aa352d433cceb2898a5a932328815c5113c4e9384b12410b0c99f33a6509392624646c8d119222440578ab14628a25e25624e2362320de0da675651495465441275231860cfb2aca24e8da328ba228815e571464f93a4b9262364669c444885102183546a4ca132242464880ba15a 14 (i - 1536) else forestStripe 0x828019ac27d00198b17780196b17200190b26c8018eb1670018ab26100186c25b80184b15580180c24f8017cc24980178c24400178b13e00174c23900174a1330016cc22d00166c22700162c22180160b11c0015cb1168015ab11080156c20b00154b10580152b10000150b1 36 0x2e3033a7288a8868626aa2ea2e22ba2b207a0768b1481884862d55a9b5167aced94a6349a8cd10975674ca125248466884a293b2724b492919a71111aa264464880ba12c46794a3545a8859d728c59882b8544a81901141700c0a71112214306a8d299d3284c8931252202e8570a913c4e4919212321359d728c69882b8558e909691922025824a4812e1a706746504b44944644402882742582300a8078a710c19d3284c8931212404688b11015c2b4550a213c232a91131a708888848606a84c84844644402e825824823010a07a8616796696514990d90d186067c67865465049c46c45e44644228a0da0aa0a26a14b14914511310f1a70888884860cc994264498929242202e8570a913c2444604206c0d60ca09a07a06a022691131101071a708888848606a8674ca24c90a348815a51118210822006c1a86808810a724b62d686586149d48d2bd2ad2a586486049c48c2bc2ac862276272a716a96756512d92d52d186486049c4984402ac2aaa718898616a94c92a586067c67865465049c49827c2740af10a18352698cf19d3284988d1192302e45a84107c866cfd9db2949e9151ba35466884af9570de1969c34c676ca52da4b4668869c444860d5132244484901192202ea86167d6556512bd2b927d27923523186067c67865465049e1b42ad3888910a1834a664ca13224c494880ba15c2a74e222442860d519d3284989091a2321082084006c0d61a4118118850c1aa3526a0cf19d3284c496926232 14 (i - 1920)) else (if i < 2688 then forestStripe 0x8880216c28280212c27c00206d375801fad36f801f4c269801ecc263801e6c25d801e0c258001deb152801dab14c801d6c247001d6b141801d2b13b801cec236001ceb130001cac22b001caa124801c2d31e801bcc218801b6c212801b2c20c001aad306001a6c200001a0c2 36 0x26022a914b1491131a708888848808606a86a46504844544422ea2aa23210a0a60460226a13111310a107186065046444317182ac14607b538c4274e22d9084a2c34e088843a19d09282ab5391aa8ca44b1d38a2250c26a92448ae50c1678b3a5942d40a726aa65249649246644210aa708888606a86504c82b80d84f34932530738a14918848606986786746504984644402e42db862676652496442a91311a708848606a46504c84644402eb2872338726a2312a718898858616656512e92b5231884862ccd94a4b442ce99c328464880ad1582844602a03c86292d1095d860cf99e32a6509391b232440578ae14628627e25e2362320ca0ae0aa07e07aa918b12e1131a70888885102183546a4d41942644405d0a11181041501e03a8870c51095d1030c19f33c674ca99424e4988d9192202be2ba28e27e25e2362320d60ae07e0766a14c1131101a7088910a18354674ca13224c494921101742b8568ac1181060da0aa0a68858614954412b91010d90d186067c678674cab2893a4c8da328815e571465093e469181a8560aa03f01e8ceb651942c8c61534e089069c09904b825a12c05d010b0fb0f3a724ca4ba2ea10a0faa714854812b10c14e0120a726aa6524ba2ea0fa4b10f1a708888606a84884844802b82aa0ca0c26714e13111311218848606986786746504b82e82da08503e94e269933a994492a4652209a434e08603541320910482466442a718898616a92e92b986067c6786546502b82880774b2a718898858616956656514c9499495441690670310 14 (i - 2304) else forestStripe 0x8500286d37f00280c2790027cc27380276b26d80270c2680026cb26200268c25b8025cd35580256c24f8024ec24980248c24380242c23e00240b1380023ac23200236c22c00232c2260022cc22000228c21a00222c21500220a10f8021eb1098021ac2048021aa1000021a91 36 0x44215d035814c861b3cd276933465a22d1065730d5d3844230c886349f0db88686267a4c62e686567d67565149d2bd67467065286149d4654614454410d9a708888748606a86504c80d8ca51ba3544688595728c6d88319230444880a114025c23365665286165110186067c67865465049c4984444402bc574a392f25646435b2ae511a3942364688891014628825e2320a686167d6796556514994692b92890d56546500d00ab051911a8856c1d389a64d2a69126484254e1698a6444231606934b30f3a7288a87666a66666249648a2b60ca0c28a12d08834f3253a724ca4c646644225a25607a8614990ad8b06608626aa67a6766524ca2e610a661121a706a86746504544504430fb2d20f2a718898616a96a56514554412a90c9a70888862cd598b294ca55432861860cf99e32a6509391722c45344744328f27f27b0af09f09b6a24f22528a16614918848626a669a67a6766524ba4564522e64c1491a706a86504944564524422ea2b62b228a28628223210a491a708888606646534cb49b4432eb0db6a23122b22820428716914c16a04903122e24c10c1a708888848606a86946746504844402e82b82b724b09b6a23122e28a16c14e14912b1251121884860698cf73bca65d8ae215b55d515435051920c7dcc2482e34e19d328454880ad1442845008c0840d41a029022022a718616656616514994954914412e92b5255231864860cfb36cd32aca2468da2e8aa228815e5595451944a15027d1a8c1b8d8662b1489c3e1b098441e 14 (i - 2688)))) else (if i < 4608 then (if i < 3840 then (if i < 3456 then forestStripe 0x86802f2d380802eec27b002eab175802e6b16f802e0c269802dcc263802d8c25d802d4c258002d4b151802ccd34b802c8c245802c2c240002c0b13a802bcb134802b8c22f002b6b129002b2c223802b0b11e002aeb118802acb112002a0d30c0029ac20600292c2000028ec2 36 0x6a635122871036a1890e9c4d3265126491041f28b0d481a809e0252a718898858616a94c94c12552510d98b08706d04800f0a7311618b556a6cc594a6545a55432c508808c04c0908870c5a6b3d676ce594a5d49a92d108850fb101a8260a726aa6524ca4422b62b227625623210a8b14b1a708886a86a66524ca4564422eaa916914912b109186067867467065049a2ba2762562322e1a706504944402d42b42542301080d40d2076022a718898818616a56514854654412e9285231864860cd99532849c9111015628c4f89712a2344603706c0ae03b0138044a7116aa1930c12ac86e69c11108743541a90d4049a2b62a60d686167d66565546d46928d27d0ad0a5a706502d786686267e67666e6566522be2ae86149d495455445a7069ad2da4b3b65292d10c32860919222224405788c06e6a6d4594a634434e2214306a4ca13224c4945d0b917023204a046042a718898616a56514c94c12e92798848606a4696ced94a63496884ae94527a4b441c3267cce99424e48e46e4664464422be28e2862320de6756512b52b123186049e88d1095f2321bc2985106e09c09811a71112183546a6ca4ba9552a65449d91910b0c12724a444880af15c24e46c8c86da7110a182644b49111017423021036050652a37519a88d44285742aa0dd02681169c6d2ba70b5444234e088b8636ab8b26728858616a9679a706a84944904644401086776538868626666524954914654412b186049c4984644444422baa718896a96514c94412e91050d586067849c498444 14 (i - 3072) else forestStripe 0x8800372a1828036eb27c00364d3758035ad36f80356c26980350c2638034ac25e00346b15800340c2520033ac24b80332d3458032ec2400032ab13a00326c23480324b12f80324a12980320c2248031ea11e8031ac21880316c21300314b10d00310c20680306d300002fad3 36 0x9764b916358ce215b5454b52b4a46b18f36caa4a8dd19a212aa51c9e92f25a4ac8c85709e4aa8d518c6444286b434a0f506a92b08d84640a602700988c9460d3821809680fab5129c6d2b671a32ca161336c1442618293149092a49434e08728626aa6520fa8816a14c1a706946746504c84944902784f24c22520728b16c16914914618788606a86a04b84804644430fb6c2a714b94954654412b5285255231860650464440862ca527a4d46e88d1095f28e4bc9592723646437c406a32e3a726a66766524b64964422b20aa6a14c12e18606a04674432a728725723345627267967166d45d27d279a708604b6232d1865034652308a154e1870b54521218186443019b0cc866246645e28609e09a0928616918848606a4498490254250a730c5aab4d652554a886d8650c19f336654ca12724c48e28e27e27a0ae0aa09ea716754c94c12510750718848606a6d35a4b3565293522a354668c5169731061f43cc32cfb36cab2893a46912368ba2c88a20579561b8660caa718616996916756514b546544186486065049c48c4888de238855f55d4750d2f4ad2746d19ceb2856144282a718896a94654412e986486067c65048c46c4444402bc0aea716756514c92e92e1289281045041a70878860694690676ca526a4b4425d4ae95ba70ce9942644685d0b81580460428616914b54654412b928125967466c65465048846c45aa214aba4fd25e92b48da4650d686769c54e186443012305788b2d3922290ec67a15b04874e265107ca9c311186087c69c0d50 14 (i - 3456)) else (if i < 4224 then forestStripe 0x8a80418d38480410c27e00406d37800400c272003fcc26d003faa167803f6b161003ecd35b003e4c354803dcd34e003ced348003c8c241803c0d33b803bac236803b8a130803b2c22a003a8d324003a0c31d80394d31700386d31180380b20b8037ac20580376c20000374b1 36 0x4b224b11085ac2b61430a084ac232538a9c29690f4c401a80240a734cb2eb0fba7288a8626aa4ca0c66d14618848606784c849a95b0ac84ac23253892d41ea864c3052729190dc8666180120a726766520fa0f60f286586149d4410cd0c9a708888748606aa4ca0c68858616a56996796514994692e51050f586467ccef2993e458de358855f1bc67881425012e46918a730c5aaa6548a90d20a334425d61833e654ca0af15c27e93d48da4650dab2b19481540a2430c316ce24f12645190888884ca388388a8820face9ca15c94618c88888801a80f8048022332d986d82a70b4c53225d10f4d381aa0d3069434813205d0a73063830c245a7235519d8ca40fa07929c6993075d3822210e88636ab6970c7a916916718888848808606a46986786746502ea08304874e26a933a99448ca44107ca9c11108603541320968443a7288a8626aa69667a66a6524ca2aa0c6671491884860d4f4dcf73bca64d90e358ce3120f3aca2328815a2b328b287233a7288a6aa4ca4b64422ea2326514954416c06a295904c8204885c30d9d6ca3495880c3661a386106299d0ca09248cb8834b3882ce9ca18d15c94618c88804b01a8048040466a4901d8d2b691b28ca2612ba8136091850e94b095c48d04604672318a1c46606733b594a2050aaa3311188840d603f09530c054e31f2b65251c9f85709e12d95728a8d4fa2b44ee500670636922862822320468614994654410c90c50c165465028e28a23209e09a8616956916796514992b909567465048c48a90d20a3746a88d1095728e5141b833878d499d328 14 (i - 3840) else forestStripe 0x8a8049ec2848049ac27d8048ae47780486c27180480c26b8047cc26580478c25f80474c2590046cd35280460d34c8045cc24680458c24080454c23b00450b2350044cc22e80444d3288043ec22200434d31c0042ec2170042ca1118042ab10b80426c20600424b10000420c2 36 0xa7388b8636ab0c7a724662ea86586149d2b90dd86067849c49aa718896a96754c544125986067849c4982bc2b423423004a21856a10284860d9e3674ca130a8e182678aa018805a81a70222087a8768724ca4ba0f6a718898796754c94b98a06d06a00c088686269669267a66646645a28609a0960926c10f16a04c44ba4b249a4664420ca0c60c22a188486067849849444027827209686167965149927909567465048c46c46844425c24c24a07e06e06686167949949125107507186067867465049846a338cac608386133c99d4ca2499234918514167088041c310886333b840c1b607b03991aa8c525683b5943108860350126092007607267565146d46946544125507d079a7087467867049848a0f686586167d66d6652bd0dd0cd0c586486067c66c65446e2be0de0ce8858616994c949949109509186467c67465091d22a354564ac1b8350660c594634c65883301400440426514b14694654418848606986786746502e42e00d80d40d205502480f407603929c65020915385aa2ca10f8c32218093849b4430cf0cb8826a24c26a56756514954912894904603104ba23311085d4a7116aa1930c12bc9564372199a7026409d012086249a25624e06e06a062a714c94954410f90f186486065093e4d91e378d623885471bc671972aca2368814628a4fc9792d2364642b84f09b4e1a53284c8880ba15a2b286149d4854454412bd28528106da706a84944904642e82e2564118218850c13125c4b09311015c2845009612a25224a10667d6512bd2ad2a928d2892352310dd0cda704b8 14 (i - 4224))) else (if i < 5376 then (if i < 4992 then forestStripe 0x8d0053ec28680536d38080530c27a00522d3740051cc26d80512d3678050cc26100504d35b00500c256004fea150004f8c24a004f2c244004eec23e004eac237804e0d331004d8d32a804ced324004c4d31e004c0c218804bcb112804b8c20c804b4c206804b0c200004a6d3 36 0x44225a25625207a076072a718614b54950f5a708604b449448615b29c65d32e5854c29614307983ac1c604369125a43d30c849f48f0df0cfa7288a4ca0761010a90718606780d407c04466b05321874e24c903aa1834e066408404102000a804c01d00e08626624560de0d607e0460260d10a90790716500a407c04c04a82359881446a5b3cd99650b0a9890a9c30c12d887c62c05000a3a7286266a4ba8a16a14810c1a706a869446446045828409a0491a862436c1350a2c26210d083869c0d506a43501a50ce86522e60d60aa0a604a0460228858610d90d1079071674654ca4571545309c2508c1192a348aa284a83c0e83849646e45e45625e07e07a06ea718612d90f90f18648606546532bf2ab0cf0cba726aa252076072a716994c909186486049a48e25606e06a062a718614c94994954410f90f18604b049a492a716a96512e90a90a107907186486049c49848c44444295f41fa0f5076827412a08d022890e9c45b20f90788b834e088a33d0ae856c2b2270e9c4ca24b907aa9c3111860a5c69c0d500c686144894e3651a5cd1061f3a70c446182d514c897441128c8046a58cb86263071c42a184cea10103c81c54e02d816803e01e80f28658612bd2a90cd0c9a708886a84982b82b42b00d40c4862cfd9eb2b46e8d4a39452865049f85709f4e19407c0f60f28658614454412bd0dd0cd0c9a708748606a86504c80c68614992e104504186067c67865465049c4982b82b425c23204e04a0466512a1a708888606a84884842b82b410810410285341ea0ed07281141e94e26a907aa202241a7035419c01f0 14 (i - 4608) else forestStripe 0x908067cb2898066ae48300654d47d0064cc2780064aa17280644b26c00634d46480612f55e00604d356805e2f54f005bcf549005aec3428059ed33b8058ce43580580c32f80576c32a00570b2248056cb21e00562d31780556d31180552c20b8054cc20600548b20000542c2 36 0x886aad4586b98494a44c65882ad558a794b295518a3007641c904640892321a872b1811602181c2870530166419402b40ac0515a32d414b8946407603901180442a9b28b1045c16506580b8066b6532a728b0478720a20728712e166866466065048844056d595152d464658ba2a88a204b918148501383e0f61bc2784b04e08d710a2cd39453aa311921d438cc05040d20510b87543871c20f2268830d5868c2660f3021b34194046a25c3d307260d2e1a5c30286068b4890cd1994326046506cd0994143804c3c39999aca52b691953069124652208ad456227912c88c44602b6046401d8039002209830955918b6a144625143b3446508900a1c035008724984a208b38f4c1f0e39a87438d4c1a9829a8426070a0ed415300b5005079369264ae4660964ad465924933923d22cc2cd1cc14a86a3941e1cc9068729714a8ad24669822c08656202143853021402822187465ca272898a0669159a425519a36688aa269052104801150cd59158858bc8b48ac4f44ac464cd356308b5c2cd1881cd0915885cd4914884d23cc3d229825c20e29819010e1d205c0cd521a210d61a41e8114815c39a3324888c91013c2744e4969190ca0f4b8420e68cc8aa1422544603606a0d009a835412a08d022a34c9560eb12136849420e188412a09400e8073188c2860e388505482840f207124a51a28b125483a52508d846a45e25e25607e06ea718612d90f90f1a706a86a444025825725307b077073a728624b6496486a718614b54952b5a70d4da5a632ea1542883d0721522843cc688b09503a06446e45e44625e07e07606ea718612d90f90f50f1a706a86a4 14 (i - 4992)) else (if i < 5760 then forestStripe 0x980086ec29200864c38c8085eb28580824e57e00800f576807e0f56f007b2f568807a6d36180790e45b00784d3540076ee44d00750e44680744d3400073ad33980726d43280708e42c806fcc326006e2d420006dac31a006d0c313806bad40d006acd3068069ad40000682d3 36 0x65346b4432b72ab28b06b0672b20428714812e12516644888cd8854f54b54ad4651449034f24620ea08a0424e11a00e0cd594a4b46a884a28550a60f41d8114b18a2940680a0927031c4ae52b846611978c594164ad51950cc328fce23284980f3006520d438107142b259608ae1c502090d0e081e202c30465085509980b34065210e3c107248c48170e2a184b329668eca1d223b3456a081a0c101a44045af0e5a18aa43566a4ca499a8329067570e1a1c2a32344070e061c0260066ab31594a8d544295b41aad244c217121c6d434912485260928492c35b6521a47691a1c52514944280ca222848a020a4a1c12404ad0287123994a88c4424389a445c2664b285222909480a204262980042d2ca2e299996524a9928a41198721a482e221c58711202668194048bd1af443e1ca4c2a1c92e253080d181c604192238705a818700300666b29426a144669b28d1a64b3079878a1c2981668330194092846aa214a2a465872334d996cc3651918c342cd065023411005505150aa853408acd3651a60918498166872822a1cd06502340a20692998a86219a848a11984421307669594546959844809a404c00940d259255c55455c40c4cd29128ca8824b20729815010819801460431414949ceba55d5483c3909454a443191880e5022e11104f44bc4ac4649835035c29215c15019108c88805685604b04ad46508d8c45c4ca38abcd2ca256a9615c15019108c888054da7ad2d691b08dae295153095649024393a485032d1632794066b32999aaca587214121c6cca65114488c4cd0650234110055051486a52912278cbc41d3ce9674aba31e608953461a30b503190653b35994ccd5652c390a090e36653288a244624c0b3419408d0 14 (i - 5376) else forestStripe 0x9e00b1ae59680ae6f58f00aacf58780a88f57f80a3f067880a2ae470809e50669809cee462809b2e45b80996e4558098ec24f80984c34980978c3428095ce43b8093ae53500922d42e80904d427808f4e421808e0c31a008baf514008b0c30d00894e40600884e40000874c3 36 0x2046490ca3e30e923232b882d18b0f2e208201f285ca0a2028c073804934926594c2317466a885524a08148822144618386a74b0c0e0c101c3806934145da4a069404290e42184b3c965124f242a4b506460a9211a41150028240839a45c3858608cf1194224c407490e0d2c102022d021204340020087236a21871f871c4b17665587122e100a0f040f870949074b0665034602464044292c82b14a058710b44664d943440ca23258c8c30a8cb422808a800723691f28164c1527156a116a0c6a0a6a09870849046743498387028701870087292ca872599866221c7871a1c569161c4870ca0287061c04800b408734b8d872c28b4624a07491994428908c404500840a0d24249001c04b3519b442e1c98715a444c11213454c953074d9824408a0187012004c30934964422b62aa28a06a6a12b10418704c04802e0250ccc56c5644f44641438824aa4620ea042901ca04f04600e808e04698588456c464d431a30e3d42d411a11419809000e04674add2b349ed233435d047408d49252c866559c4464e1c14c05240ce4140fd43558d083568c8c2d70bce245088c197064a8d2a246091804ada32d18e136882a31422a08546a2310268084881a58c3c72408a7283879d2cdd25c866411146cd26511448903ce8668328121046a110824a01a84c1c9072818a0524102840711a82870530107061c08844ac4640ec044ce39238ca8824620425011418c88804a823260ecc08993912a170e289c48509490e0e1d2c293854c0898089c13340ca58d58851550f5d44d431a31438c98814a94610c95000c0103034b072da8a03283490a2530848221c749141c54b1110025408c00660088671d1462819195870d2438709991650425166819906601940927cd6ca68d68ae4ae0ce8cd88518d504ca2512462121cd0 14 (i - 5760))))) else (if i < 9216 then (if i < 7680 then (if i < 6912 then (if i < 6528 then forestStripe 0x8f80c66c38980c5ac38380c52c37c80c36e47600c2cd36f80c20d36800bfcf56180bead35b00bd8d45400bc0e44d80baed44780baac24100b9ed33a80b92d33400b8ad32e00b84c22900b82a12380b7cb21d80b78c21780b72c21100b68d30c00b66a10700b64a10000b42e4 36 0xd45185cf4ca4134124ca3133922ce9ca19318d18a94a9920985505085ca3573513463d22ce9ca19319098d18815115600849034a318392a8ca8825724f24b24aa462132921510500047808e673124a6a25a87860d993464c9d3098da422a06180650126027a93b42aa9842520391a468c36512449104192690c301220880257119920a504861b28d26656b289942c8c60936612304ac2d402724ca45268a21125624644368c30d6a12981ca83338548065c08a00b380883c31994c886257119836c12e06701199d2ca144091851908804648d2220ea174638a1f38730320144046c394088027412208c0446d10b25ec93b236c8cb692598786152650a951432a0a18067819408b4c4253d29d9134c52228ea075032e12306ac38a128094039804928616514554412892852812310d9095065035021880280492881594888424611912c50c1488a4252025710c4c3012205706a29516188cf466622b0a184f4096348c304ce12e0c300ae05682561190128d43451b2892648d24652208ae50c049823211004882330c70c2861679651499495441275245231099095860678ca62b8855d1344bca2368d222881464b9264891a4661bc35867924b88216915039d3284949111a2324402aa2460c66912d12818604884402842442300c80a40780740730232a22824911010718606504984402b80d80d40780740728115248204062232d1061ab021b308ac40c249088043430c0cf73bca62b8853b1b46b1545314411d4170500480c419ceb28932348ca20489181b0540f03a0e0104929949466510927648c907a62086a219d7651d107275c8c7079d240 14 (i - 6144) else forestStripe 0x9980e1ae49280e02e48b80de4e48500ddad37e80dd0d37780db8e47080d9ee46a00d86d46380d7cd35d00d68d45600d56e44f80d48d34980d3ec34280d1ce43b80d08e43500cfed32e80cf6d32780ce2e42080cbee51a00cb4d31400caec20d00c94e40700c86c30000c72e4 36 0x33828c862c1eb076c1cb022da4a0f24328071d9a50a4e18207061c0862caeb28ac40a4618ac54511253454cb4286059412a84a910c84940073e18d49b491d4b3130b282d2ca4928b480f18b8186019e0674194049aa334aea56d232968c3c70c22a9152832456186033c11a0510276c30d1065c2860b3c59429312b895a48c30c067815c0ad04602a2c9cb2b2840a0f219c78610ae486099e249888c286019e049811902b748cd86219e8871c3c76915a844b109c36745941468492124452404a60732313a488c4675f28f1978c3071b503241ce86502341190442b3903c90c3665952c3261838610649242ce865024411a08a848d69226109c89638d1b3ab945912c69632b10514ae712325a402725248871da4649189c64815184494d1932d0894186011002580950862a45495a9644c1940e184ca249922c91044f2690958618091090d88550d5055c45640849635034a3ca25524f24621929600f3da4c4c2a18967a59d96525269496510925a41e96621a4727199c04922187499d197441c32786159e549951052b949258608ae20f059d065286561868cb441b3883c50c1498a3251828810c8c3019e0ca049a0650b870c267932892648822b943059e2ca149895c4ac2ca046a910a28a8ac96621a470f1da466614a85870e18249884014500b405447310544228f8a3968e543478ace223051417484920e3029206480482430d9e6ceb651a42d15688367112891830c067832811908802bb27b27725b8826a22a22524612e18606786746504984584434aed27b49dd253118b102c34b86199468814a850c152410705300d464e6985d449849044e35624a2ce8ca08d088056851050825a895a6a251492b20a08491c9c6499218165051914405a8049001c0 14 (i - 6528)) else (if i < 7296 then forestStripe 0x9400f86f58d00f74e48600f62e47f80f54d37800f22f57100f06e46a80ef4d46380edee45d00ed2d35780eccb25100ebcd44a00ea2e44380e96d33d00e8ed33700e88c23180e84b22b00e7cd32500e78c21f00e72c21980e6eb21380e6ac20d00e56d40600e44e40000e36c3 36 0x2428d249309338f69184e31245c38a691292252c306856906980618033c049a525944241e96621a472d1034386091a228882a26906180488121048251092e22187651cae72b5c8c7049d9d5651521544161820d899d0653c31526a8cd462a216188cf465224d1108cc36913485980540872e2058a89a40b2b0cce0e180b3c165028c85100954128824e84960c4006a3840d86319ec677194c49b116c44309dc102c34b65162042a112409846a1d38f306982cc113899428d144085441e2d40ea00680280492818a86159454655105651195346cd10328cc2b34c099e16505940652a491a86983281820e1c4982664b284ae25692b094448c2980ca526a3544251530528c64880ae15a2b04f09612a230134491e44d19688328992cc956463079822c0862014981180360276e20a4620ac61015a844611103230c193034c08345492c186012202bb063a18a915486a414aeb0c409604903c70c22b943019e0cc865224d121812c881a40d186cf265124491a48ca44107861809304674432572330cb0c70c38616796514992a5231095860678ca521a3344257425940e74ca1252444688c91013a2540c6258cb46563481150a182ca12a493c48c21b10988106180cc865249a4420da0aa07a6910d106186067867465049846444028b2770a70230624911010d18606786746504844644402884ec9686d0d61a42a853022d42b84488610639424c49449246a4664422ba2762562320da0aa07a0760224410658704a566663311080f44b1c68c28692287112861c350107043c01c00721257469c917079cb4625141c54b10a032888a12230a180494121056f54f0f70e70f60e60e50f40ec0e45a31e34a20e2961500 14 (i - 6912) else forestStripe 0x9b011f0f594011d4e48d011bae48601190e57f8117ed47881160e47201152d36b8113cd4640110ef55d010d2e556010bce450010b6c24b010b4a14381094f53d01082d43601058e52f81048d3290103cd32281028d41b8100ee41501000d30e00fe6e40700fcae40000faee4 36 0x49b2886598b34956928cc4c309c3910c1a922d204a4084906180d9c0c30067b994e2bb832e8835a8d86319ec677194c49b09ec650e2020c08a00093530b6a2824a4c249c686112644410aa40c91243270cac127059c08cd231488512d4564e4925649412d446611504478e18317055c075008cc44211909c7483c41924c8c60f349157089c34818d0b3023c06938a8d0c34a8a0c2a2092d20a872a183062b119d06500a102300120483171a18acf5676b29526a90d466a214aea56528ab5103469208ccc4252d28c9884232232f246d22a71448b2c4d212b094049c02728924e1c924914c18922cac524082b10901d2024302650451081d11580d47541a4865598d25e60ecc348099822487561c306061a6038a06400452ca0b65291aa45a910a28aa1870d9d9d56514b82100594046811000db86266665249a442246232465461441231079860678650936214ed23464550f439ca2368d222881464b926236046401e8240f281c0e38ac6248b2a16d22198315060d0c540618033c0ca4c5662129e94ec8aa44d2a07142c910808343d412809402a00924c8130e4e492204959192408101a4348f503e40d903240b901f50067243099e4ca24652208a244ea25911882940f20214405a82200862b3d59daca549aa2149da46507a81144081a407112841c21400e4c6a12301e80e42d1d28c1c69628a1054629304187083c2b4025301cc4b2c28a86203680aa19470adc1f7270da820d059d065002a00a7811d25a8ad25a9692186ca32a9952e18448a241050618093044341ed077408d2d2c4072d161842a90a9486099e227482922d061804438aae103618c67b036c0d7008c8719a442711a832a0d9d065011a0247918a46241c9675194446919c386099922a4a18167419404880910 14 (i - 7296))) else (if i < 8448 then (if i < 8064 then forestStripe 0x9a014670692013e7068b013cae484813bed37e813b6c378813b0c27181394e46a01370f56381362d35d01354d3570134ec24f81324f5490130ed442012fee43b812f2d335812eac230012e4b22a012dec223012cce41c812b0d41581292e40e81274e40701240f50001222e4 36 0xd2a46292829102928260f240c2486096509498946894409490849062806490069302b1d491866141012100b860746048602498244022542230267012b0146000d359cc0d32185860d9e3664d193284c2632a06180678194049809e00ab32951aa885861a4cd1064ab231c3059e2ca144095c42a25c0504084d22502ce9ca19118d18814a94611a9191ce8ca08c84432872330ab04b8616756514412552310d907502166049086359ed653515d443436d0a7408d0d261850c9620286059410c85a8067209240ac7b38d491ad42d305c40a6a14d4259d2328423081512180c3000cbb51a18acf56669436186933441950a182cf1650a4c59408d0467a21d24d0c549aa214a1a5052569194b86503041b4859d0ca048b46b46744328b2330d70cb6524664422328811016601006768ca5115a221423289244ac8c305678aca15262a2c5440a920ca01c300cf5e52e4d710b575a32c556a0a924ab245103479232b1b280a1023202a8881da87675994623182a6860e1820c89a8186019e0664119028704da18893444243099e4ca249913c82a4ca1468a32510292086349b4432872572338616796514994594412b90a92e0280087a4941675ca322634c65882a252aa31193942324402872338821028616756514954412b92552310d9075021660492440986219e8676194845611080da02980221a4628082814500a00966a831454a1a4ad232970e2871530a1850b2c4501ad087842808630aec28b095c862c2aa2b243484b191452814a042a0c2822e044004b3520c2e2a18867a0ae82b6095823201282a1cb861015143090d1804b2a1e5514994130926d248b4895112a1ed228a0534884910d20a18033c049bda4d67221842b919d2650a181498519146051012b861806781940 14 (i - 7680) else forestStripe 0x980168706910166ae48a8165cd38401652d37d01636e47581616f56f0160cd367015bf06600158ee5598157ad45281566e44b81550e4450153cd43e81534d3380152ad33201522c22c0151ec22681518b22081514c21a0150ad31401504c20e814feb207014d8f500014bae4 36 0x69262e25862149a12ba10919491604144510860e040c490b100a040a0401100004399490418405041594404912c22d083c286052212a843212b0034086333d8a2c156062430d9e6ca3499a20d11488265023411001b00c2170c1070c267932891045722b5118812408a0412284a82200073a18d653510d27b436d0d7434d04b411d043408d451c2474b09a4045201240347b3ad651a8d352c422872b0b0c10ae2140445030c0194024c046aa21491a4852328654ac70c24852208a1449223103489020e0692466232b1d491a4917491249112811100e660d480a0c0a07080c0788062e00205e495924e491d24248d203540a9026287121f486d20d403d207480125676729322990cc82635310946486a540ea061a3450d4079c045292462b16184485119444108c406901c2280618065012604400910232c1eb076c1cb022c34a6a201c8661a1840a92180650116044009e01354526290a0850290144899e3ce1898e584b428c0a804502a1028205321c69032a1c309994cc245922a914450a2790528102180042430d9a656b255918c12608b6a12289942931458a204ae2d202b304365245644228a2820460c186065049848844024423009a8616514412a909965465046c45c44444028c27c25c24c46e8cc3f86f0d7248216915039424a4888b1101542440d66912d12818606504884402a82442300c807807407002049206901c850386132891548822a914488c492110085041c2cc02b34920d26912b18606686504844644402742300a80a403892434b48ad150228420e74ca12222c4404888c06409807a60ecc1c98113281f0c2d225954b8810d41d20397066708920d9c08680883428d673124a4924408491c407650910225488c2100594044008c0 14 (i - 8064)) else (if i < 8832 then forestStripe 0x9b818f8e494818dce48e818d2c287818b6e480818a6e47a0189ad37301882e46c8186ed46501826f55e0180ce457817fad350817eae449017b8f5420179ce43b01782e43401764e42d8175ad3268174ae42081742c31a8173ec2140172ed30e01728c20781710d400016e6f5 36 0x6a3920e4934acc0430acb6a10ac4670e18245892416741940454096007799cc862d25b442d9da6528a1a2468287861522544143c286009608634b286165148944123165465046c44027c27825c2342300af81fe0238acd103434d0d3028b65288ca0228b48690cb8186019d06520ae82b608c804a0b87691834509161824c04341860199046802a00a3259618855423206d0b86083674b284a124612300520280040452d2ca6920ac72e1a2050d08a810c0618049411002b80a9024808c01b5022b28f246ca2c5552cb204ca1a78d1863428c844012a08c08622ca45268a3510da29240a07068a860c9319242c30349864a8c8c1c300863194c49b118b676994a8624a1928249592325a474b1d2422b09200863a43e18a9356a233ad946933469c30926450a2811189102ce8652115844221868611264860d9e3650d26346099d165051a18600a1028324ae48cca3384430ced218932922864d43e18286c58602ca04360b2a065391be44382ae463594c862ca1b256c94b232e1ca0a2220749119400ab519b442d10786199556514a3546111026504a3123448c167012402b3c95e25388ce652510986199d46510ad4860910267419404680ad06722492186933465a30d106573285940c8c70c067833219409304420ae8651d1a7441ca27231d94644189562319113440e181654194051ccebca38d356b1ab8da8ca88251a15a8c98c1881ca05182562522362328616796656514994412b944025c258234230447a21c97e46786224d0ae8cea65143051928c1440c3019e0cc865349b44346646244225a8616796656514994412b96504685164466213948884445e20f9954a2480d28519088025812a01e04b264a452c8258f1016082c3444387860a4a95980880104021a001200200 14 (i - 8448) else forestStripe 0xa181bdce49b01bd0d39501bc2c38d81ba0f58681b88e47f01b64f57881b58d37181b3ee46b01b34d36481b1ad45c81acf065581aa4e54e01a74f54681a44f53f01a0af538019eae431819e2d32a819d2e423819ace51c8198ee41581970e40e8195ee4070193af5000191ee4 36 0x4621257465c1e72d14944860d943440c963254c1e38601940488095006b25953085044b1b2889e4d2186032812209084401440a105000f75c65660869655054a5ca49148845544f4464194881ce049228cc1108338f4b1c961e1832485250b0e103c1b282488488083212400882e186465910686111042b901e486091924408ae2020a20166059c04924564a1c88611861e933e1c7440d69169028b44b487880c920a180232044315d896d0c544295d61868cb44195cc96604367143051929200735a4c4b2d2ca65248c9482220548511a44611943254c95125059404528315a48504042440ca06d22674b285222909480a20494018092e44315589ec49623304d994b4ada32c38f2560f325165899c00d266721071f861828176a1404142512040e88096704860265022b820c828600cf573b5ca564d54654255cc475104a4080fd41928620135039605280882e205d24a339386229231205b38a0d145a16180328048808d0110015c028b0466032c24972e2e565cacb05148824563530595896910981c40232802b32d26114c23170422563da87430b6516882c8c5822b02169808941338006ac1ca86211a86518956251a1852b10a040410b82040a180650110024a04d1a464a36512449104552279118a180ca04882200aa046004600882a1e18644188c64b14a050a15944441011402101022804a2050cd4130849691923a48ad4264468c92304cd072818d062a1190630087399ce4938a0e463618c66711ac04261856a0e1824689a412b0010086319ac66319db042d30a071d10607981d68715a44660d2c22b40a100422187231c127045e185489496507552c448121832a8d2c286019a02aa49245307a40f66150c119a232844408509036208028600ce8194024a04438aee287808e693034b2d22187651d1072a9d2c64c141054c05980 14 (i - 8832)))) else (if i < 10752 then (if i < 9984 then (if i < 9600 then forestStripe 0x9d01e3ee49681e30d38f81e1ae48901e0ed38201dece57b81dd6d47581dc6c36f01daad46781d6cf56001d48f55881d1af55201d08d34b01ceee44401cc8e43d81cacd43681c90e42f81c74e42881c62e42201c56d31b01c38e41481c24d40d81c14e40701c04d40001beee4 36 0x87241874918285465110407901d40210a12244812287043c186019a0663a21c32eca603303959485142320250118044860b3c51a30e00f2d2c94b20347440e182498910265051b1468511125c61c048003c0862b35598a1954b233ad94692b469b4892c21816501520a8046013474901a4338ed43128acc1e4050c165844a12483120e58296064a08cdc42d556a9b545a5ac1b694a1a4c62128f30592246422009608c7ca68ae12eca58cc8844f406c0645621429099018814a0d2665252b28c9504485a40d1064a2e50d2a68c35010d08503940447c887894d9417652c1a3d94733ac651850b08c6024c870ed418a00c3802d24ce46187328e455c8838327248d2e1a5634106a3066a08500d980b340652ed459a89a3136a248c312c5958928129820a034302860091011000640863329926c4ae06b2592184ca24852208a245c12b082052c04a0653122c4430aac28b08cc0cb12cb4b19243250e1c26a0594044008c0653620a28299896a212c82821307491d24607181050a093010704b8008745755ba12d08687312951080f4651854d115882a5d43ca1c007b49eb282994928a618787181c686141c4860d153078c113078a18065242a9675d947495ca17231d9c6280e1c20c0810186011902b801100425147271d1662798b452810ac30c0e1824688a220989940484115044312961c85c3041c3099445722b5118812408a0411506180910443caef073a20d8628aea8626187465c8c7049d9c58609181690198012548263109484e3e75728a9250f2c9112881c48c1690630394046602a8461c1c78814a0524111a3460c9236a05241070594046411004ac07a128c955cc209132872238a9c50d2a61a30c1cc054032c02e281ca676594948a510907a411967221854655a43280d2426905200 14 (i - 9216) else forestStripe 0xa20212ce49c0211ec3950210ae48e020f4e487820ded480020aaf5790208ee47202072e46a8204af56382034e45c82022e45602018d34e81fe6f54801fd0d44181fbed43a01f8ef53281f5af52b01f20f52381eeaf51c81ecee41601ec2d30e81e92f50701e70f50001e54e4 36 0x65251a92565248861d267285ca070d5c297021c943860926287052c00c718696592c88456c5545445144b4464134502ca14e9560282810a28249494c141056510a242310124860999206059402a80a2003ac0cb2d28b890d2428946209564b11244280ca824804a8186019a0ca5abad3d69cb4ada32c6572ca5052a2438c2851a10a082043c00a300e6010c079610250c24ae486492b104a181c2850425064b083c083804b3428c041834507159440a902940450104021125245481e20f061800a341cd863110c07b01dc047010c0231a4b0f2a2082b2040546061c00926d448309080e6750ca211a44306664cce95942830569045c083414300442c32b656994a28e88ca09e826a2b24a082a9c8c7690d30186019e049a52594425a472b189c62d1034386091a228882a269061804881210482a214b890c365195ccad6463674b28521288144005202800d00232ca5910b2235442a9251188b28f461c5c28ae486076506128d18143008cdc42e49440a1a4c9a12b08c8983c9583ac1c5922070e58234014487264103c70e344112c81e40ea4b095859812000d005001c0862e1adc29b83b7046e085c24933b0652015403c7c38c6619102620195c0882e8c5ca0bc396882b105024a339348261235a85820a4513100d98115800f391060b8b02164522503d2c6848c0c161211a8143004980880095011800cb6ce68acca2978824ce45308440f0c16ca09191220228451005a80b3a0653910e493620a2e2994944242596520258465910628183044909a8065284b5196883281c3091948822b912c9a821a1498248095046004b0ca5d94b25910721103d187258d67185a29a4292840d06140d19022004920ca3d187232c4418922c405a20a04100e1c962c3840f08080c1c083c0073811c872c3cb04281c80a181e644141d504d519446111024b05a40 14 (i - 9600)) else (if i < 10368 then forestStripe 0x96822dcf58f022b4f5880229ae4808226cf57a8225ec37482252c36d8223ae4670221ad46082204d45a021fad352821d0f54b021acf54402198e43d82190d3378218ac23102182d32b0217ec2250217ac21f02176c21902170c2140216ea10d02156e40702150c2000213ee4 36 0x28281251187c38d091618299442428469049201e43485460ad21118232804669104d9d8b29146624ec4927b28949110c1d9d2b285284a4616180c30067b59dc65319db652d9d965251994425a46861599569119c30709220466e4ade20ab29428680e441e803ae88180e1d20294044b06ce083400380ceeca69368d614e08e9649138b24a1ce8ca08d04b04a84a0cd5cd40eccebca39131a20e2ce9ca19118a11490891400f007311bb466d10b076c13b04ac11b4b1c947061d304020d94146861c0967483831d9468d3465a20cb84ca1c88e206a231a9e7088044005c50d2b3b3949914c6a633310948ca3246b2a03121a5064a115025a83d43c90c3651864e1844a206105041c30c049822001e00e8046a04543c8c30d441a1934ac6140949104a20943030604065684a10878004225a401c7958c8616932e1841587100c1a1a18292250d4a1495942030044201e8451c1c745581e686143c4860d943488d1030c8c1c22d0618066a3290aa84e3091c30994493246912a894449206903083c29604930a28616514994694410a5079075021258244240048044042146c97649b245826c12607b8613288ae41920c132a59430c065248a4420ca0c265565144544128d27925d23109d09986065249a04604286166565128927965465046c45c4444400ac09e8616514892b928906165465046c44028827c25803c0380336524422a228a28225a8616514994694412b9079071654ca637885475153f4bd2d46d190fc270942304640092218565151554414aa528948c50c9516445103c30749a814b0618049725b0f28616514554410c965465046c44025c2442342300ae427909a52481020348861194449911a40c91243280a1812846180 14 (i - 9984) else forestStripe 0x9f82582e49882566e4918254ae48a82536e48402526d37d024fee476024cae56f824b8d368824a2e46182488e45a82476e45302456f54c02442e4450242ae43e82418d337023e2f530023c4e429023a4e42182378f51a82360e41402352d30d0232ce50682320d3000230cd4 36 0x652caab0a6c12b046c08b862218623181260f0e1824989141494115007b994d862c1ca86252290ca4119656194804a0182860126044001e0493618c862832a8611104860926244089522309141494115007801d086219482aa09478615265255618248891022a888c286052614404280863a4dd10e4af233c31926c88625711981ec0e628a9194b42090463d1ad25319ca25241c82b149440f08401070618067803500740110ce5c4951e4958e56ad18b4a295081a23283ce872814e85181500128004796981ca0ec04a023008850325195a8a144aa0490786180088072a1892aa41d904a411902259c62d183c6281218249884000a001c049a8aea2726187499e185499496525549734908a020408a012b004000a241c9671c1c565101240450084070d25245481e26704a01860119046204b403c7838d86188830296024c04580431a45c409100aca0994006a002283c8861c32786159e528543c4860d1030c8d1022848a026504b802e299492b648c90d241e986219e865212682b608c82b1d946250494049343119489342ba13d032815410188042830c0678328126046044321a5a188b29167209234ac685260f0b0c119421583860293059c00780863832e4b319cb0c28b878614a956710b44860d1832a8e1810d84ac066bd94f49bd1af28be18e67b926e24788ce0d7808e492a18449912c0862456c83c892900720143c3c512890712d415a4214028602cf04a20c380872da47661d1470d1828607199d56514295075412504559c4690d240463a31a1ca9256a1a58c186d424b124882820e148823211000f00ecc25308cc113ce3c78fce3848c08a86890e2540618164229200380872b394b4a1e566a15503285032b082059d0ca04682200a2050846504a82349c91a407203cf943511e50a3459408d02841180120 14 (i - 10368))) else (if i < 11520 then (if i < 11136 then forestStripe 0xa182978e59b02968d49502960c38e8294ed48802936d480028770778827f6f671827c2e56a82794e5630275cf55b82730f55402708f54c826e4f545026baf53d82688f53682674e4300265ed42882620f521025faf51a025e0e414025d4c30d825bad406825a6e40002598d3 36 0x88783de047839d903b30d5025448cc1b305cc12203460e4029007300084041c38c1e50ea87173080c4149834f3052028a8c4062a110046446b46309b043cc19011a18a88804f04e84e04600d00405640d1e20c9d64632a1468b15488223104a81e40926608684900cc487273111678abc51e20e9e7463835c10eac5561c800680240465b1a4fcc338ab2883214b204328a298c21cc195619561192100e105601cc004e7834e649c6637cc49147e28f281ccc2b202d385a509500e1c11180c50054693974e4e2cf883d2cf8a3a40c4e3240b122c489141d404900a2c08adc4d70edc237045c695983118809215a64e99186091a3208a82200277446699c8a6114c1c5034406838d2d130c2012443014982460412082008628465012a03910f200e3c94634844b090c0d10195a3860292848c0b2804466884c979a21249201a341c6b38b4c1650184030386250a5a081c0c30004a408c8089430b499692ac8c5824b04150c21254118804900e14281928025270c31106034c0a150c248c486a9250c0e1828283850f064a081c105000732ce58a192430101c50b48c683cd0758ca2ca25940486028a84ae0a4001022187455c8c7861126486091522b89201100618045409d023003500f58d2821497649b235b2863438810a8b282a314b8a4c51a297024fe46fc8cf83df463cd46918d2618282c14559c7140d2518cc2a181b48045261e4e18902526a208c2da853309860c5518a02b5034606d405a4025806a3118c6a2da8a0a292496515195674d943284c8c38609a814640a10d45cecca4884cebca38cb1a2ce9ca1509461ce8ca05084601568a3633910cce4cc264932c6563668e6059c198087073a1250492895a07a93082b5cac7289c9d7045ca0610181c62d0a1810484a0025395b8a1c4ae04b03951980f407603903c70c265102281c30c0 14 (i - 10752) else forestStripe 0xb003748f6a8836eaf6a103698f69a03668e592835f6f68a0348f1882033f1077a83372f673032f6f66a831f7186303182f65b030f10754830dcd44d830a8e54683080e53f8304ce53802ff0f63002ee1072882e56f62082d7b071802c19181002b41070782a111800029bcf6 36 0x1a44ac8140f0c1c462e125c60b65131823983e287e70cce0c940f30106000c55249e332c4254aca8c943d28765044a308c68f0c17541e183958348001a50a08468e2718501c9c2630165008d0110013a02540460026003c006400963397925c6969246490144220c153138ace1d585501158356095805062959923323265643204d509e512462429484a9441146a08c401e86500465a072c439601cae9250c61dd40e22865542e4616c38a918510e18c6052482094004a4dca458845494548c546450e380e23561d1412ca0e880e8c0c0e0c14075000ca7310e44dc87311440108228b0c155620303e3070c0b4a0ca01540249004e7c94f039b2834546294b86948729922e945d58a2814920c10102008a8009400420020fe107e92300917050a8244356160a0a9403e1c0d8c804400118000800566318b1596232a1a371437284440846101a2032407060e0a280c381090050474abe463e093e183d0e3c5439183914175016181454011801ca004f00130012d0a272911a80f4066048d185462240e2049624610d07281100466855a14e811aca662191564539046550f903540950224070e143809048511ca413d04ec11900ec0110502d4041a072808d0220046005401261417145a290503d40d8c124821a072808d0232088012204600320925418a821487274e46a07a32d441a51349d692cd231a06b40869409280050799277906c4a3b503a903712340e345033cc320c30921b90159011cc0f0e00cc7b19eb31cc937cc6798c7317e629904f989a2b18715cc23242b302c8004e6d1a6ccc5804485041543790350e2b062acc26cc254e251a24cc1ccc164a009256a5296494028a00e4c6723b290d9884cc33e618038b2944e1425840a6303b9800cc6a5662136013559253504f4accca4490429019cc0f900dcc074a07cc01cc000e4bc81e540f12077503b251d558619823921128086403f9819cc0c6600a4802a0009051988731066128aa310443c882110e2034294030a0688072008200e600 14 (i - 11136)) else (if i < 11904 then forestStripe 0xae8441d07a68435b079f042def69784282f69004208f68884188f6818414ae57a0410af672840a6f66b04036f66383fecf65c83fc6e55583f9ce54e03f4cf64703f12e53e83dd1183603bc5182e83b72f62703b28f61f03a89071883a5cd41103a16f608838b118000379318 36 0x884013401a2e142aca228aa20e1e0e17ca14131404141a0a48095408ce030e004a5ecc5dca3b883b503aca27882751274b27ca13881351135012ca01ca008800467d94e221c4424883f245b286440c4a15942220423084a0f981b381a8008cc12473289e50f881f113a20725ce461c9436206660bce10a0162012540467a8ce7298c431516398bf39665285150a09b312e722503e3416280c500146e10dc69384240846108020f8719921c343068165008d0110011800a40047c698ca5221446505540d50692ca462114644111544050a082b2808840a28150da41aca3110612cc45140e26a0406870a0e4a1aa8314020d00504e288e31165188d31985d50a8a1490261c44384e60818103414502aa00486f94ca2192772466408ca4972a2e084c10964108720882b9837285c8008c40947a28eab168828915118a28120e1c10183020683180494043808a00ca483d2084048f883118ccc2c68aca26209462454914a41098c124008a552155045410903c38c482c387901b28488113c44e9118404123005044108b310a81ece2b185050a66134e2798454042807900d180838087008a7121c90643990e62417905a33588553d54ed53954654115901d400884c23260113094950e4aa522a409e28448a1b07067280310015100a58051802a0005070073154154a0a2503ec51e468cf10650f32e509220489422500a28034481a1c005440907d28f071d8c36a06728b28965028a041586870c1a16ac0d580c90056401c7558aa70b8a14241f381c602ca031a06200a7414a828c044c0e7009250504a903f1a20921e561c481b561848161a0f1a0e0e0a5606ca034a0150001a7e52e2b710b515a32c1b608bca4465a20c343880a5851839408ac7108d451a32306c6088c38eaa161a242440687c80e5016a01140089005058a82bd394b249f9232e517230901c308c94440a1582a940e4a06a302050083400ca41c420d38de286a1a2825136489210399219490c5405f102b4a8e23071582f9c00 14 (i - 11520) else (if i < 12288 then forestStripe 0xab04f06e5a484eecd49d84ecce59684eaae59004e94d48984e72d48384e66c37c84e28e57584df2e56e04d80f66604ce5075e84c86f65684bfd074f04b78f64704aeb073f04a590737049d1072f048e1072784878f61f847850717846d7070f045b51807044e507000449ce5 36 0x4a5d294564550f903020a5124249151c3c70c9d2861a1b2810905380086a770259207ca3441928aa144aa04902061220890408603940884048fca3a20e4f3b28c88313cc46303ac0433287881c107180d2a0184020eca3424d9030607ca1620551152c54811223090c602ca06200465e52728f1074f3899e22d1064bb231b287103ca0a3044c3980ca4c42519290848b849c22f945ca1c40d3c68c3cc0e5022c1100ca48845144b44a3ca18814f1461131041ca08805104b046046783de097811e4e683158cca2880811223090c602ca052414804600ca6823a8c65399ca622184ae3295885523546543b50455413ca022004b7226e439b44294b5398a3313aa26064ca895211c40f4a08940d280a500904dca4b4e494e461838083788250425ce2292225621ca1746170417080c900048d412a8614e5280e4f949919304a608cc089a40ca8180e248c34504c800ca444f444ec44e44464414435036502fcc121a0fca0d068d0808cc04ce01ce00ce7c10f821d842d0c4f9c39587280cce131021184064850099c0620023000cc7ce4650429240563c923b0e3b5025461b1411880f4a0d8c0ccc0950011400cc43cc428840cc3d132a9025cc21921c9019ca164a155414901292048c8088004b44cc4354410e304aaf462f08af5429902690245420901e901c0e1b4a04500050764a638a5a543a922f1a2d12ac042c8822462208a2081fcc194e14ca0004000e6610c8398c53008601cb03942525ca31106010c0a1454279c3438204000877086808650e4b923c503b08334a28881f491f489f461f901e541e141e9000ce4d0e42ce375033ce2f502b922a4617091709148c139011ca0954074a0448000648c8239591524809237491ae48d118328818230c0204ca823080c4805a401798005067ca65cc5b505b144d8cca563f5030cc2c082b08181416081456114a054a00906c21a0e583aa5427288ca1a206041b283880d3c3090d5024e0b280 14 (i - 11904) else forestStripe 0x63860fae6b60bdde3146167a4ea442b6494c08561107700a9e630c0151041d4429e77b208530d07310a4ce0e42145fc1c4027ef8c0004f3f07 35 0x243f9026400146d871c034d8196c083327185209a184d8820270f0206c1035080f4402d20021000044922890631194622d4e3fe9073830e7251c1882a89c29620508909f0c0c4a0150501c450000c5cd41660849449228c470110b5016420498a0fe283c0e0a138268a090501550019280046548a514850884c4e4a4e498a3a4e378a318a3006308a2f8a2e8a0e8a088a008a46c521a290a1c840e38871c2309e1c4c081a07068382a9c0d4e03c600d580710001a538c505650884d06cd044d14390e314a2c92108c8f880f4a8f040f8c04ca00566f16d24992b320e5ea09851287254f409d8140f281a8a12ac25384c640ca6050580e4f924d0e4d564c08400e3eca2f462f042f1a1c0e1b08130e0556001a510e510e48903a92235622ca1d4b1d501c8c1808068c0408038c02ca00460013741470886d046d505d085c0e5bca3688368c354a2d182b8c2a14070e05ca008c664932e31921cbf0e5a0a282491520888c95c40ad18549c285612c90092804ac000850ca4aca494a440e4150264a1f4a1d4a190e18ca0788074805ca0488044a00 14 (i - 12288)))))))

def c10Links (i t : Nat) : Option (Nat × Nat) := (if i < 6272 then (if i < 3136 then (if i < 1536 then (if i < 768 then (if i < 384 then (if i < 192 then (if i < 64 then dagLookupLinks 0xc4a7e0f5b011b7a98bc24dc66ed6b36654b00cd627aab194e9ca2f1d0d2a7d273cc79c09cd13e5fa52ccc93ab4961e3eb31d878d464506a1d2d05e3804abeb5deb2aeedb71b737465a554ca6162e92e7c16246ab18528c27e593330960e45962203108207d9a3ab09b094c3d25c562be914760896a3a6917968a55c42c01e8b09388259000c80001 0x10319b102d951029940f7cab1024a30e98a110209f0e1c8d0da88c0d70350d1c32101c2b0c2c290bcc130b0008101a1910159f10119b100d9a1009951005941001270ffd250fd1100f9caf0f78ab0ff8a30ff49f0ecc970e188d0da48c0d90370d6c350d18320ff02b0bc8130afc080fee1e0fea180fe5a60fe1a40fdd320fd9300fd5260fd1240f00ae0fcc9d0ec8950da08c0ca4360fca190fc59f0fc19a0fbd940fb9230fb5210fb11a0fad150f98af0f74ab0f30a30efca20fa8950fa4930e148d0d9c8c0d8c370d68350d14320cd82b0ca02a0fa01d0bc4130af8080f9d190f99100f70a90f6ca80e8c950e108c0f943c0c241d0af4080f921e0f8e1c0f8a180f85a90f81a80f7d9e0f799d0f75940f71310f6d300f2d260ec51a0e89190e85180e0d100f68ae0f64a20f60a10f5ca00f588c0d64410d103e0c9c360c20290bac1d0f54110af0080f521e0f4e1d0f4a1c0f46180f41310f3d300f39260ee9250e99240f35190f31100f2cb60ec0960e80950e7c940e58920e088c0d60410d0c3e0bbc350cd4290c94280c1c1d0ba8110ae8080f299b0f25990f21950f1d940f18ad0f14ac0f10ab0f0ca30f08a20f049f0f008d0efc8c0d5c350d08320ef82b0cd01d0c901c0c5c130c18110ae4080ef61e0ef2180eeda60ee99e0ee5940ee1320edd310ed9300ed52e0ed1260ecd250ec9100ec4b60ec0ae0e54910e048c0d58410d043e0c8c360ebc260eb8240c581d0bf4190ba4110ae0080eb6190eb19f0ead9a0ea9940ea5270ea1230e9d1b0e991a0e95110e91100e8caf0e88ab0e84aa0e80a30e7ca20e008d0dfc8c0d84370d54350d44330d00320ccc2b0c882a0e781f0e741b0e701a0ba0130b7c0f0b50090adc080e6e1e0e6a180e65aa0e61a80e5d9e0e59260e55190df9100e50ae0e4cac0c84360e48100e461e0e41a60e3d9d0e39940e35320e31310e2d300e29250e25220e21200e1d1a0e19190e15100e10ba0e0cb60e08a20e04960e00950dfc940df8920d50410cfc3e0df4350c802a0c101d0b9c110b780d0ad8080df2190ded9f0de99b0de5950de1270ddd220dd91b0dd5190dd1100dccaf0dc8ae0dc4ad0dc0ac0dbcab0db8a30db49f0db09e0dac970da8960da4950da08d0d9c8c0d80370d4c350d40330cf8320d982b0d94270cc81f0c7c1e0c54130c0c110bf00f0b4c090ad4080d7d980d91190d8d100d88b50d64a90d84950d808c0d3c300c081d0b48080d7d9a0d79940c71250c35240d751b0d711a0d6d190d69100d64ab0d60a30d5ca20d58970d54950d508d0d4c8c0cc42a0c041d0b98130b44080d49a80d45190d41100d3cb80b94960d38280d341e0d319a0d2d940d29250d25240d211b0d1d1a0d19190d15100d10ab0d0ca30d08a20d04970d00950cfc8d0cf88c0cf42a0cf01d0cec130ce8080ce5310ce1300c6d250c2d240cdd190cd9100bbcad0cd4a10cd0a00ccc950cc88c0cc4400c501e0c001c0b90120cc19a0cbd940cb8ad0cb4ac0cb0ab0caca30ca8a20ca48d0ca08c0c9c330c982b0c941d0c901c0c8c130c88110c840f0c80090c7c080c7a1e0c76180c71a80c6d9e0c69320c65300c61260c5cae0c58950c548c0c50360b8c120c4e190c499f0c459a0c41940c3d270c39250c35240c311b0c2d1a0c29100c24af0c20ab0c1ca30c18a20c14970c108d0c0c8c0c08370c04350c002a0b88130b40080bfdaa0bf9a80bf5190bf1100bec340be81e0be41c0be21e0bde180bd9aa0bd5a90bd1a80bcd9e0bc99d0bc5940bc12e0bbd260bb9210bb5190bb1100bacb60ba8ae0ba4a20ba0a10b9c8c0b98410b943e0b90360b8c2a0b88290b740e0b3c080b85aa0b81a80b7d190b79100b74960b70340b6c280b6a1e0b661c0b61320b5d300b59200b54a90b50950b4c8c0b48420b44400b401c0b3c120b3a190b359b0b319a0b2d990b29270b25220b21190b1d100b18af0b14ae0b10ad0b0cac0b089e0b04970b00960afc950af88c0af4370af0330aec270ae81f0ae41e0ae0130adc110ad8090ad4080a72190a5a1809cd2709892509552309291108c5100838af0814ad07c09707108c06183705a036054c3305103104c41f041c1b03881302e01202841101dc090114080ad29d0ace9c0a6d940ac93309c5310ac52f0ac12d0a1d2509b91b09b51909511509151108b5100abcbb0834b90890ad0830a107bc9707088c0ab8430610410ab43f0ab03d06c43505fc2b058c2a05f82905482504c01f04181b03841302dc1202801101cc0900fc080aae190aaa180aa5270981250aa12309111108b1100a9caf080cad07b89707048c0a98370a94330a903104bc1f04141b03801302d812027c1101c80900f8080a8e190a8a180a69940a85270a812309b11b090d1108ad100a7caf07b49707008c0a78370608350a743305f42b05882a04b81f04101b037c1302d41202781101c40900f4080a729c0a6daa0a69a80a193309e5320a652109ad1909091108a9100864ba06c0430664410a60310a5c3005f02905842804b41f040c1b02741101c00900f0080a5a180a559e0a51990a152709e1260a4d190a491709051108a510088caf0860ae0a44a107b09706fc8c06bc370660350a40270a3c260a38250a342404b01f04081b03781302d01202701101bc0900ec080a329d0a2e9c0a29ab0a25aa09c5a90981a80a21a70a1d9d0a19950a159409a91b09a51a097519097118094d1709491609011108fd100a10bb07a8b90888ad0858ac082ca30804a107889707849506f48c0a0c430a083f0a043e0a003d09fc3c06b03505ec2b05802a054427050c2504901f048c1d04041b04001903741302cc12026c1101ac0900e00809fa1909f61809f12709ed2609e92309e51109e11009dcaf0884a10854a008289708009506f08c09d83709d43309d03205e81f057c1e05401b05081903701302c81202681101a80900dc0809ce9c09ca2309c62209c21909be1809b9ab09b5aa09b1a909ad9409a93309a53209451508f91108f5100880bb0850ba09a0af079cad099caa0998a80824a107e09d078097077c9506ec8c06ac43065441099437099033098c3105d82b05702a05d429053c2504881f04841d03fc1b036c1302c41202641101a40900d808098a1809859f09819e097d9509799409752709712608f11108ed10087caf084cae096ca30794a109689f09649e07789707549307308d06e88c06a83706503509602b095c2709582504801f047c1d03f81b03681302c012026011020c0f01a00900d40809569c095222094dab0949aa09459d08e994094132093d300848ba09389406a443064c4104782b09341d09301c025c11019c0900d008092e21092a180925a90921a7091da60919a409159f09119e090d9d09099509059409012708fd2608f91b08f51a08f11908ed1808e91608e4b908e0b70878af0844ae0820a307f8a107dc9f077497077095075091072c8d06e48c08dc4108d83f08d43d06a03706483505d02b056c2a05382705042504741f04701d03f41903641302bc1202581102080f01980900cc0808d21908cd9f08c99d08c59408c12708bd2308b92208b51b08b11a08ad1908a91108a51008a0af089cab0874a30840a2081c9707f49507d89307288d06e08c089837089433069c2b06442905cc1f05681e05341b05001903601302b81202541102040f01940900c8080835a9080da808919d088d9407a93108892508852408811b087d190879110875100818a207f0a0076c9603584106903505c82b05642a04fc25046c1f03f01b032c1101800900b408087218086d27086926086511086110085caf0858a10854a0085097084c9508489308448d08408c083c37024c35068c2905c41f05601e05301b04f81904681303ec0f017c0900b008083a9c0836220831aa082d33082932079d25082519082111081d100818ba07689606884306344103503502ac3405bc2905582804641f03e81b03281101780900ac0808161808119f080d9e08099408052708012607fd1b07951907f91107f51007f0ae07649707248c06843706303507ec2b07e82a07e42504601f03e41b03241302941201740900a80807e19d07dd9507d99407d4b807d0a207cca0062c41045c2b03e02703201d07c81107c41001700900a40807c29c07be2307ba2207b62107b21807adab07a9aa07a5a507a19f079d9e07999d07959c079195078d94078933078532078127077d26077925077511077110076cba0768ae0764ad074c9207208c06804306284105b83705543604f43107602b034029075c2707582504501f044c1d03dc1b031c13029012031811028c10016c0900a00807559d075194074d1a0748b80744ac06244104482b03141d074011073c10016809009c080739a407352d073119072d110729100724a0072096071c3d07183c06203504441f03d81b03101102881001640900980807159d071194070d2207091b07051a07011906fd1006f8ab06f4a306f0a206ec9706e89506e48d06e08c06dc3506d83306d432067c2b061c2905b41f05501e04f01904401303d40f01600900940806d29c06cdab0611a906c9a406c59d06c19506bd9406b93306b52d06b12506ad1b06a91906a51706a111069d100698bb0694ba0358b9024cb80690ad068cac0688a30684a1068097067c8c05b02b05ac2a043c1f04381e030c13030812022c11015c08067a1906761806719f06099d066d9b06699a066595066194065d2706592306551b065119064d170649110645100640af063cae0638ab0634a30630a1062c9f06289706249306208d061c8c05a82b05a42a052c2704ec2504341f04301e03d01b03041302281102000f015809015408061a9c061623061222060e21060a2006061906021805fdab05f9aa05f5a905f19405ed3305e93205e52705e12305dd2105d91b05d51905d11105cd1005c8bb05c4ba05c0af0350ad05bca105b89705b48c05b04305ac4205a84105a440052825042c1f04281e03cc1b03c81a03001302fc12022411015009014c0805a218059d9f05999d059595059194058d270589250585100580af057cae0578a305749f057097056c8d05688c056437056036055c2b02ac2905581d055413055008054e9c054a220545ab0541aa053d9d053995053594053132052cb90528ad0424a302209501488c052442052040051c2a05182805141c051218050d9f05099e05059505019404fd2704f92604f51b04f11004ecad0420a302f89702f496021c9501448c04e83604e43504e02b04dc2a04d82904d42804d01e04cc1d04c80804c69c04c22304be2204ba2104b61904b21804adab04a99f04a59b04a199049d98049995049594049133048d32048927048526048125047d24047923047511047110046cbb0468ba0464af0460ad045cab0458a30340a104549f045097044c9504489304448d04408c043c43043842043441043040042c3704283604243304203103c41b03c01a03bc1902f01302ec1202181102141001fc0f014009013c08041e9c041a23041622041221040e19040a180405ab0401aa03fd9f03f99d03f59403f13303ed3203e92703e52503e12303dd1b03d91103d51003d0b903ccaf03c8ae03c4a303c0a203bca102e89702e49602109501388c03b84203b44103b04003ac3703a83603a43503a034039c1f03981e03941d03901c038c08038a9c038623038222037e21037a180375ab0371aa036d9f03699d036595036194035d33035932035527035126034d2103492003451b03411a033d17033916033511033110032cba0328ae0324ad0320aa031ca30318a203149e03108c030c4303084203044103003702fc3602f83102f43002f02b02ec2a02e82702e42601f80d01340901300802e21802dd9f02d99e02d59d02d19402cd2702c92602c51b02c11902bd1102b91002b4af02b0a302aca202a89d02a49702a093029c8d02988c02942902901f028c1e02880802861802819f027d9e02799d027595027194026d2702692602651b026119025d170259110255100250af024cae0248a302449f02409d023c9702389302348d02308c022c3702283502242b022027021c2502181f02141e02101b012c09012808020d9d0209950205940200b901fca301f89501248c01f44001f03401ec2a01e82801e62101e21e01de1801d9a901d5a801d1a701cd9f01c99e01c59d01c19501bd9401b93101b52f01b12d01ad2701a92601a51b01a119019d170199110195100190b9018cb70188b60184b40180af017cae0178a30174a101709f016c9701689301648d01608c015c3601583501543401502b014c2a01482601442401401f013c1e01381a013413013012012c1101281001240e012219011d9f01199a011594011127010d2601092501052401012300fd1b00f91a00f51900f11100ed1000e8af00e4ab00e0a300dca200d89700d49500d09300cc8d00c88c00c43700c03500bc3300b83200b42b00b02a00ac1f00a81d00a41b00a013009c0f009809009408009218008d9f00899e00859d008195007d9400792700752600711b006d19006917006511006110005caf0058ae0054a30050a1004c9f00489700449300408d003c8c00383700343500302b002c2a00282700242500201f001c1b001813001412001011000c0f00080900040800001f 17 6 10 14 0 6 (i - 0) (compactToken t) else (if i < 128 then dagLookupLinks 0xc706c586c406c14bbfc6bd89ba4db78bb44db209b0c5af46ac8ba6d7a5469f199c8a9ac795959388908c8e49869f8506820c7add784a7744744c728771066dcd6c85679466066408628660c759dc56cc53cc4d1b4c4346584487428841453b58388b3802309e2e0a271c2547228b20881bd3175213ce114a0bd6079104cb0013 0x167d9d1679941675101670a2165c40162c2a166d1916691116651016601f165c1110a408164519165911165510165035164c1f10a00816499d16459c164194163d2516392416351016304115702916181d162c11109c08162919162511162110161c3516181f10980816019d15c59415411914e1101448a113cc8c12dc2a12381e11b012160da516159d15c19415992d153d1914dd101444a113c88c10943412d82a12341e11ac1211181015be181611a415912d15392514d5101440ad13c08c12d43612301e11a81211141015dd9d15cd94154d1915091514d110144ca114149d13bc8c13483412c42a12c028122c1e11a41214f51114cd1014049713f89313e48d13b88c13442812281e11a012160ea01609a81340401090281110101606a016022c12d04013883412bc28110c1015fe1d15fa18158d2d152d2514c5101438ad13b08c15f43612241e119c1211081015f22115ee1e15ea1d15e61c15e21815dda915c99415a13115892d14c11014b0b9149cb613ac8c15d83612e43512c83415d43212b82a12201e11e41a11981211401111041015d22815cdb415c9a813384012b42811001015c62115c21e15be1815b9a515b59e15b199159d3115852d15592615ad1914bd1014acb91498b61468ae15a8a113a88c13843613643513343415a426121c1e11e01a119412113c1110fc1015a19d159d9415251914ed101430a113a48c13303412b02a11901210f810159aa015219c1595241494c0132c40108c1c10f41015929c158e22158a211586181569aa15499e151d9c158132157d261579241464ba142cad13fca115749513a08c13604112ac3615701d118c121138110d8808156ea0152da81569381519181460ac13803412101c10f01015661d156218155d261559101474a1145ca0142895139c8c15543612a81e11881210ec10155228154db41549381544a813244012a028128424120c1c10e810154221153e1e153a181535a91531a5152d9e15299415253115212e151d2c15192614e91014a8b91490b61484b41458ae15149e13988c137c36135c3513203415102a150c2612081e12441d12041c11dc1a11841211341110e41010b00e150a2c150530150094131c4014fc1c10e01014faa014f5b414f1a414ed3c14e9181480c00f584013183412682412001c11d81810dc1014e61d14e1a914dda614d99d14d59414d13114cd3014c92214c51a14c11914bd1014a4b9148cb6147cb41454a214249513948c14b83614b43213782a135829131428129c1e12801a12641811801211301110d81010ac0e14b19d14ad9414a91914a5101420a113dc8c12982a11fc1e11641211601014a0ac13104010d41c108810149d9d14999414952d149119148d101488a113908c130c3412942a11f81e10d412108410148519148111147d1013543512401f1478110f94081439a8147524141ca0117c40137434115c10147218146d261469101464b51460a1145ca014589514548c14503610cc3413702812901e11f412144db4130040117834128c28115810144a2114461e144218143da914399e143594143131142d2d1429261425101420b9141cae13d88c136c3613503512fc3414182a11f01e11d41a11541214162c1410b8140ca012f84011501c14081014062c1401b013fd3812f440126030116c2811ec1c114c1013fa2c13f4b813f0ac12f04011481c13ec1013eaa013e5b413e1a413dcc413d8a012ec34114410112a1e13d61d13d21c13cda913c9a613c59d13c19413bd3113b93013b52213b11a13ad1913a91013a4b913a0b5139ca213989513948c1390350ce834138c3213682a134c2912e82812881e125c1811e81211d00e12d1251389191385101380a1137c9513788c117c3510cc34137429137028136c1d13680812e59d13659413612d135d191359101354b41350a1134c8c12e02a123c1e11b412112410107d94134925134524134123133d1b12c9191339111335101330ad132cab1328a3132497132095131c9313188d13148c131033130c3213082b13042a13001f12fc1d12f81b12f41312f00f12ec0912e80812e62012e04011201012de2112da1e12d61812d19e12cd9d12c99c0fe59412c53112c13012bd2612b92512b51012b0b912acb512a8ae12a49d12a095129c8c12984112943e129036117829128c1d128808128519128110127c4012783412741e12701c126c10126911126510126097125c8c12583412541e12501c124c121249981245241240c0123c40111c10123a2112361e123218122da91229a812259e12219d121d940d892e1219151215140e45101210ae120ca21208a11204a012008c11fc4111f83e11f43611f029116c1d11ec1111e80811e59d11e19411dd1911d91011d4a111d08c11cc3411c82a11c42811c01211bc1011b92011b44011b22111ae1e11aa1811a5a911a1a8119d9e11999d119594119131118d2d118926118519118110117cae1178a211749d11709c116c961168920b688c11644111604010d43e115c3611582a115429115026114c1e11481a11440811419d113d9411392d113519113110112c9d11288c11243411202a111c1e11199a111594111123110d1b11091a11051911011110fd1010f8ad10f4ab10f0a310eca210e89710e49510e09310dc8d10d88c10d4330f943210d02b10cc2a10c81f10c41b10c01910bc1310b80f10b4090b300810b11910ad1010a84010a43410a028109c1e10981c10199d0fc9940eb5190df1100c4ca10b388c10943410902a108c1e1088121084101045190fc5100d88b50eb0950de08c0f943c0c481d0b2808107925106d241065231081190fed110fc1100f90ab0f8ca90ef4970eac950e6c930e408d0ddc8c0d7c350d30320c781f0c441d0be0130b240810759d10699c10619b0fe9950fbd94107d220f88ab0ef0a30ea8a10e689f0e388d0dd08c0d78350d2c320c742b0c40290bdc130b1c08107998105d201001190fdd100d88b50f84a90ee0950e64910dcc8c0f943c0d28300c681d0bfc190b1808106d140f809d0e348d0dc88c0d48250d24240bd8130b840f0b60090b140810799a10759410411b103d1a0ffd190fd9100f84ab0f40a30f18a20edc970ed8950e60910e308d0dc48c0c70350d28320ce42b0cb82a0c641d0bf8190bd4130b1008107194106d161069100f809f0f3c970f14960e2c8d0dc08c0c34290d48270d24260ce01f0cb41e0bd0130b800f0b5c090b0c0810661e106218105da810399e1059261055240f10ae0ed4a11050950dbc8c0cb036104e1e104a181045aa104131103d3010392e0fd5100ee8ad1034a90f34a10ed0950e5c910dac8c0d74410d203e0c6c350cdc290c601d0b0408 16 6 10 14 0 5 (i - 64) (compactToken t) else dagLookupLinks 0x90844763a3711149c89c243662149b074c81c7c0135fa1af7d57a663c731d92ae659706b37539b31ed6cb69c6b3a518fb6c1995d8d2e4216d14af1e56842a24946aa9e544c0ca513d1c32885742089f860edba7291358f18d7cbca859542a2a13f4892b443971def8d6645a442a0c11ec8785c37921989098d02a881014054b022200c14030c0006 0x21b61821b19e21ad9a21a99421a526214cae21a036219c34219a1821959f21919e218d9521899421852721811b217d172179112175102170a2216c3621682a2164282161a8215d2c215924215514176cac21504c214c3c16700c214a9c214622214221213e18213999213594213132212d26212925212524212110211cba2118ae2114a91d5ca121109e210c9121088c21044221003620fc3520f83216d42a1d5c2920f42620f01e20ec1a20e80820e5a420e04c20dc4020d81c20d69c20d22220ce2120ca1820c5aa20c19d20bd9420b92620b52120b11a20ad1020a8ad20a4a220a08c209c42209841209440209036208c352088341d58122084111cec10208008203e181ff9271fe1251fb5111f71101f24af1ef8ae1ed0a91eb0971e78931e288d1dd48c1d481e207e9c1ff53120792d2029251fed191f65101f20b92074b51f3cad1f18a11dc08c1d441e207219206e182069271fd9252065231fa9111f61102060af205cab2058a91eac971e74931e188d1dbc8c1d401e205619205218204d272049231fa5111f5d102044af2040ab1ea8971e70931e148d1db88c1d3c1e203e182025272005261fa1111f59101f38af20389d20349c1ea4971e6c931e108d1db48c1d381e20329c202daa1ff5a91fd9a820299d2025941fe91a1fcd191fc9181f9d102020b6201cb52018b41f30ad1ee8a21ecc9d1e94951e68911da88c1d1c1e1d181c201619201218200d272009262005102000ab1ffcaa1f14971ee4961ec8911e048d1da48c1ffa9c1ff6221ff2181fedaa1fe9321f99101fe4a91f04a11e90951da08c1d141e1d101c1fe2181fdd9f1fd99e1fd5951fd1941fcd271fc9261f95111f91101f2caf1fc49f1fc09d1e8c971e64931e008d1d9c8c1fbc2b1d6c291d641f1d0c1e1cd4081fba211fb6181fb1a91fada61fa99e1fa59d1fa1941f9d261f991a1f95191f91181f8cb91f88b51ed8a21ec49d1e88951e60911d988c1f84411f803e1d88291d081e1d601d1d041c1cd0081f7e191f799f1f759d1f71941f6d271f69221f651b1f611a1f5d191f59101f54af1f50ab1f28a31f00971ed4961ec0911dfc8d1d948c1f4c371f48321d841d1ccc081f469c1f21a91f41a61f3d9d1f39941f352d1f31251f2d191f29101efca21ebc9d1e84961df88c1d001e1f269c1f22221f1e181f19aa1f15321f11221f0d211f09201f05191f01101efcba1e80961e5c921df48c1cfc1e1efa181ef59f1ef1951eed941ee8af1ee4ae1ee09f1edc9e1ed88d1ed48c1cf8121ed2181ecd9f1ec99e1ec5951ec1941ebd271e7d1b1e59171df1111ded101cf4a21eb8361eb42a1eb29c1eae221eaa211ea6181ea1a51e9d991e99941e95321e91261e8d251e89101e84ba1e80ae1e7ca91e54921e50911de88c1d80351ce81e1cc4081e7a9c1e76221e72211e6e181e69aa1e659d1e61941e5d261e59211e551a1e51191de5101d7cad1ce4a21d54a11ce0a01cc08c1e4c421e48411e44401e40361e3c351e38341d58121e34111cec101e30081e2e211e2a181e25aa1e21a91e1da81e199e1e159d1e11941e0d311e092d1e05261e01191dfd101df8ae1df4a21df09d1dec9c1de8961de4921de0421164411160401d78291cdc1e1cbc081dde191dd99f1dd5941dd1271dcd261dc9251dc5241dc11b1dbd1a1db9191db5101db0af1dacab1da8a31da4a21da0971d9c951d988d1d948c1d90371d8c3610a8351d741d1d50131cd8120b2c081d6d191d89111d85101d80971d7c931d788d1d748c1d4c1e1d719d1d6d9c1d69941d65251d61101d5ca11d589d1d54911d508c1d4c341d4a181d459f1d419e1d3d9d1d39941d35271d31211d2d1b1d29191d25111d21101d1caf1d18ae1d14a31d10a21d0ca11d088d1d048c1d00371cfc2b1cf82a1cf4251ce81f1cf01b1cec191ce8131ce40f1ce00d1cdc091cd8081cd4951cd08d1ccc8c1cc8311cc4131cc00f1cbc090b2c081c5a191c46181be9271bc1251b91231b65111b15101a7caf1a48ab1a1ca919e09719a49319488d18ec8c18343717a41f17441e1114081cba9c1c55941be5311cb52d1c1d251bdd191b8d151b05101a78b91cb0b51ad0ad1a70a11a449d18dc8c1830411cac3e1ca83c189c3518202917401e110c081ca6191ca2181c9d271bb9251c99231b55111b01101c94af1c90ab1c8ca919dc9719a09319388d18d88c1c88371c84321c803017a01f173c1e1108081c7e191c7a181c51941c75271c71231bd91b1b51111afd101c6caf1c68ab1a6ca319d897199c9319348d18d48c1c64371828351c60331c5c32181c2b179c1f17381e16c01b1140091104081c5a9c1c55aa1c51a81bfd321c4d211bd5191af9101aa4ba1c48a91a68a118d08c18784118182917341e1100081c46181c419e1c3d991c19271bf9261c39191c35171b4d111af5101accaf1aa0ae1c309f1c2c9d19d49719989319308d18cc8c1898371874351c282717981f17301e16bc1b113c0910fc081c269c1c21aa1be5a91bb9a81c1d9d1c19941bd11a1bad191ba9181b89161b49101c14b51ac4ad1a94ac1a189d19c09519949118c08c18943517141e17881d17101c10f0081c12191c0e181c09271c05261c01231bfd111bf9101bf4af1bf0ab1a64971a40931a149119248d18bc8c1bec3718141f10ec081bea9c1be6221be2181bddaa1bd9a91bd5941bd1321b85151b45101a90ba1bccaa1bc8a91bc4a81a54a11a3c9d19bc9518b88c186c41180c2917e425170c1e17841d17081c10e8081bc2181bbd9f1bb99e1bb5951bb1941bad271ba9261b41111b3d101ac0af1a8cae1ba49f1ba09e1b9c9d19b89719909319208d18b48c1890371868351b982b1b942717801f17041e177c1d17001c16b81b11340910e4081b929c1b8e221b89aa1b859d1b39941b81321b7d301a88ba198c9d1b78951b749418b08c18644116fc2a1b701d1b6c1c10e0081b6a211b66181b61a91b5da61b59a41b559e1b519d1b4d941b49261b451a1b41191b3d181b39161b34b91b30b51a84ae1a109d19b49519889118ac8c1b2c411b283e1b243c18603517c42516f81e17781d16f41c16b41910dc081b22191b1d9f1b199d1b15941b11271b0d231b09221b051b1b011a1afd191af9111af5101af0af1aecab1abca31a80a21a50971a38931a0c91191c8d18a88c1ae8371ae4331ae032188c2b185c2918081f17e01b17c01911300910d8081ade9c1a79a91ad9a61ad5a41ad19d1acd941ac92d1ac5251ac1191abd101a4ca21a349e1a089d1a049c19b09619849219188c18583516f01e10d0081aba191ab6181ab1271aad231aa9221aa5111aa1101a9caf1a98ab1a94a11a90971a8c951a88931a848d1a808c18542918041f17741316ec1210cc081a7e9c1a7a221a76181a71aa1a6da91a69941a65321a61221a5d211a59201a55191a51101a4cba1a309d19ac9619148c18504117dc2516e81e10c8081a4a9c1a46221a41aa1a3d9d1a39941a35321a31251981161911101a2cba1a28b81a24a21a20a0184c4117f83516e42a17fc1110c4081a1e181a199f1a159e1a11951a0d941a09271a052619a91b197d17190d111909101a00af19fcae19f8ad19f4a319f0a219eca119e88c18883718483517702b16e02a16b02719e413112c0910c00819e29c19de2219da2119d61819d1a519cd9919c99819c59419c13219bd2619b92519b51019b0ba19acae19a8a919789219749119709019048c18444117bc3116d41e10bc0819a69c19a222199e21199a181995aa19919d198d9a198994198532198122197d2119791a197519197118190110196cba1968b91964b81960ae195cad1958ac19548c18404117b83116d02a17642916cc2819501217681116d81010b808194e21194a181945aa1941a9193da819399e19359d193194192d3119292d192526192119191d101918ae1914a219109e190c9d19089c19049619009218fc42183c3517b42516c81e10b40818fa19147a1818f59f18f19d18ed9418e92718e52618e12318dd1b18d91a18d51918d11118cd1018c8af18c4ab18c0a318bca218b89718b49518b09318ac8d18a88c18a43718a03618842b18382917f41f17d81b17b01917601316c41216ac0f1128090b30081831a9189d9d189994189525189119188d101858ad1854ac18889d18848c17f02a175c1e188218187d9f18299d187995187594187127186d1b186919186517186111185d101858af1854ae1850a3184c9f18489d184497184093183c8d18388c17ec2b17e82a17581f17541e11240818369c183222182e21182a201826181821aa181da9181994181532181121180d191809101804ba1800ad17fca917f89d17f48c17f04217ec4117e84017d42417501e11200817e59d17e19417dd2517d91017d4ac174ca217d04017cc2a17c82817c59517c19417bd1b17b91717b51117b1101748a217ac2a17a82817a69c17a222179e21179a18179599179198178d94178932178526178125177d241779101774ba1770a9176ca117689d17649117608c175c42175841175440175036174c3217483016a81a111c0817461817419f173d9e17399d173595173194172d2717291b172517172115171d111719101714af1710ae170ca31708a21704a11700a016fc9f16f88d16f48c16f03716ec3616e82b16e42716e02516d41f16dc1b16d81916d41316d00f16cc0d16c80916c40816c22116be1816b99d16b59416b12116ad1016a8a216a44016a036169c34169a18169194168cb91684a1167c9510b08c166c40169436164434163c2a16382816919c1668401658341634281688ad16789510ac8c166434165428168d9d1689941680a216503416302a161c281685a81680c416709416604c164c40161828 17 6 10 14 0 6 (i - 128) (compactToken t))) else (if i < 256 then dagLookupLinks 0xde51d9d2d807d48ed306cd57cb87ca45c8c6c317c00cbec5b995b7c7b40fb1c9ad91ab0aa45ba2c69c5a9a09935b91c68adc8889819c80067c10798a7512714f6cd2690f654f63095c5b594c525c51c24e8d4e414a504650428f41c33bd83989339832c32b1f269222cf20891dcb1c461421114b0e4c0d830a0e049603c3000f 0x292a9c292622292218291daa28e9322919222889102874b92914ae282ca120c09616b89511dc8c27dc42279040266c1e25e81c291218290d9e29099d29059428e52628cd192885102870ad2840a220bc9616b49511d88c27d836278c34271c2a26c02826681e25e41c28da2c2901a828c92426644c27d44026bc3426501c28fe9c28f9aa28f59428f12528ed2428e91928e510283ca2280c9628e04225dc4027d03427182a26b82820b8b82838ac27804c266040271434264c1c28de9c28da2228d61828d1aa28cd9428c93228a910286cb928c4ae2808a227f0a120a89611d48c27cc4227b841277c4028c03626903526583426481e268c1d26441c25a80828bd3c28b92428b49427784c26b04025d02828b01c20b0ac20a49427744c26ac4022c01c28ae2828a92420a09427704026a83426401c28a62128a218289da628999e28959d289194288d262889192885102880b9287cb62868ad2834a228049627ec9511d08c27c83627b435276c3427102a26f42926a42825a408286621287a1828759d287194286d252869102860ae2828a2270c3626a034263c1e25c41c2866a42860c427644c269c3425c01c285e9c285a212856182851a9284d94284932284519284110283cba20b8ad2838a128348c27c44227b04127604027082a26f029263812261c1125bc1025a00828321c282da82828c416a894275c4c26984025b81c28269c282222281e21281a18281599281194280cba2808ad20b0a128048c27c04227584027043626341225b41028022127fe1827f99927f59427f12527ed1027003626943426301e2741a926e1a827e99d27e59c27e19427992527dd1927d9102664b925dcb827d4ad27d0ac27cca127c88c27c42a27c01e209c1227562127be1827b92527b51027b0ae20989627483626ec3426881e26181c27ae1827a99f27a59e27399d27a195279d9427992727951b279119278d102788af2784ae2780a3277ca127789f27749727708d276c8c27683227642b27602a275c1f27581e20e01320941216a41111cc082756a427522c274cb826f0ac27484c26141c27469c274222273e21273a202736182731aa272da92729a827259427213226c919271d102718ba2660ad2714a126b09d27108c270c4127083627082a269c2927041e27001d20901216a01111c80826fe2126fa1826912526f51026f0ae208c9626ec4026841e26101c26ea1826e59f26e19e26dd9d26d99526d59426d12726cd2626c91b26c51926c11026bcaf26b8ae26b4a32658a126b09f26ac9726a88d26a48c26a035269c2b26981f26941d20dc13208812169c1111c4082691a8268d3023f8a020849426884c26844026829c267e22267a212676182671aa266d9d266994266532266126265d252659242655102650ba264cae2648ad2644ac25d0aa22c0a226408c263c4126383626342a2630291d581e1d581220d8111cec1011c008262e21262a18262525262110261cae208496261840261436261034260e1826099f26059e26019d25fd9525f99425f52725f12625ed1b25e91925e51025e0af25dcae25d8a325d4a125d09f22c09725cc8d25c88c25c43525c02b25bc2a25b81f25b41e20d8131cec1214781111bc0825b19d25ad9425a8a125a48c25a02a208012255a9c251da924d99424913224712d24592c24351a23f51623bd10235cba22fca221f04221983c21482a20d42611a808259d3824a9302489242358c4238cb82354ac21ec4c259848226c4021e03425969c2519a924d194259132258d2e25892d25852c24311a23f11623ad102580ba22f8a2257c4225783e25743c21442a20d026119c0825729c24cd94256d3225692e242d1a23ed1623a9102564ba22f4a225604221f841255c3e21402a20cc26119808255a9c2535aa24c99424a53225552125512024291a23e91623a5102388ba254cac22f0a2226842223841254830213c2a20c826119408251a2c25119c25453824a13024552024191823e51422ecc42384b822dca025404822604021943021302820c424253e9c2539aa25359425312e24851a246d15245114239d10252cba2380ac2350a225283e21dc2a21902411880825252c247924241518234cac2328a822d8a025203c21d434212c28251e9c251a222516182511aa24f194249d32250d2225092125052024111a239910237cba2500ae24fcaa22d4a222a89e22888c225c4222344124f83224f43021282a21602921242820c026167c0d11840824f19c24ed38244d20240d1824e8c422d0a022a49c24e44c24e048218c3021202820bc2424de2124da1824d5a624d19e24cd9d24c99424c52e24992624751a24691524491423951024c0ba24bcb62378ae2348a22338a123249e22848c24b84224b43e22583622303521d02a21b42521882416780d11800824652021843024b29c24ada624a99d24a59424a125249d192499102344a222cc96222c3521cc2a211c1e117c082495a424929c248e182489aa248532248122247d202479192475102374ba22c89622544222284121181e20b81a18001111780824729c246e22246a182465aa24399e24099a23c59423713222c5262460ba245cae22504222244121143620b432117408245a1824559f24519e244d95244994236d262444ae2440a2227837222035215c2b20e427243c1d11b80911700824392c24051421803c24369c243222242e21242a182425a5242199241d94241932241526241125240d102368ba2340ae2334ad22a09222808c224c42221c4121c83621b03120b01a1d5c12176c11116c082409a424059c22b9242400c423fcb820d894217c3c210c3423f80c23f69c23f22223ee2123ea1823e5aa23653223312523212223091922b518227d1023e0ba23dcb823d8ae23d4ac230c9622bc9422184121c43621ac3121542923d01e23cc1d11680823ca2c23c52021783023c22123be1823b9aa23b5a923b1a823ad9e23a99d23a59423a131239d262399192395102390ba2360ae233ca2232ca1231c9e22b096229c9213d48c22483622143521c02a21a82521742421081e20ac1a1ddc1218f81116740d0b68082359a9238d9d23899422ed31238525238124237d192379102374a223709d236c9c23689623649223608c22743521bc2a21041e115c08235e9c235a222355aa235132234d192349102344ba1800ad234096233c8c22444222104118003521001e11580823399423351a233116232d102304a2220c4120fc2a20a82611540823299d232594232116231d102318b82314a22310a022084120f82a17fc11115008215924230d202309142304b81d5c3423003022fe9c22fa2222f62122f21822edaa22e9a522e59d22e19422dd3222d92622d52522d11022ccba22c8ae22c4a9176ca122c09e20d89d22bc9c22b89122b49022b08c22404222044121b83621a4312170301ce82a176c2922ac2620f01e20a41a114c0822a99d22a59422a11a229d102298b82294ac22004120ec2a17681116d8101148082291a4228d2d228919228510228096227c9213d48c1cc83c21fc3520e81e20a01a114408222d302279202274b822729c21eda9226d9d22699422652d226125225d192259102254a222509d224c9622488c22442a22401e223e9c21fa21223a1822359d223194222d32222926222521222120221d1a2219162215101858ba2210ae220cad2208aa2204a222009e21fc8c21f43621502a11b40821faa41800b821f44c21f29c21ee2221ea2121e61821e1aa21dd3221d92121d51921d11021ccba21c89621c49221c08c21bc4221b81e 16 6 10 14 0 6 (i - 192) (compactToken t) else (if i < 320 then dagLookupLinks 0xd60ad153ce8bcc88c98cc845c744c158c044bc8fb98cb845b783b312b108ac53a754a5489e9b9d459c0599c9935a8f508e0586dd85077fd57e85781a71d968e4674666055fd95d4a57d6560751144f474dc64b894a45449742c7404a3a1938c533952d98242622c51dd41c46198b168c1584128c0d160bc506170486014d0005 0x2f7a182f75272f71192f6d182f69112f65102f60362f04282ebc1e2e801c2f5e9c2f5a222f561d2f52182f4daa2f49942f45322f20b921b0ad2980a121a49521709412608c2f00422f40362e58342eb42a2eb0282e501c2f3d942f391b2f351a2f31112f2d102f1ca1297c97125c8c2efc2a2eac1e2e781c2f29952f25942f211b2f1d102978a22ea82a2e74282e4c1e2edd252e91242f19192f15182f11112f0d102e5cad2f08a12f04a02f00972efc8c216c122ef9952ef5942ee82a2e9c282e401c2ef2182eed942ee8402e3c1c2ee6182ee19f2edd9e2ed9952ed5942ed1272ecd262ec9112ec5102ec0af2ebcae2eb8a32e58a12eb4972eb0952eac8c2ea83529742b29741f29701d21a01321681217ac111254082ea5952ea1942e9c342e381c2e99942e951b2e911a2e8d112e89102e84a32e80a22e7c972e788c2e742929701f219c1321641217a8111250082e72182e6d9f2e699e2e65952e61942e5d262e591a2e54ae2e50a22e4c35296c2b124c082e49952e45942e40342e3c2a2e38282e35112e31101070302df29c2db1a52d91a42d7d942d2d322d05312cdd302c7d102c0cb92434a12bac952b448c29e44228241a21481217a4111744101230082e2db02d293c2d4d302d212429e04c2af44029d0341740102e2a9c2e25a62e21a52e1da42d75942e19322d01312cd5302c71102c08b92430a12ba8952b3c8c2e144228201a21441217a011173c101224082e129c2e02182e0da62d71942e09322d1d262c6d10242ca12ba4952b388c2e044229f44129d84029cc36281c1a280019214012179c111738101220082e022c2dfda42df92c2d19242a704c2df43c29c8341734102df29c2dee222dea1d2de59a2de1992ddd982d6d942d49322dd9252dd5222c69102c44ba2dd0ad2428a12ba0952b348c2af0422ab4412a6c402dcc322dc83028181a27fc19213c12179811173010121c082dc6282cc9242c40b82a5040172c102dbd982ca5242dc0b42a644c1728102dbe202d15a82db93c2991182db4942a604c29c04029c41c1724102db29c2d82182d45aa2c61942dad322da93129751a2da5192971182da1102c3cba2bccad2b8ca12d9c962d98952b2c8c2aec422ab0412a5c4028142627f8252d941e2138121794111720101218082d92182d5d9f2d419e2c89952c5d942d8d262cf51a2cbd182c38ae2b04372aac352d882b2830271790111248091214082d862c2d81982cb9242a5840171c1015729c2d7e182d79aa2d759e2d719d2d6d942d69322d3d262d111a2cf1192cb51814e5102d64b92c34ae2bfca12b88952b288c2d60422ae8362aa8352a543429bc2a29882528101a27f419213412178c111718100e44082d022c2d5d982ced242c2cb82d58482ae4401714102d569c2d51aa2d29a92cd5a82d4d9d2d49942d45152d41142d3d102b9cb92c54ad2c28ac2bf8a12418952b208c2d383e29b82a2130121788111710101210082c99202d34b42a444c2d303c170c102d2e9c2d2a222d26182d21aa2d1da92d19942991212ca5192d15152d11102c24ba2d0caa2c10a12be49d2414952b1c8c2ae0422aa4412a40402d083229ec29299c25212c12178411170810120c082d069c2d02222cfe182cf99a2975992cf5982cf1942ced322c85102c20ba2ce8aa2410a12bb4952b70912b188c2adc422aa0412a3c402ce4322ce030282c192128121780111704101208082cde182cd99f2cd59e2cd1952ccd942cc9272ca51b2cc5172cc1162971152cbd142cb9112cb5102c50af2c1cae2cb0a32cac9f2ca89e2bc8972bc4932b588d2b148c2b00372ad8362a9c352a38342ca42b2ca0272c9c26216013212412177c1117001016840f1244091204082c99a82c953c2c90942a344c29c41c16fc102c8e282c89982c85242a304016f8102c82212c7e182c79a92c75a62c719e2c6d9d2c69942c652e2c61152c5d1414e5102c58b92c18ae2bf0a1240c952b108c2ad4362a98352a2c3429b02a29842521201217781116f4101200082c0a2c2b9d3c2c55302c51242becac2368a02b8494211c4c2acc402104102c4e9c2c49aa2c45942c41252c3d152c39142c35102c30ba2c2cad2c28ac2c24a22c20a12c1ca02c188c2c144217744116ec402afc352ac83429ac2a280c0e11f4082c11242340a02b80942a1c4c21184029a8342100102c0e9c2c0a222c06182c01992bfd942bf9322bf5262bf1102becba2334a12b7c952b548c2ac4422a90412a18402be83628081a27f01920fc1211f0082be5a82be0c42bdcac2bd8a02a144c20f81c2bd4102bd21c2bcda42bc9302bc09c2a104c16d4102bc5a82bc1242b79182bbcc42bb8b81618a02a0c4c20f41c21101021599c2bb5302a084c2bb03020f0102bae9c2baa222ba6212ba2182b9daa2b99a52b959d2b91942b8d211619152b89102b84ba2b80ae2b7cad2b78922b508c2ac0422a8c412a044029a4362980312b742611ec082b71a822a1242b6cc42b68b82a004c20ec1c2110102b66282b61b02b5d382b59242b54ac2280a02b50942b4c4829fc4020e8102b4a212b46182b41a62b3d9e2b399d2b35942b312e2b2d152b29102b24b62b20ae2b1ca22b18a12b14a02b108c2b0c412b083e2abc362a883529f83429a02a297c2528040e27ec0d11e8082b05982b01241774c42afcb8175c102afa9c29e1a92af59d2af1942a51252aed152ae9102ae4ad2ae0a22adca12ad8a02ad48c2ad042211c4116ec402acc352ac8342ac429224c1d2ac0112abc082aba9c29f6212ab6182ab1992aad982aa9942aa5262aa1252a9d242a99102a94ba2a90ad221ca12a8c952a888c29e83629983229783028281a21501217581117541016800e123c082a86192a82182a7d9f29d99d2a799b2a759a2a71952a6d942a51272a69232a651b2a61172a5d152a59112a55102a50af2a4cab2a48aa2a44a32a40a22a3ca12a38a02a349f2a308d2a2c8c2a28372a24362a20332a1c2b2a18292a14272a101f2a0c1b2a08132a04112a000f29fc0929f80829f6a429f12c29ed2429e84c17501029e69c29e22229de2129da2029d61829d1aa29cda929c99429c52129c11529bd1029b8ba29b4aa29b08c29ac4221183529a82921c81d29a41129a008299da82998c4174c9429944c299028298c1c298a1829859421b125298119297d102978b8214c9617489429742a297028296c1e29529c2929a929119428dd3128a110285cba2824a220d49627444226e84026801e260c1c27404c27e84027303426081c296a9c2925a9290d9428d9312899102820a220d09629644226e04027e434267c1e26041c29629c2956182909942895102864b9295cb62850ae281ca22800a120cc9616c09511e48c295842275441273840272c3627503527283426781e262c1d26001c25b00829562c284cac27a04c27243425fc1c29529c294e22294a1d2931aa29459d29059428f5322941252891102878b9293caa2818a227fca120c89616bc9511e08c27e04227bc41279c4026741e26281d25f81c25ac0829262c291d9c28f13027984026d03425f41c293a9c2935aa29319429012528ed2428d119288d102848a220c49627202a26cc2826701e25f01c292d2c2844ac27944c26c83425ec1c 16 6 10 14 0 6 (i - 256) (compactToken t) else dagLookupLinks 0xcf0fcb10c6d1c40bc08ebfc3bd89b816b686b01aae08a818a5c9a191a0c39cd09a4a9650954491508c548658834c804c7c11769670596e486ace674e62935ecf5cc85756544c4f934a5547ca448d410e3e0c3acd384a37053547338731c72e0f2cc529cc270b258623c721c81f4a1b1117cd14cc12c80f4e0c8b07550293000a 0x36229c361d9435793135ed2535b515351d1034c4b93504ad2488a1347c8c36183e29d01e21e01218201112bc0836169c361222342221342a20360e1835b121358919351910333042342041332c4036083e29cc1e28501a181c1112b80836069c3601aa35fda935f9a815b99435d53235ad1535151034ecba345842341c4133e44033083029c81e284c1a18181112b40835f62835f2203579b435eda835a92035611834e8b835e84834504029b81c28481835e69c35e1a635dd9435d93235d5103500ad34e4ac2484a134b49534788c35d03e21dc1218141112a80835ce2c35c52033dc4c35caa435c5a8355d9c35c13c269d2435bc9433d84c29b428274c1835ba9c35b62235b22135ae1835a9aa35859e35a53235a130358d2635692434e0ba34b0ad359c9535989434748c341841359436306c3129f02921d81218101112a40835922c358e1c3589b435852033d44c35803c357e9c357a223576183571aa356da926c99a269d99356998356594356132355d1635491034dcba3558aa2478a1349c9534708c344c4234144133d04035543229ec1d28441a21d412180c1112a008355228354e2035491835444c35404833cc4029b01c284018353e21353a183535a635319e352d9d35299c35259435212e351d2635192535151034d8ae2474a134ac95346c8c351042350c3e34483634103533c83430681921d012180811129c08350a2034c5b43505a83501302374ac34a8a021cc4c34404021bc1034fe9c34f9aa34f59434f13234ed1034e8ad34e4ac34e09d34dc9534d88c34d442180441346835343c3429ac12283c0e12900834d22c34cd2c33bc4c34ca9c34c62234c1aa34bda934b99434b53234b11534ad1034a8ba34989634384234084133b84029a81e28381a128c0834a6a434a1a4349d2422c8b83498ac33b44c21c82834942429a41c21b810349218348d9e34899d34859c348194347d263478ae34749d347095346c8c34343634043533b03429a01228340e128808342e201804c43468b817f01034669c33ed9d346194345d253459103454b53450ad344c9534488c34444221cc41344035343c3422542934381d34340834329c342e22342221342a203426183421a9341d94341921341519341110340cba2228ad3408a134048c29e81e28601a21f41217ec1117e81012e00834021933fe1833ed9f332d9d33f99b33f59533f19433ed27332d2533e92233e51033e0ab33dca333d89f33d49733d09533cc8d33c88c33c43733c03633bc2b33b81d33b41333b008339619336e1833159432a8ab326ca332448d32048c318c371ef835315829312c1330fc0833ae9c33899433312533111033a8b532f0ad31f88c31884131d43531802931541d30f80833a61933a218338595338194330d10339cab32bca332b8a132a49f32609732388d31f48c339837317c2b31501d31281330f40833969c339222338e1d3389aa3385a93381a8332531337d2612c52512c12433051032d0ba3378ad3374a932b4a132a09d31f08c31b842337035317829314c1d30f008336e1833699f336599336195334127332125335d1b33591a127d191259180fb51032ecaf32ccae3354a333509f325c9732348d31ec8c31d03731b436334c2b33482931481d31241330ec0833469c33319d3341943268b9333cb532e8ad32589531e48c333a1933361833319f332d9d33299b332595332194331caf3318ab32b0a3329c9f325495322c8d31e08c331618331127330d253309151071143305110fb51032e4af32c4ae32ac9732989332288d31dc8c31ac3633029c32fda632f9a532f5a432f19d32ed9432693132e92532e51032949e32509632248c31204131cc3531a4341ee82931441d31101130e80832e21932de1832d92332d52232d11132cd1032c8af32c48c32c03731c82931a02831741f1ee41d31401130e40832bda932b9a832b59432b13132ad1032909e328c9d32208c32aa9c32a62132a218329da9329994329532329126328d25324d1a321d103288ba3284b93280b82708a2327c8c319c42316435313c2932781232741132701030e008326e9c326a223266183261a9270999325d943259323255303250ba324c9e32188c319842324a213246183241a9323da532399d323594323131322d253229103224ae3220a2321c9e3218963214413194361ed82931381d310c1130dc08321219320d9f32099d32059432012731fd2331f91b31f51931f11131ed1031e8af31e4a331e0a131dc8c31d83731c42b31902a31601f1ed41d31341130d8083189a931d59d31d1943120b931ccad31c8ac31c48c315c2a31301c31081231c21831bd2731b91131b51031b0af31ac8c31a83731a42931a028319c1b319813319409319008318e9c318a223186183181aa317da93179943174ba3170aa316ca93168a831649d31608c315c42310412315a18315527315125314d113149103144af3140ae313c9331388d31348c313036310012312e9c312a21312618312132311d2d3119223115103110ba310c8c3108423104361cf83431002830fd9430f91b30f51930f11130ed1030e82b30e42a30e01b30dc0930d80830c1a930a59430342a3010282fec1c30d69c30bda930d1a5309d9430302a300c282fe81c30be2c30b59c309130302c4c3064403024282fe41c30ce9c30c9aa308d2430c4423004403060342fe01c30c29c30be2230ba1830b5aa30ad94308932307cb9299ca117e49512848c305c423044402cf82a2cc0282fdc1c30b22c30ad9c3040403020282fd81c30aa2130a61830a1aa309d9e3085263078ad3068a117e09512808c305836303c342fd41c309a9c3095aa309125308d243089193085103080422fd040305434301c1e2ff81c307d9d3079942998a230182a2ff4282fcc1c307621307218306d9930699417d49430142a2ff028302d31300530306525306124305d193059102fd0b83054ac305218304d27304926304519304111303d103038ae29941f17d01112780830369c303222302daa2cf99d26c59c3029943025322cf9252cc124302110301cba30184130143515702929901d17cc11127408301218300d9e3009273005262cc1193001112ffd102ff8ae2ff4352ff02929901f17c8111270082fee182fe99e2fe5272fe1262fdd192fd9112fd5102fd0ae2fcc35298c1f147811126c082fad952f91942f5d1b2f3d102198962ee42a2e98282e701e2fca9c2fa9942f59312f85252f71242f4d192f39102194962fc4422edc402f18342ed02a2ecc282e6c1e2fc2192fbe182fb9272f81192f6d182f35102190962fb4362e90342f14282e681e2fb2212fae182fa99e2fa5312f69262f49192f31102fa0b92f28ad2984a1218c9617c49512688c2f10362ef8352ec82a2eec292ec4282e641e2e481d2e34082f9e192f999f2f959d2f91942f8d272f7d1b2f651a2f2d102f88af2f24a121b49721889617c09512648c2f0c2a2ef4292e601e2e441d2e30082f59a92f859d2f819c2f7d942f451a2e5c402f08342ec02a2e84282e541c 16 6 10 14 0 5 (i - 320) (compactToken t)))) else (if i < 576 then (if i < 448 then dagLookupLinks 0xeb0be653e34ce00dd95bd319ccd9cac8c80bc608c30cc282c184bb98ba45b593b484b1cbab99a988a455a2c6a0c89b959b02984b94118e578c48898b87c784cc818d7adb76d0750773086f8e6959668b630e5cd95462514c499f40a43b9435d73446310d2c92294d2358200d1d4b171913cd1381100e0c10075306c200d80003 0x3cb5a43c21193be5103cb0a13caca03ca88c3674352b241d3ca4113b6c0d0aec083ca2183c9d263c5d253c2d243c99193c95103c50963c1c953c18943be08c3c90323c8c313c883039b02930e81e2f38192b2011288c0d0ae8083c85953c81943c7ca33c78a23c748c3c70273c6c2634781330e4122f340d139c090ae4083c6a183c65a53c61a43c5d9e3c59943c55263c50ae3bdc8c366c353c4c2534701d2b1c110ae0083c499d3c45943c41233c3d223c39213c35203c311b3c2d1a3c29113c25103c20ab3c1ca33c18a23bd88d3bd48c3b8c353b80333b683239ac2b3668293c141b3c10192b18132b141128880f1398090adc083c0e1e3c09a93c059d3c01943bfd2e3bf9253bf5223bf11a3bed193be9103be4b63be0a23bdc963bd8953bd4943b88413b643e3bd0353bcc3136642930dc1e2f30192b101128840d0ad8083bc99b3bc5953bc1253bbd1b3bb9193bb5103bb0aa3baca33ba89e3ba4973ba0963b9c953b988c3b84353b7c333b60323b942b3b902739a81f36601d346c1330d8122f2c0d1394090ad4083b8c953b888d3b848c365c292b0c1328800f1390090ce8083b81193b7d103658ad2b0896287c92138c8c3b78353b74343b701e3b6c1a13dc083b68953b648d3b608c3b5c293b5813287c0f3b54090b44083b46213b36183af9313add253a95103a4cb93a38b839f4ad39c48c3464362af81e2270123a68b83a2cac3b51193b4d183aa5113a85103b4a9c361222342e21342a203b461836119d3b39943ae9313b412d3b19213ae5193a81103a00b93a64ae24a8ad39fca139bc8c342c413b3c3e345c2a2af41e226c12189c111388083601b43b39a81aa4c43a28b83458283b369c3b31a53b2d9c3b152d3af1253b29193a7d103a60ba24a4b91aa0b83a48ad3a24ac3b24a139b88c3b20262af01e2268121898111384083b1db03acd183a5cb83a1cac3b1a213b16183afd303b11263b0d2439e4ad3b08953b049439b48c3454362264123b029c279a1e3afe1c3afa183af5aa3ae9a935f19d3af1943ae11a3ac9193ac5183aa11039d0b93a58ae24a0ad1a94ac39e0a139cc9539b08c3aec3e34502a2ae41e2260121894111380083aea203571b43ae5a83ae1301a90c43a18b8344c282ae01c3ade9c3ad9a53ad59d3ad1943acd323ac9253ac5243a9d103a54ba249cb91a8cb83a44ad3a14ac3ac09e39ac8c2adc1e2b001d2ad81c225c12189011137c083abd3c3ab9301a88c43a10b83ab4943ab01c3aae2c3aa9b03aa5a43aa1243a9d181a84b83a0cac2ad41c3a9a1e3a96183a91aa3a8da83a892e3531253a85203a81193a7d103a50ae2498ad1a80ac3a40a13a08a039dc9539a88c3a783e34481e225812188c111378083a75b03a04ac3a729c3a6d2e3a69253a65193a61103a5cad3a58a13a54953a508c34441e2ad012222e213a4e183a01a935099d3a499439d1313a45193a41103a04ae39f8a239d8a039c896222c4134402a2acc1e2274111374083a3e183a059f18559d3a39943a35273a31263a2d1b3a29113a25103a20af3a1ca33a18973a14953a10933a0c8d3a088c3a043718543534681f343c1e2afc132ac8121370083a022034c1b439fda82344c439f8b822543434382822441039f69c39f1a939ed9d39e99439e52d39e12539dd1039d8ac39d42a2ac41e136c0839d1a839cd3022ccc439c8b8224c282ac01c22401039c61839c1a8348d2539bd1939b91039b4a939b0a139ac9539a88c34341e2abc12136808398221394e1839213138dd2539a51538351037f4b937ccb83760ad39a09c368c8c3400362a841e396219394a18399d9e39999c39959b38fd2738d92538a1233991173881113831103778af375cad3738ab398c9f39889e37109736dc9336b48d36888c34303733fc362ab81f2a801e223c13188011107c0839869c398218395994397d2d39192138f5193821103774b937bcae37e8ad3770a136808c33ec2a2a7c1e187c11133c0838f125397919397518381d103970a033e8342a781e396d193969183871113819103964a1370c97367c8c2a741e39629c395e1c3959aa35f9a839552138ed1938151037b8ba395030341c2933e4282a701e187811133808394e19394a1839459b394199393d98391523393919393517386d1138111037e4af37b4ae3930a137089736788c392c273928263924242ab41f2a6c1e28781b223813187411136409133408392218391da439112138c51938c11838691037a8ae37a4ac2a501e187011132808391a213916183911a938bd9d386594390d263909243750ad39049539009436708c33e0362a4c2a2a482838fe9c38fa1838f5aa3591a938f1a638ed94389d1538611037a0ba38e8aa38e4a8376ca137349d36f495366c8c38e03633d42a34142933d028307c252a441e2aa41d2a401c186c1113240838de1938da1838d59f38d19b38cd9538c99438c52738c12638bd23385d1138591037dcaf379cae378cab38b8a338b49f38b09e36f09736d89336a88d36688c38ac2b38a82a38a4272aa01f2a3c1e2a9c1d2a381c28741b223413186811168c0f135c0913200838a29c389d9d3855943899323895303798ba3890942a342a388c1d38881c186411131c08388621388218387da93879a63875a4354d9d38719a386d9438692638652238611a385d193859183855163850b93794ae3748a136ec9536d49136648c384c4138483e38443c33cc2a2f28252a301e2a981d2a2c1c287019186011131808384219383d9f38399b383595383194382d2738292338252238211b352919381d17381916381511381110380caf3808ab37d8a33790a237889f37689737449537309336a48d36608c38043738003337fc3234101f33c81e30781b2f2419223013185c1116880f13580913140837fa9c37f6183775a937f1a637eda437e99d37e59437e12d37dd1937d9103764a23740a1372c9e36e89636d09236a08c33c42a2a281e18581113080837d61937d21837cd9437c92737c52337c12237bd1b37b91137b51037b0af37acab37a8a337a4a137a097379c9537989337948d37908c340c1f33c01e2a94132a2412130408378d9d3789943784ac3780a2377ca02a202a377a9c3776223771aa376d193769103764ba36e49622283534082933b8282a1c1e221011130008376219375e1837599f375594375123374d1b3749113745103740af36e097369c8c373c2b2a901f2a181e286c1b220c1313500912fc08373a9c37359d373194372d323728ba3724b83720a2371ca02a142a22081d37181137141012f80837129c34a621370e1e370a183705a53701a436fd9d36f99436f52636f12536ed1036e8ba36e4ae36e0ad36cc9236988c33b4362f2031221c292a081e2a8c1d2a041c22041112f40836de9c36d99d36d59436d13236cd1a36c8ba36c4b836c0ac2a002a22001d36bc1136b81012f00836b61836b1a436ad2d36a91936a51036a0ae369ca036989629fc1e21fc1112ec0836959d36919b368d9536899436852236811b348519367d163679103674ab36709f366c9736689536648d36608c365c3536583334041f33b01e2f1c192a881329f81228680f134c0912e808363a9c36061835b92d357d253539102490b934c8ad34908c29e41e285c1a21f01218341112d40833ec4036569c36119d36019435f1253571193531103508ad34c0a1348c8c342c3529e01e21ec1218301112d00836529c363e1835fd9435cd2535c921356d19352d1034d0ad34bca134888c30742529dc1e28581a21e812182c1112cc08364e19364a1835f99436452335911b354d113529103640af34a49734848c34202b332c2a29f41f29d81e28641b21f81318281112e40912c808363e2c33f44c363a9c36362236321d361daa360da9362d9e15b99435dd3235651935251034f4ba3628ad34b8a134808c34604234244133f04033602a30702529d41e28541a21e4121824110fe408361220362448345c40 16 6 10 14 0 6 (i - 384) (compactToken t) else (if i < 512 then dagLookupLinks 0xad17a757a40da0109d4b9c44998b984596879449918b8f888c0e8a08861083c9804e7c507850774473506f506f016e82699468456744605c5f055ad15a4256ce50994fc3491b44d140d03e0b3d043b86380e358a33c731892f882dc72a0f280825c92446208f1e881c0a1a08178a15c7140712080f0c0cc90a0b068e034d000d 0x40f22140ee1840e9a940e5a640e19e40dd9440d92640d51a3e8d193e591840d0b94084ae3e04953d448c40cc4140c83d37483540342a4028252bf01d28cc191d88120c100840c61940c19f40bd9d40b99440b52740b12240ad1b40a91a40a51040a0af4080a23d408c409c3740983339dc2b374429405c1f40301e4024192338131d84121424090c0c084095104090a1408ca040889740848d40808c39d82940581f402c1e2bec1328c80f141c090c0008407e9c39f222407a184075aa407132406d22406921406520406119405d104058ba39d442373c412be81e28c41a14180840561840519f404d954049944044af4040ae403c9f40389e40348d40308c402c3640299540259440202a401c28401a184011944004b83ea0a23734414014312be42923281d3fe4113fd4100bf40840119c400d3c4000b83ff4a03fd0104009323ffcac37303523241d3fe0113fcc100bf0084005194001113ffd103724352be01f28bc1b2318111410090bec083ea19d26c59c3ff9943ea1253ff5103720412bdc292bd81d28b8192314110be8083ff1113fed10371c353fe81f28b81b231011140c090be4083fe59d3fe1943fdcb93724b82bdca217fc951478943fd88c3718413714402bd42a28b42617fc1d1408083fd5193fd1113fcd103fc8353fc41f28b41b3fc0093fbc083f7e9c3f49a93fb9993fb5983f15943ed5323eb9313e81103e2cba312c422f5c3d2434292bac1d22fc111d48100bdc083fb1b03f65a83ed13c3ee9303ec9243e28c43e50b83e24ac1d44103fae9c3f45a93fa9a63f09943fa5323eb5313e75103fa0ba3f9c3d2430292ba81d22f8111d40100bcc083f9a9c3f95aa3f91a63f8da53f89a43f05943f85323e71103f80ba34a441242c293dec252ba41d22f4111d3c100bc8083f7e9c3f61aa3f55a53f01943ee5323e6d103e4cba3708413f78313f74302428293de8252ba01d22f0111d38100bc4083f462c3f399c3f70481d34103f6e9c3f69aa3f659d3f61943ec51a3ead193e69103e20a23f5c3e3f583c39d03531202a2f58252b9c1d22ec110bbc083f569c3f36213f2a183ec1aa3ea9a93e65943f51323e1cba311c422f543d3e00352b98293f4c1d22e8111d30100bb8081d2c103ea5193e61103f4a9c3f46223f421d3f3e183f39aa3f35a53f25943ee1323e5d103e48ba3dc4923d3c8c36fc413f30313dfc292b941d1d701222e4111d28100bb4083e8d113e59103e08973d388c1d6c123f2ea43f29a43f259c1d24103f22223f1e213f1a203f16183f11a93f0da63f099e3f059d3f01943edd263ebd1a3e9d193d51103efcba3e44ae3e18a23e0ca13dc0923c0c8c3ef84136f83531142a2f50252b901d1d681222e0111d20100bb0083eb62c3e99243e40b83ef4481d1c103ef29c3eedaa3ed1a93ee99d3ee5943ee1193edd103e3cac3e14a23ed83e39cc3531102a2f4c2524181d22dc111d18100ba8083ea59c1d14103ed69c3ed2223ece183ec9aa3ec5323ec12d3ebd103e38ba36f441349c2924141d22d8111d10100ba4083eba9c3eb6223eb2183eadaa3ea9a53ea59e3e099d3ea19a3e9d943e99323e89103e34ba3e08ad3e94aa3dbc903d348c36f0413e90312410293de4252bb41d1d641222d4111d0c100ba0083e8d9c3e89241d08103e86213e82183e7da93e79a63e759e3e719d3e6d943e69263e65213e611a3e5d193e59183d51103e30ae3e10a23e04a13d308c3e544136ec35310c2a2f4825240c1d3de0191d601222d0111d04100b9c083e29a93e519d3e4d943e49193e45103e40ad3e3cac3e38a23e34a13e308c22cc4139c83531082a2f442523681d2b84110b90083e2e9c3e2a223e25aa3e21323e1d2d3e19103e14ba3e108c36e44122c8351cf83434982931002823401d2b80110b8c083e099d3e0d943e09253e051036e0412334293ddc252b7c1d2304111d4c100b88083e01b03dfda83df8241ce8103df8ac2b74a022ac943df44c3df04022c01c3dee213dea183de59d3de1943ddd253d2d103494ae2bb0a22300963dd8403dd4363dd034230c1e22bc1c3dce183dbd183db8b836d8413dc8312b702922a81d3da8113d94100b7c083db4ac3daca036d43522a41d3da4113d90100b78083dc59d3dc1943dbd243db0b836cc4122a0293da0113d8c100b74083db9193db5103db09636c4352b6c1f22981113f4090b700826c5193dad1036c0352b681f22941113f0090b6c083da99d3da5943da11a3d9cb936c4b81570a21768951478943d988c36bc4136b84021102a17681d16d81c13ec083d95193d91103d8c963d883521101f16d8113d84093d80083d7d193d59113d4d1036b0352b641f28ac1b22901113e0090b58083d792436ac412b5c293d741d228c110b54083d71a53d6da43d69943d55103d64a23d38a03d34963d283d3d183c36a8353d60252b581d2288111cd4100b50083d5ea03d59b03d55183ca8b83d44a03d30943d14481cd0103d521d3d4d2c3d48ae3d40943d243d3d103c36a4292284111ccc100b4c083d38953d448d3d408c369c292b541328a80f13d8090b40083d3d193d39183c0d103d34a13d308c36983522801d3d2c192b50110b3c083d299d3d25942b4ca21cc8943d20403d1c2a14781c3d19193d15113d11103d0c353d081f1cc81110a8083c48953c088d3bc08c39c0292b481328a40f13c4090b20083cc1943c68a33c44a13c008d3bb48c34902b30fc2a2f3c252b441328a00f13c0090b1c083cb4a93d04953bfc8d3bb08c3684292b4013289c0f13b4090b08083d02183c5cad3cfca93c98a13c54953ba48c348c353cf83139bc29347c1d0b04083cf5953cf1943ceca33c2ca13ce89f3bf08d3ba08c3ce42b3ce0273cdc252b3c1328980f13b0090b00083cd9953cd5943cd0a33ccc9f3bec8d3b9c8c3cc82b3484293cc4272b381328940f13ac090afc083cc1943c94a33c74a23be88d3b988c39b82b3678293cbc193cb8182b341328900f13a8090af808 16 6 10 14 0 5 (i - 448) (compactToken t) else dagLookupLinks 0xf441ee19ea10e29edfcbdb91da45d611d408d04fcccec90fc453bf54bb8fb84db315ae14a953a3d6a04e99da959193888f90889c85cb830b7d96799077c7744e72876f0e6a92669062cf5f8d5ad356914da4485544113f533bce365631542d502b0928c925cc234a208b1ccf1b46180d154b12ca100b0d0c09cd060f034b000d 0x469ca8469a2146961846919e44e59446552e468d2646892546851045fcb94244ae3e60a146809e467c9c4190954010913bdc8c45d84138603546782532181e35481d30ac191f98121b44110e040846761846719e466d944669264240ae3e8ca146649e3e88953bd88c45b83d385c354660252c841d1f94121b40110e0008465d9d46599446552344752246511b464d1a46491144b91045f8ab43c4a3423ca24644973e5895464093463c923d548d3bd48c45d43545cc333a9c2b38582946381f46341b46301924f0131f90121b3c1116900f14e8090dfc08462e1846299e4625264621244238ae461c9438543546181d46141c1b38110df808461218460d9e46099d46059446012645fd1a43c0ae40d0a1400c9e3ca88c38503532142a2fa4252c581d1f841224e8110df40845f99c45f4ac459ca01f801c45f01045ee1845e99e45e59d45e19445dd2645d91a45d5184234ae40cca13e54953bd08c384c3535442a2fa02524e4121b2c110f580845d22845cd9c3848b81b289445c8402f9c3045982845c41c45c22145be1845b99d2c659440c9253bcd103844b83540ae24e0961b249445b44045b03615702a45ac1e45a81c45019d44cd9445a51a45a11840c4a1459c953bc48c38403532102a2f9c2545981d1f7c121b20110de40844752c45912145752045491944c91040c0953bbc8c2c643d4464313a9029320c1e2f98191f78121b1c110dd80845912345752245451944ed1144c510418c9740bc953bb88c4464333a8c29353c1f32081e30a81b2f941924dc131f74121b181114d8090dd40845959f458d9b45719a44e99544c1944498af4188a340b8a13bb48c44783744603335382b32042a30a4272f902524d8131f70121b141114d4090dd00845959445892045411a44fd1944e1104228a24180953bac8c2c643d382c2931e81e30a0191f6c121b10110db808459221458e184589a8453d9e4585264581244224ae382835352029457c1d45781c1b0c110db40845759d457194456d1b45691a45651945611043bca34220a2455c953ba88c445c333a882b38242945581f45541e44341924d4131f68121b081114c8090db00845529c454e1d45499e45459c454126453d2244dd104184b943b8a1417c953ba48c35304145383d3a802931e41e351c1d309c191f64121b04110dac08453619453218452d9f45299b4525994520af40a8ad4494a33ba08c451c3745183345143144702b44582724d0131f60121b001114c4090da808451219450e1845099f45059b45019544fd1b44d91044f8af4490a33b9c8c44f43735283544f033446c2b44542735181f31e01e24cc131f5c121afc1114c0090da40844ee2144ea1844e5a644e13244dd2644d9244214ae38143544d42544d02435141d31dc1c1af8110da00844ce1944c99f44c59d44c19444bd2344b92244b51a44b115448caf43b4a34210a244ac953b988c4468374450333a7c2b38102944a81b44a41a44a019449c1824c8131f58121af41114bc090d9c0844999444752c44951a449119448d104488a843b0a240a0954008923d488c2c643d380c2931d81e2f8c191f4c1224c0110d98084489304484a038083524bc1d1f481c448011447c100d940844799444752c44711a446d19446910420ca2409c953b948c444c3144483038042935101e2f881924b8121ae81114b808446621446218445da644599e44559d4451944209264099193b9110444cb94448b83a78ae3800ad37fcac350ca224b4961ae4951ae09414b48c444436444035443c3444382a44342444301e442c1d44281c14ec0844269c43ed313f652543e91943b9103e509635084124a835350429238c110cdc083f613144112543f92443b5104420a03e4c9624a4413a4835441c242388110cd808441a9c4415aa43eda941c99d44119443e51a43d51943d11843c9104320ba4178a24090a03e40963e3c94440c3e24a03531cc2a2f84252c541d2900192384110cd408440a1944061844012743fd2643f9104308ae417496408c9443f43343f03235001f31c81e2f80192380111474090cd00843ee2041a1b443e9a83ec53c43e5304170a03e389443e1a943dd9d43d9943ead3143d52543d12443c51043cca23e3496249c413a44352c501d237c110ccc0840e1a83e693043c92443c51843c0c44084a03e309443bd2e41852540a92443b91943b51043b0ba416c964080942498353a402931c41e2f7c192378110cc808438d95437d944340ad4304ac42d8a342b8a142949f42688d422c8c3a3c3534fc2b31c02a3098272f78252c4c1328fc0f1470090cbc0843ae9c43891043a8b54358ad4330a142f4a042cc95429091421c8c34f84141f8353a342931b01e34f01d3094190cac0843a61943a218439caf4398ab432c9542f09442588d42188c4394374390333a301d2c481328f80f146c090ca808438e9c4389324328ad42ecac43849d42c89542148c1aa4413a283543802434ec1d31ac1c0ca408437e184379264354af4324a142e8a043749543709342548d42108c41f4371aa0353a2429436c1b43681a4364182c441328f40f1468090ca00843629c435d324359254355104320a14308a042c49642a49542508c43503e434c3c41ec353a202931a81e2f74192c30110c9808434a1943461843219f434194433d2743392643352343311b432d1a4329114325104320a34308a242c09742bc9642a095429c94428c93428892424c8d42488c431c3743183343143241e82b1a942934e81f31a41e30901b2f70192c2c132c281128f00f28ec0d1460090c9408431195430d9443091b4305104300a342fca242f89f42f49742f09642ec8d42e88c42e42b42e02742dc2641e41f34e41331a012308c0f2f6c0d145c090c900842da9c42d5a542d19442cd3242c91042c4ba42c0ad42bcac42849142448c1a90413a183531981e34dc1d3088192c24110c8c0842ba1842b52742b12142ad1142a91042a4af42a0a1429ca042408d423c8c41e0371a8c353a142942981b2c20132c1c1128e80f1458090c880842969c4291aa428d254289244285194239104280ba427cb84278ac1a88413a10354274114270100c8408426e21426a1842653142612e425d2c4259264255104250ae424ca14248a0424496424095423c944238924234411a84353a0c2931941e2f68192c181128e40d0c800842319f422d944228af4224ab4220aa421ca34218a242148d42108c420c3742083341dc2b1a80293a081d34d81331901230840f2f640d1454090c7c0842069c34f93142012e41fd2c41f92541f51041f0b541ecad41e8a141e4a041e09541dc8c3a042934d41e2c141214500841ad254189103e2c962490411ef84034c835315834235c110c740841da9c41c92541a1194185103e28963a003534c4292358110c6c0841d69c41a93141d12d41c525417d103e249634c04141cc3d39fc352488292354110c600841ca2041a9b441c5a8419d183e20c44178b83e149441c0481ee83431442841be9c41b93241b4ba4174ac41b03e2484291ee42834b41d31401c2350110c5c0841ae9c41aa2241a61841a1aa3ea59e419d323ea5194191104170ba376c414198312478292c101d234c110c58084195b43e61244191183e10941ed834313828418e21418a1841859e418132417d26416cae3768352474291ed42834ac1d31341c2348110c54083e20b94178ad4174ac417095416c8c23444139f83523742934a81d31301c0c5008414618410d2740ed1140b910407c374054362c0c1f28dc1b1440090c4008416a9c41093141652d41392540fd1940ad1039f04141603d39ec354074290c3008415e19415a1841552741512340e11140a910414c374148332c081f28d81b1438090c2c0841461841352741192640dd1140a5104094ae39e8373754354140242c041f28d41b1434090c2808413e9c4109a941399d41359440f91a40d9104090ac41303e412c3d41283c39e03540442a2bf81d28d0190c1c08412619412218411d27411910408ca041143341103240701f40401e1428090c1808410e9c410a2241061d41021840fdaa40f93240d5104088ba374c4140f4314060292bf41d0c1408 16 6 10 14 0 6 (i - 512) (compactToken t))) else (if i < 640 then dagLookupLinks 0xe21cdc18d753d215cfc9cd4ac893c4cfc2c8bf4eba54b68fb602b114b082aa1aa943a550a24c9f0d9e4399d299c0968d944993c292078e1089d184d480527a5871a36d12681463d1608d5a9857cb50dc4e0b4c47494c474844ca41cc3f0b3c4b394c3454314c2d8f2894249023841ed31b8d19c714d40fd40e46079b06450019 0x4b41aa4b59a94b3da84b29a54b05944b9d2546c5244b991a4b95154b91144ae0b94408ad4310ac4124a14b8c953c848c4ac4414a943e4ab43d4a903c32e02a2fc0254b881e4b841d4b801c2014121c10110f20084b15954b01944b7d254b791b4b75174b71154404ad430cac41bca34120a14b6c973c808c35e42b32dc2a30cc272fbc254b681f4b641e4b601b253c132010121c0c111560090f1c084b5e9c4b5a184b25224b0d104b54b64ad4ad4400a14300a041b8953c7c8c4b503e4b4c3c4a8c3232c81e35d81d30c819200c121c08110f0c084b4a194b46184b41954b3d944b38af4b34aa4ad8a343fc9542fc943c788c4b30334b2c324abc2b4ab8294ab0274a88262538132008121c0411155c090f08084b2a9c4b25aa42f8ac4b20944a843e4b1c1d4b181c1c00110f04084b169c4b11a64b0d3242ecac4a803e4b082435d41d32c41c1bfc110f00084b06194b02184afd264af9234ad0af43f8a142e8a04af4953c748c4aac334a7c324af01b4aec1a4ae8182534132004121bf8111558090efc084ae69c4ae2184add324ad9264ad5254ad1104308a041b4964acc3e4ac83c4a783232c01e2fb819252c110ef8084ac6184ac12c4abd264ab92442e4a04aa8321bec111554084ab69c4ab1aa4aad9443f52542e1244115193c71104aa8ba35d0a22528964aa42a4aa0284a9c1e4a981c4a96194a92184a8d274a89264a85234a81114a7d104a78af43f0a142dca041b0974110953c6c8c4a741f4a701e4a6c1d4a68134a64124a60114a5c084a429c4a061847fd2146951049dcb641acad3ed4953c688c326c36357c3530c0312d2c1d1ff8121be8110ef00849d8a84a58484a569c4a119d4a019447f9154691104a50b643ecad41a8a13ed0953c5c8c4a4c3e4a483c3ae83532682a35782930bc252d281d1ff4121be4110ee8084a44b849d4a84a429c4a3e224a21aa4a0da94a399e46f59449ed3249311947f51544e51042d0ba4a34ae4a30ad4a2cac41a4a140189d3ecc953c588c38f84132642a35742930b8252d241d1ff0121be0110ee4084a12204a29383258284a269c4a21944a1d2e468d1041a0b943e8ad49d09e3ec8953c548c3570414a183d3ae4352d201d1fec121bdc110ed0084a169c4a12224a0e184a092e46891035904149a8313588293254282d1c1d1bd8110ecc084a069c4a01aa46f59449e53246851042c8ba38ec4149fc3149f83049a4252d181d1bd4110ec80847f11442c0b849f44849f29c49ed9449e92e49e5103ec4b943e4ad42bcac49cc9e419c953c508c49e03e3ae03532501e35601d30b4191fe8121bd0110ec00849de9c49da2249d61849d1aa49cd3246811049c8ba38e84149b8313558292d0c1d49c4110ebc0849c119469d11467d1038e4352d341f292c1b49bc111544090eb80838e04c49b43049b92c49b4b83554ac2d08a049b04c26c83449ac1c49aa2149a61849a19d47ed994679944199254015213c4d103580ae2d30a2252096499c40358c3635683449981e49941c496219493e1846751146591048d4af48a4aa3eb8973c448c4864332d041f2cdc1d29281b251c131fe0121bc0111538090ea80849929c49599446511043e0b9498cb64988b443dcad48c8a148a09e489c9c3c308c49843e49803d497c3c3ad4354860252cd81d1fdc121bbc110e9c08497a19497618467111464d104970af496caa3eb4973c2c8c4968334964322d001f2cd41d29241b2518131fd8121bb811152c090e980849629c495e224959aa48ed3249552646491042acba4950ae494cad4948ac48c4a148989e48b89d48949c3c288c38cc41494435494031486c29485c252cd01d1fd4121bb4110e9408493e1849399f49359e49319526c59449052748e926492d1b49291a466d1144b91043d8af42a8ae4924a34920a2491ca14918a049149f3eb0973dcc933d688d3c248c3ad03738c83549102b490c272cfc1f2ccc1d29201b2514131fd0121bb01116980f1528090e9008490a9c4905944669103eacb943d4ad42a0ac48909e3e98953c1c8c49003e48fc3d48f83c3ac8352cec1d291c191fcc121bac110e800848f61948f21848ed1148e91048e4af43d0a1429ca048c097488c923c188c48e03748dc3348d8323ac42948581b2510131fc8121ba8111518090e7c0848d69c43e22248d21d48ce1848c9aa48c59448c13246451043ccba48b49e3d648c38b84148bc312cb01d1fbc122500110e780848ba1846419448b5263e951a48b0b83ea0a238b4414850312cac2924fc1d48ac1148a8100e740848a61848a19f489d9e489995489594489127488d26466511463d104888ae4884ad488097487c8c3ac03738b0354854272ce81f2ca81d29181b4878134874124870111514090e7008486d944639104868a838ac4138a840484c264848252ca41d29141a1b981115100848669c486222485e184859aa4635944299324855224851213c151038a4b9484cae4848ad2ce4a22ca0a12c9ca024f8961b9495150c8c484442484041483c402cf82a4838292cc02848341e48301d482c1c4828084661954631943e911b3dc9173d61113c11102ce0a224f4962cf42a2cbc2848241e47fda9462d9447c89447b81d479c1c1b90110e680848229c481daa47f9a948159d48059c46299447c49448183d47b41d47981c1b8c110e5c0847fa2c48162047f19c47d530428cb847c09448104847941c480e9c4809aa48059c4288ac47bc9448003e47b01d47901c1b88110e580847fe9c47fa2247f61847f1aa47e5324284ba389c4147ec312c982947ac1d1b84110e540847ea9c47d52547e51946251047e0ba427cb84278ac3abc413ab8351b80110e500847de1947da1847d52746211047d0ae47cc373894352c941f1b7c111504090e4c0847ca1847c59e47c12747bd26461d10427cae3ab4373890352c901f1b74111500090e480847ba9c47b62247b1aa47ad9d4619943abd3247a93138953015711a47a5104274ba47a0961b74943ab042388c4138884029c42a1b70111b6c1014fc08479e1847999e479527479126461510478caf4788ad29c49747848d47808c427036477c12474d9d46fd9446c52446991a465d1840f0a13e84953c048c3aac3532482a2fb0252c801d1fb8121b68110e3c08477a21476e1e475a1c46fa18469526467525465924462d224610b940ecad3e80953c008c45ec413244362fac312c7c1d2910191fb4121b64110e3808477a1847499e47199d47099446c1264264ae4194a13e7c953bf88c387c3532302a30b0252c781d1fb0121b60110e28084775a846552445a518477028476e1847699e47659d46e59446bd2646551a45a1184260ae4760a13e78953bf48c45d03d387835475c2a2f9c252c741d1fac121b5c110e2408475a1847559e46cd2746b92626c519447510425cae3aa8373874352c8c1f1b581114f0090e20084752a0474e204749a846913c46b124468d1846291447469c474222473e1e473a1d47361c473132467131464d30472d2e40e0b9460cad3e74953bf08c47283d45e8352c701d290c191fa8121b54110e1c0847269c472222471e1e47199d47059447153247112e46891a4608ad3e70953bec8c354c4145e43545c031322c2a2c6c1d2908191fa4121b50110e1808470e284709b44705a846851847003032282846fe2146fa18466da646f5a546f1a446ed9e46e99946ad2646e51945611846e1164604b94254ae46dca13e6c953be88c45e04145bc3d386c3546d82646d42546d0242c681d2904191fa0121b4c110e140846cdb04671a8466918424cac46c83c46c5a846c13146bd2e46b92c46b526469125464d2446b11946ad104600b93e68ad43c8a14248a040d8953be08c45dc4146a83246a43146a0303aa02932241e2fa8191f9c121b48110e0808 16 6 10 14 0 6 (i - 576) (compactToken t) else (if i < 704 then dagLookupLinks 0xbe05bd43bc05bb43ba44b887b802b4cdb442b0ceb0c0ac52ab83aa45a68fa680a641a4c6a14e9d8f98d3949190518d4c8a0d86cd848980517ad675d471136e0c69d1651362c9600b5c8e59cb57c8548d50124dc94b89480e448e410e3c14384f358b31cf30462a582905241422081b9a19491358120510c50e890898050e0014 0x50359a503122502d104fe41e4f6c085029a45025985018305021a4501d305018b84fb09450141c501130500d2050081c5005a45000b84fb8a04fac104ffd9a4ff9214ff5104ff0354fec344fe81e4fe4084fe1204fdcb84fd99a4fd5994fd1224fcd194fc9104fc49e4fc09d4fbc9c4fb8964fb48c4fb0324fac1e4fa4084fa8b84fa4104fa19a4f9d994f98aa4f94a14f90954f8c8c4f88364f84354f80344f7c264f781a4f74124f70114f6c084e36214c79a94a259d4821994551944f691a4424b941d4ad4f64953d008c3b484133443636203530d4314f601d207c121cb8111048084f592c481d144f5c484f59b44c6da84a1d9c4f54944f501c4f4e214d8a184a299e41d0ad4f48954f44943cfc8c3b4041333c3630d0314f401d4f3c1c2078121cb4111034084f383c4f38c43b3cb83618ac1cac944f34284f301c4f2e214d86184a199d48199945399441cd253cf9103624ae2598961ca8944f282a4f24284f201e4f1c1c4ee1a94ed1a54535944f19254f151a4f11164ea4b94f0c953cf48c4e90414e803d4f081d2070121ca411102c084745954531944f05254f011b4efd1a4ef9173faca34ef4974ef0953cf08c2e282b2968274eec1f4ee81b259413206c121ca01115f8091028084ee69c4ee2184ecd224ec9214731104edcb64e9cad3fa4953cec8c4ed83e4ed43c4e88354e7c312e181d2068121c9c111024084ed29c4ecdaa4ec9a9472d944ec5104e98b94ec0964ebc954eb8943ce88c4e783d4eb41e4eb01d4eac1c2064121c98111020084eaa9c4ea6184ea12d4e9d254e99214521103fa0962590414e84354e7431258011101c084e969c4e92184e8d2d4e8925451d102590b94e84ad3ce48c4e70322e141e257c121c881115f4084e829c4e7da94e79a54519944e75313ce1104e70ba2578961c84944e6c2a4e68284e641e4e601c4729954515943f9d1b3cdd102574961c80944e5c2a4e58284e541e4d82184e1da94e09a54511944e511a4e4d164ddcb94e48953cd88c4dc8414db43d3338364e441d4e40192054121c7c111008084d3e184a159f472595450d944e3d1b4e39174e35113f98a34e30973cd48c3614373334362e102b2960274e2c1f4e281d4e241b2570132050121c781115e0091004084e229c4e1e184d7d944e05224e01214715103f94b94e18b64dd4ad3f84953cd08c4e143e4e103d4e0c3c4dc035331c2a2e081d204c121c74110ff8084e0a9c4d7a184e05aa4e01a94a099e4711944dfd104df8964df4954df0943ccc8c4dbc413318364dec1e4de81d4de41c2048121c70110ff4084de29c4dde183f95314dd92d4dd52544f9103f8096256c414dd03d4db8352564110ff0084dce9c4dca184d75944dc52d4dc1254dbd2144f510256cb94db8ad3cc88c4db0324dac3133302a2e041e2560121c641115d8084db69c4d721844f1943cc5104db0ba4dacb93608ae295c9e255c961c60951c5c9415d48c4da82a4da4294da0284d9c1e4d981d4d941c4d90084d8da44d6d2d4a052544e9104d503c3604353314341c58110fe8084a01314d892d4c65254d691544dd103600414d843d3b38354d4c241c54110fd4084d82194d3e184d7d274d792347051144d9104d743735f8354d70332e001f29541b1c501115c8090fd0084d6e9c4d6a224c61aa4d653226c5244384ba3954412df8294d601d1c4c110fcc0849fd9d44d5943950b83308ac2df4a24d5c404d582a4d541c4d52184d4d9e4c5d274b092649f91947011144d1104380ae4d48353308294d441f4d4011127c084d3d9a4d35254d312346f91144c1104d24ad3f7c973cc08c4d20334cfc324ccc302df01f29501b255813203c121c441115bc090fbc0846ed1144b5101070303b2c292dec1f294c1b1c401115b4090fb00846e91144b1104cf8304d38292de81f29481b1c3c1115b0090fac084d36184c4d274c492646e5114561104374ae3b28373938351070242dd81f29441b1c381115ac090fa8084d329c4c45aa46e1944d2d324709104370ba3934414d1c314cf4302dd4294d281d4d08191c34110fa4084d26184c41274af52646dd1144ad104420ae3b24373930351070242dd01f29401b254c1115a8090fa0084d229c4af1aa4d1d9944a994436d323b20ba392cb93928b82dcca2293c9e1c289515a48c4d18424d14414d10404d0c2a4d08264d041d4d001c15cc084cfe184cf9984c3d274aed264cf51546d91144a5104368ae4cf0374cec354ce81f293c1b4ce4114ce0090fd80846d59544a1943f791b3cbd103924ac2dc8a22548964cdc344cd82a4cd41e4cd01c4ccd944c391b4ae91a46d111449d10441ca34364a23f74973cb88c4cc8294cc41f4cc0134cbc124cb8111258084c922c4cb59848f5244348b84c14484cb0284c76214c5a184cada94ca99e4ca59949f12649092548f124480d224418b94344b8413cad4ca0a13ef0953ca08c3b00413300362fc8314c9c2a2d541d2938192030121c24110f44084c85a4480914433cac4c98484c0c3c4c969c4c921846b5104c8cb64c34ad4414a14338a03eec953c9c8c4c883e4c28354c10324c24314c08303af4292d501d293419202c121c20110f38084c862c4c722047d5a849e9244334b84c80a04c04484c7c284c7a9c4a122247d61d4c76184a119d4c719a4c65944c6d2e48151548051446b11041c8b93f64ad41c4a13ee8953c988c35f0414c00324bdc314bc43032e82a35ec292d4c1d2028121c1c110f34084c6a284a01b44c65a84c612049e5184328b84bc0484c5c3032e4284c5a9c4c55aa4c51a54c4d194c49184c451646ad103f60b94410ad4324ac4c40a13ee4953c948c4bfc3e4bd83d4bbc3c3af0354c3c264c38242d481d2930192024121c18110f30084c35a848e5184320ac4c30484bf83c4c2db04c29a848e118431cac4c203c4c262c48dd9c4319304c20c43aecb82d38a02798404c1c344c181c4c169c4c11aa4c0da94c09a84c05a54c019d4bfd9449e11a49011948d91848011646a9104bf8b9440cad4314ac4130a13ed8953c908c4bf4354bf02a4bec294be8124be4114be0084bde214bda1848fd9d46a594412d253c8d1035e8ae2d58a22540963afc404bd4364bd0344bcc1e4bc81c4bc59d4bc1954bbd9449f51b48f91948111746c91146a11041c0a34128a13ef4973c888c2768354bb82b4bb42a4bb0294bac134ba8124ba4114ba008 16 6 10 14 0 5 (i - 640) (compactToken t) else dagLookupLinks 0xbf0af81bc0ae82b80adc1b40ec82ae12b80a03a8009f067c09d0a6c29a06680980a582930e4c0920644190063c18d0a3408c062c1880e182830e0037b15e42760dc066e09a066609902610d7055a09584540948250093434130f443c04d083010a4727088461a1c38c09142010410004 0x51a910519c1e51a43451a93051a02851a49551a08c519da851251851988c5191a851852c5168b4518e205195145191985181205164a851543051919a518d9451812251791a517515516d105164aa515ca251588c51483551543251502a51400e50c40851892051861c5181a8517e1c51793051762051719c516d30516a1c5165a851621c515d30514c28513c0c5159305149a85155a8515130514c285149a8513828514510514096513428513c94513034514530512c2851201c5141a8513ca0512834513926513524513095512c8c51281251249551208c510d30511d2450dc4051192651152450f49550ec8c50dc3650c8125111a4510d9851099a51059850fc9d50e88c50d03450c41251009550e48c50fda850f8a050f61c50f12050d84050ee1c50e8b850e4a850d44050cc1050e1a450dd9850dd9a50d0ac50d81150d40850d0ac50cc0850ca1c50c53050ba1c50c0285080b85058a850bca050ba1850a12250b51950951050b0a250489650409550348c5024354ffc1e4fd8114fa00850aca250a8a04fd4114f9c0850a5a450a19a5078ad5064ac509c9550308c5020314fd0114f980850999a5060ac4fcc114f940850959a507525505d24502d105090aa4fc81d4f8c08508da450792050892150852050811550649c501c254f8808507d9a507922507510504c964ff01e4fdc114f8408507117506d1650691550649e506095505c8c501c2750101b5000134fec124fa8094f800850599a5054ac500c255050114f7c08504cb850499a5045104fb81d4f740850419a503d225039104f7008 14 6 10 14 0 4 (i - 704) (compactToken t))))) else (if i < 1152 then (if i < 960 then (if i < 832 then dagLookupLinks 0xec339c5e607941e113783d917640d60f406c62b102c012ec5b616b88a6228069f0674299125838e22245860dd1264418825a2158452112c74a0524147091814504fc63f00f423c04e823808dc13700cc42f10b81281890423048421c146c119085c21214480110418b06001410014000 0x53e52253e11953dd1053d8ad53d4ac53d09e53cc9653c89553c48c53b01e53ac11539c0853c08c53bc1d53b81c53b41153b00853ac8c53a9a850e19a53a4ac53a011539c08523d245384a052281c5178a153909553809453708c5150125378a0536c4053981c53961c53913053749453684051b41c514c10538d995389945384ad5380ac537ca253788c53643452d42a52241251b0105374a05360405370b851c8a0535c4051ac10536c8c53681d53641c536011535c08533c8c53283153041d529c115260085355255351245339105358aa53002952d02852981d525c08535594534ca253408c52fc1d52cc1c52a41152800d52580853511053181f52f81152c81052700952540852c428534cb852b41c53499452f01152b010524c0853452c5340b852ac28533d9a5339945334a95330a252ec1d52a81c532c11524808532a1c52e8a0528c9453242853201c531e1c5318b852d41c53159a531199530d9853099453052253011052fcad52f8ac52f4a252f09652ec8c52e83252d41e52a012528811528410527c0e52680852e51752e11552dd1152d91052d49752d08c52cc2952c82852c42752c01f52bc1e52b81b52b41352b01252ac0952a80852a4b852a028529d9a52999452949d52908c528c3252881d52841c526408528130527ca05278345274285270b8526ca852681c526410526122525d10525835525434525026524c1e5248085245305241a852349552308c523d3052459852459a524194523d1a5238a2522c8c52282a5238b8522428523530523130522cb85228b85224285220345219255209105200a951e08c52159d520594521d2251d88c52199852199a52159452111a51eca251d48c51bc2a51e48d51d08c51481350d008521130520d9451c88c52099a52059451e8a251c48c51b82a51fca852021c51fd3051fa1c51b42851f59951f19451ecad51e88c51b01c51e53051e12251dd1951d91051d4ad51d0ac51cc9e51c89651c48c51c03551ac1e50cc0851c08c51bcad51b88c51b41d51b01c51ac08 14 6 10 14 0 5 (i - 768) (compactToken t) else (if i < 896 then dagLookupLinks 0x85870a0610141c18285030a040be0a7a86ec25c64b7c46c8ccb397682e425b84b3114c6a9024f0c971d281a20c42868110fe11f813d867710ea11c0536866d00d4199c3310a5f0cb6215852a824b289210f4c1d0639046c18d02198232045a28a831404241048008430f0619142c18484068a0c040450002 0x55cd3055c8a055c41055c13055bc2855b81055ad205598b855b4a055813055b09455a03c55ad9d5594ad557cac55549e55a89555088c54703553e43251e0114f98085578b854e4a855509c5590ad5574ac55509e55309555048c546c3553e03251dc114f9008558d25557124554d1655011055a4aa54683553dc3251d81d4f8c08559520556ca855a03c53d830559d21559915557c9c54542553d4244f8808559522559119558d105564a255489e552c9655189555108c52303553d83252581e522c1151a80d4f8408558994558517558111557c9e55789755749555708c51d02954542753d42654e81f54e01b53701352541250e8094f8008556d305568a05564b855609c554930556124555cb85558a0555522555119554d105548ad5544ac554096553c9555388c54643553d03252501e5534114f7808553118552cb855299455251554603553cc3251c8294f740855219a551d945518ad550c8c545c3553c8324f700855152c5510b8550ca055092255051955011054fca954f89e54f49654f09154583553c43252481e54ec114f6c0854e8b854e4a854dc2454e13054dcac54d84054d41c54d1a454bd9854b59854ae1c54c91854cca054919854c8b45480a8545030547120544c3054c51954b51054aca954909554708c54b194548ca154688c54c1945488a154608c54bd9a54b994545c8c54b59a54b1945494a254588c536c2a54ae1c54811854a8a054a61c548924547c9453682854a199549d945498a254948c53641c52353054919a548d9454891a5485105480aa547ca254748c53602a54781a50d80851e530547494547122546d195469105230ad51d0ac54649e546096545c9554588c535c1e51c01150d40854551051549654441e5450b8545530544cb854481c545095544c8c54488c5445a85441195431105428a954089553e48c542d945404a153dc8c540c9553d88c53ec8d53d48c53a81353a408543d945400a153cc8c54399a54359453c88c54319a542d945410a253c48c53c02a542a1c53f9185424a054221c54012453f49453bc28541d995419945414a254108c53b81c540d3054099a54059454011a53fd1053f8aa53f4a253e88c53b42a53f01a53a00853ed3053e894 15 6 10 14 0 5 (i - 832) (compactToken t) else dagLookupLinks 0xef13b03eb07a03e60b941de1f780d137440d103440d1033c2cc0f2c1c90b183c40ae8ab222bc3ab12a03a02278291363c28d0a00d7e09ccb7301c42672990362098415b196425511540520d38448191824210fc33c0cdc5340c98e25048c21c1c6821a0060217045030e183020c0000c 0x575e1c5759a45754b852d41c5751a45745305730b45741a857521c57493054cd18574e1c57393057353057459854cd2c57492054c8b4572ca856d83c540c3057459a574194573d2257391a573510572caa5724a255ec8c523435540c3252a42a57201a4fdc0857321c572d30572a1c5724b852a02857213053f09555e88c571c3457181c57141054c8b456d83c570d2156ed1056ccaa56d4a956c8a855e08c54903554083256901a4fd00856e99457112256c4aa55d88c548c35540432568c264fc80857092056c0a856d83c570e1c5709a854c89053f01857061c57003056881856fd9956f99456bcaa55d48c54883554003256f4264fb80856f02856841856ed9a56e99456e51a51251056b8aa5698a256e09654f88c54843553fc3252902a56dc1e4fb40856d0a856d83c56d61c56d13056cd9a56c99856c59456c12556bd1a56b91056b4a256b08c54803553f832528c2a56801a4fb00856ae1c52882856a99a56a59956a198569d9456988c547c3553f43253741d52841c567c0e4fac085478b856943456919a568d9456891a5685105680aa567ca255d08c56782a567429567008566da85658ac564c10566a20564810566d98566d9a56699456651a55cd10565ca252802a566118564410566530566118527c28564010565d3052783452742856599a56559455c88c56502a564d9a56499456451a5640a255c48c52782a56393055e494562d30561d205608b455e09456293055f8a055dc945625a856199855d8a0563da4563998562d205604a853ec3056212455ec9455cc9056361856319a562d225629195625105604aa55f49651e43553ec3255c02952701e51581151440d4fa80856213055813055b094561d9a56199456151a55f0a251249554e48c526c2a56119855d4ac560d2055389455a03c5609a456053056009455fda455f92455f4b855f0a855d4a052681c55ecb855e81855e59a55e12255dd1955d91054e49e55d49654f88c54743553e83252641e55d00e4fa408 14 6 10 14 0 4 (i - 896) (compactToken t))) else (if i < 1024 then dagLookupLinks 0x88030f061e043038487070a0233fc27c0ef801ea1bcc27884f101d2438096f82da15b20b601698ad3019c2b3026582c9098c1ae0e5b04b4095e2ab425584a9094e128464f069c09321a28f430884090021f04369e6a0cca297872e045a08ae19503280842387830c0c13922118400870408180d0c141800a 0x58ba1c58b41058a9a4589d3058b12458a61c5899a858ad2058aa1c58953058a61858a19958951a5778ae55148c534436589d98589520589d9a5899945895225774a2588c9155108c53402a58919a587d94550c8c588da85124a05888345884105879215854a9586c9555088c54b43554303258641d503008587599588122587d165868a155008c54b035542c32586029502c08587a1c5876185871215768ae54fc8c53343654f48c54f08c586d9a58699457e4a255388c532c2a58659a5861945760a254ec8c53982a54d1a45850a8584ca856d89555a08c56cd18583ca054283c585d9d58559457311a56d51956c9185609105848a25844a15838a058208c52002951681d58141150200856c5245834ac572d18573ca0560510581c8c51641d581011501c0856bd245830ac585a1c58513058561c584d3056d1185828a0585119584d1058409558188c51fc1d50180858312456b494532428584a1c573d3058461c58413054c918583d9a583998583594573d2558311a582d105828ad57e0a251249556008c54a83554243253202a58241a5014085821a4581d305818b856b09458161c5811a8580d2456a89454203c53142857f13058092456a49453102858052658012557fd2457ed1957e91057289656ac9556a09455fc8c57f835539429530c2851f81d51601150040857f5a8569ca053083454a61c57392457249456649052fc2857f59455f48c51782953901d52f81c515c1150000857f1a452f41c57eda456609057ea1c57e49452ec2856bd2457e09452e8285794ac57dca0541c3c52e41c57ca185790ae57a4ad578cac57d8a257d4a157d0a057708c57583557cc29538c1d52e01c51f4114ff80857ca1c57b13057892455f8a057c49052dc2857b52557ad24576d1057c0ad57bca157b891549c3554183253882952d82851f01d4ff40854a19957b59457a0a257809e57748c53841d52cc1c5238114ff00857b11157ad1057541f53801152c8104fec0852c42857aa1c57a5a457a0b852c01c579d99579994579522579121578d20578910549835541432578426537c1152bc104fe80857813052b828577c1057792c5774b852ac28577199576d945768a95764a254943554103253781d52a81c5760114fe408 15 6 10 14 0 4 (i - 960) (compactToken t) else (if i < 1088 then dagLookupLinks 0xc71f142c20ef45bc06bcdad0aa449d327019a0a506930644285320837f0df427911d837409c827009b826c0998665059016401786532d38546210063e08e843610d023400c823200bc32d08b012b04a812a00906240088222008801b1c6811904640160c54114042c90b001070304003 0x5a21195a1d1059f09559cc8c5a183159741950240859ed185a14a059f92459e8945994285a11945a0ca25a088c59700d4ffc085a04245a019a59fd9459f91a59f51059f0ad59ecaa59e8a259c88c56d83259902a59e41a59e0194fd80859dcac59d81059d61c59d12059ccb859c89459c59959c12259bd1959b91059b49e59b09659ac9559a88c55a032598c1e596c0d4fa00859a42859a120596818535994599c9e59988c59941d599011598c0859889c59843459801c597d9a59799459752559711a596d105968a259388c59642a596029595c1e59581d59540859512c594d1459480c594894594434594028593d2459381859344059303459242859201c54d840592c2859281c59349554d88c593095592c8c59249559288c5925185920a0591c9559188c58dd19588910571c9555bc8c52201d50c00858dd9c5718a058d91958851057149555b88c59141950e00858c19d54d19a59119458c125590d2258b110585ca955a88c54c435544032509c085881945710a155a48c521c2950900858c119589d1054aca9574495566c9155948c52441d5078085899945740a156689d558c8c524029507408563511558910562c8d557c8c51901350640856248d55708c518c13505c08590d9c54d124590495556c8c54d19a59099455688c5905305125185901a858fda859019858fd945738a158f89d552c8c523c29504c0858f9a858f41055291058f0a158ec9654c035543c3258e81150440858e61c58e01058d21c58dc3458d81058d59858d62058d21858cd9458c5255891105858a955208c54bc35543832503c0858bd9d587d94551d1058c8aa54b83554343250380858c59858c19a58bd9455188c 14 6 10 14 0 4 (i - 1024) (compactToken t) else dagLookupLinks 0xaa069c3a702981a30e7c49d0a6c2980e543930a3468b0a1468309f467b09e817a01e417805dc17119c016e09ac36b01a0366098c3600d8005e09741561d54151114014a1920248011c145090834008f823c08ec1380cd433404cc13204b062b04a42221c7451b0868114183080b0400b 0x5ba0a05b9c905b98285b941c5b91a85b8e1c5b89305b841c5b821c5b68345b64285b48105b7c345b44105b78345b40105b74285b581c5b3c105b70345b50285b4c105b6c285b541c5b69195b7d105b78955b748c5b701d5b6c085b699c5b65245b61195b5d105124955b588c5b501d5b54085b50a05b4c285b49195b45105b40955b3c8c5b381d5b34085b303459141c5b309c5b009c5afca85b08a05b0d105ae8965ae492510c8c5ab01e5aa0085b2ca85b2a1c5ad8405b249c5ad4405b20285b159c5b1d245b181c5af8905ac4285b152c5b109c5ad0405b0d305af4905acc405b09305b049c5ac8b85b019a5afd945af91a5af5105ac0a25af02a5aec1e5ae9a85ae5a85aac945ae0345adc285abc285ad9195ad5105ad0955acc8c5ac81950dc085ac4a05ac0185abc405ab8345ab41c5ab1a859512c5aac0c5aa8345aa4285aa1305a9d205a9a1c5a74345a88345a8d9c5a95245a901c5a8d2c5a84345a6c1c5a80285a7c345a78285a75195a89105a84955a808c5a7c195a78085a759c5a71145a6ca05a65215a69195a39105a009559c08c597c1950a0085a359459fca159b88c5978255094085a661c5a61245a5e1c5a59995a559459f8a159b08c5a50255048085a4d9a5a49995a45985a41945a3d105a20ad59ac8c5040085a3d245a399a5a35945a311a5a2d155a1cad5a08a25a289559a88c59982a5a2419503408 14 6 10 14 0 4 (i - 1088) (compactToken t)))) else (if i < 1344 then (if i < 1216 then dagLookupLinks 0xa10e8019d0e6838f2e3428c063008a0a24189021c27e25f027619d80730dc817105bc26e05ac36a05a0268019c1660598064098045d0d6c259095c255094c251093834a111844210f453910d833408c432e0cac32908983230c8c01d186c21b006811a00506110c44011000ce0108001 0x5ce5a85ce0345cdc1c5cd9a85cd5a85cd0345ccc285cc9305cc5205cc01c5a799a5cbd195091105cb8ad5cb4ac5cb09e5c54955cac8c5ca8355ca4115ca00858d21c5a741058dd9c58dd9c5c9d245c992c5c8a1c5c8d3054d19a5c959958c9945c91255c81105c7cad5c648c5c5c325c54085c919c5c85245c8d195895105c74915c608c5b081d5c50085c8a1c58dd9c5c85305c81245c7d9c5c69185c78a05c58285c75a85c70ac5c6c105c68b45c65185c60b85c5d9c5c58285c55185c50b85c4c405c48345bb41c5c3c10555c405c44285c38105c4c95555c8c5c48955c448c5125185bb4a05bb4955c408c5c3c955c388c5580405c281c5c348c5544345c0c125c30405c08285c241c5c04105c348c5054345c20125c101055808d55448c5c30135054085c2d105c288c5c081d5c24115c20085c1c8d5c188c5c14135c10085c0d105c08965c041e5bfc345a70105c00b45bf8345a6c105c01245bf4405a90105bfd145bf8a05bf43c5bf12c5bcca054ad2c5bdd145bc8a05beda45bd9205bc4ac5be9215639105bac8c5ae81d5b90115b88085be5205bbcac5be1145bdd9a5bd9945bd11a5ba9105bd4a25b9c2a5bbd245bd0905b98285bcd9d5bc99a5bc5945bc1215bbd1a5bb91054c8aa5bb49255e48c5ba4355ba0325b942a5bb01a5b84085bad305ba8905ba4a0 14 6 10 14 0 4 (i - 1152) (compactToken t) else (if i < 1280 then dagLookupLinks 0xcd0f283c80b182c507083c00afc1be06ec3af32b81ac0aa82a80a9439f1a7429c06643970a542930a4818c1a1c5850a0c28109f837b0de03750dd016f15b816d05b01690d9446309803600178256214064f053814b0d04a3a1ce023410c82272c9031f1450b13043460c041860504005 0x5e64ac5cd4345e60105e65a85cd0345aa8105ccc345aa4105e61a85cd0345e5da85e5a1c5cc8285aa0105cc4345a9c1050ba1c5cc0285e292c5e55245df43c5e519d5e3d945e4d265e251a5e21195e19105e0ca25e08955dfc8c5db0295b8c1250e0085e4a1c5e461c50c0285e421c5dc8285e3e1c5e392c5e361c5cb8285c501c5e31995e2d985df88c53a4285cb41c5b88125e2a1c5cb0285e261c5e221c5e1da45c54285e1a1c5cac285e161c5ca8285e01185e10a05e0e1c5e0a1c5e05205e00b453a0345ca4285b84105dfe1c5df8b8539c345ca01c5c340c50ba1c5d14285df61c5df0285dae1c58dd9c5ded185998345dd8285d861c5de8945994285de8a05990345dd4285de524598c285dd01c5dcc1c5de1945ddca25dd88c5dd4115dd0085dcc285dc9245a88105dbd9c5dc5245dc01c5dbd2c5db8b45bf81c5a84105db4b45a80105db9195db5105bf41e5db21c5d14345c91195da5105d7c955d5c915d388c5cf41d5ce4195cb8085d4c8d5d348c5cd8135cd40f5cc8095cb40858dd245dae1c5da9a45da5305c81245881945da1215d9d155d8cad5d98955d2c8c5d24325d042a5d941d5cac085d91985c7d195d8d105d6c955d448c5cec1d5ca8085d69185d88a05d861c5d81205d64945d00285d7d305d78245711945d75255d71105d6cad5d68aa5d64a25d408c5d20325cfc2a5d601a5ca4085d5da85d58ac5d54105d521c5d4d305d49205d44b85d40945d3d9955a5105d38ad5d34ac5d309e5c64955d2c8c5d1c325cf81e5ce8115ca0085d28285c5d195d25105d20955d1c8c5d181d5d14085d11205d0d945d089e5d048c5d001d5cfc115cf8085cf530521d945cf1105cecad5ce88c5cc008 14 6 10 14 0 4 (i - 1216) (compactToken t) else dagLookupLinks 0x8e0e284880a1438015f827e01f027a09e027609c456f09b816b0da426709942630988160097c15d09683580958252114024e0920647051034010f823b0ce42360cc842d149091f147421b086421900601170458116005411404500130448111043c20d082c209081c205080440004000 0x5ef1185d503459d4105ef61c581c345d4c285bac1c5d483459d0105818345d442859cc105ef21c5ec4b456b0345d402859c8105d3c2859c41055bc2859c0105de42859bc105eed2c59b8105d38285c601c5ee9995df88c5ee02a5d341c5b0c125d302859b41059b0105ee61c5c643459ac105d2c2859a8105ee0b854e4a85edc285ed81058d21c5ad8105ad4105ba41c5ad0105acc105d283459a4105ed61c5c5c3458d8105d24345884105ecd9c5ed1245ecd2c5d20345ba01c5714105d1c2855b8105d183459a4105ec9945ec5105db8355c001d5ec01156d8085ec5185db4295ebc1155a0085ec1195ebd1050b88c5a901e5e74945ac4105eb92c5e9cac5de0345e94945ddc1c5e90a05998345dd8285ea9245e89185eb4ac5eb0a05eae1c5ea8b45e84945994285b98105ea5995ea1945e9d105e98a25e94965e908c5e8c2a5e7c1e5c58125e88b45e84a05990345dd4285b9410598c285dd01c5e80a85e7c1c5cf4345b08285220345e79a45e70285cf0345cec345e74a05ce8285abc105e74a05dcc285e71305e6c9c5ce4345e68105ce0345ab8105cdc345ab4105e69a85ce0345cd8345ae8285b901c5ab010595010 14 6 10 14 0 4 (i - 1280) (compactToken t))) else (if i < 1408 then dagLookupLinks 0xaa06a80aa029c3a50a64c960e502930644290063c18c0e3008a0a202860a102820a0027e09ec3780dd827409c046e09b026c01b00690da015c316c1580d504510d3834c09204460908442010414004f823d04e443510d013304c032b14a4224145cd13103c40d0828308081430308003 0x5a54105ed4b458dc345a4c105c94405a48105f96185f81945ee5105e1c8c5c94365f90355c882a5b801a5b28125a98115a441054d0085f8d2c58cc1c5a40105c90345c84285c95a45f881c5f84105da8405da4345f821c5c80345a3c105888345a38105f7da45a34105da0405f74305dec285a30105f78285a2c105d98345a28105d94345b20105f75a45f70345f6c1058d21c5c7c345a20105d8c345a1c105f319c5f69245f6a1c5ed0b45d88345a14105f2da85f65305f29a85f61305f61a85f21185eb4ac5c78285f66185f619e5f5d945f4d265eb0ae5f589e5e108c5dc4355f542a5b1c125a941154cc085b18105f1d245dc0405a90105f51a85f19185eacac5d84345f29a85f4d185ea8ac5f45305f49245ea4a05ea0ac5a10105f45a45e98945f3c285a0c105e90a05a081054a21c5f40a85f3ca05e8c1c5d7c345c68285d78345f38105bcc1c5f312c571c345bc81c5a00105f35a45f2d2c5bc41c59fc105d74345bc01c5f292c5bbc1c59f8105f252c5ec8b45d70345bb81c59f4105d6c3459f0105f321c5eccb45d683457181c59ec105f2e185f299e5f25945f21265e88ae5f149e5e008c5dbc355f0c2a5f1c1d5b14125a8c1154c8085f1a1c5e84a05de82859e8105f152c5d60345bb01c5f10105f0cb45f08245f04345bb41c5f00105d5c345ef81c5efe1c5d583459dc105d543459d8105ef9a85d58ac59d810 14 6 10 14 0 4 (i - 1344) (compactToken t) else (if i < 1472 then dagLookupLinks 0xe70b60fd41320cc60b0c3b636c84ab1ea03a50e5ce911a08f8009fc17d09ec27909d83730db076a098c761098405f097035b055c4540d44350053824c091c546051024208f843d04ec2380cd823600c453004c002a18a4125108c21e147411b0860316084450a1c184030c0420100001 0x61a1a4619ca061999d619594619125618d2261891a618519618110617caa61789159c48c61743161382a61141960e40d6040086171a4616cb46168a0611024616618616122615d106158a161549161508c614c3261482961441e61401d613c1c6138086134a86130a0612d2461284061241c612218611d946119266115106110ae60a89160808c610c3661083561041e61001d60fc1c60f80860f52460d0a060f04060ec1860e91960e51060d096607c8c60e0355a901e60dc0860d99860d4ac60d01860cd2460c84060c43460c21860bd9e60b99d60b59460b11560ad1060a89d60788c60a43660a035609c2a609829609428609008608da86088b86084a0608024607c1860780c5a921860759d607194606d2660691a606519606110605c9160588c60543660502a604c1e60481d60441c604008602040601c34603840603ca0603440603034601028602c40600c1c5e1440602834600828603d2460244060043460219d603994603519603110602c9d60288c60241e602220601da860199d6015945ec119601110600c9d60088c60041e5ff4405fcc285ff0345fc4286000a05fc0345fbc285fd8286000b85ff8945fec405fa4346001245fd4345fa01c5ff8a05fe8405fb8285fe4345ffc405fe0345ff9245fdc405ff5945ff1105fec1d5fe8115930085ff1185fe411592c085fed245fdc105fe9195fe5105fe08c5fdc1e5fc5185fd8295928085fc1195fd9105fd41e5fa5245fd4405fd1945fc5105fc0355fa41d5924085fc9185fcd945fc9105fbc355f1c1d5fb8115920085fc5185fc19c5fbd245dc0285fa01c5fb9245a90285fb5945fb1105fac355fa41d591c085fb1185fa8295918085fad195fa9105fa01e5fa5245fa04058d21c5f9da458dc345c9c285a68105f7e185f35255eed105e78ad5e388c5c98365bec1e5f9e2058d1a85f98285a641058d21c58dc345a60105dac345a5c105a5810 14 6 10 14 0 4 (i - 1408) (compactToken t) else dagLookupLinks 0xa7054b0e940d241a0133d0e7614e819b09301a58249c5908d1f0a3c0c7028b8b150a1e341897f8efd09f613e817c04f705dc4bac37484e511c61350f6886ce0d98132c16484c5118222fc25e84af395a12a83520c9a292c2228c40927e0ce269b8335866614b07154322a0420c6e58d4212a0173806a0003 0x6444a0641c4064419c641834640818642434643e20643a18643594643110642c9564288c642436642025641c1964180862fca0640440637c28640ca064003463f0286408a05e344063fc3463ec1c64159d641194640d1064088c63f81e63e81c64051964011063fc8c62f81e5ec19c637d2463f8345a902862181c637d1963f51063f0a163ec8c63e82862181e62f0a063cc2863d91063e51463b42863e59c63e13062ecac63c43463c81c63dc4063ac2863d91062e89663d4365e2c3463c01e63a81c63d19463cd1063c89d63b49563c49163c08c61f82a61f81e61c41c63bd1163b91063b49763b09363ac8d63a88c61c41e639da463893063a5a463853063044063a198633440633040639e1863919e6369946399266364ae634c8c63403563942a5a7008637918632c3462f4246385a8639114638ca863284063002862fc24632440603c18638a1863859e638194637d166379106360ae63749e63709d63488c634436633c3563203461cc2a636c265a6c08636914631c3462f0246365146360a0631834635ca06314406354906358b86310406355186350ac630c4062ec30634d146348a063083462e8246344a0631834634198633d24633a1863059d633594633115632d106328a26324a16320a0631c8c631836631425631019630c0d6308086306206300a062fd2462f84062181c62f59462f11062ec9162e88c61f81e61c41c62b6186289216269106230ae6204ad61e4ac61948c61203160c00d60700862e52c622cb86248ac6224a062e21862dd2262d92162d52062611062d0ae6200ad61dcac61888c62cc3160bc0d60680862ca1862bd9462c522625d1062c0ae6220a261848c60b80d60640862bda862b8a8621ca062b61862b19e62ad9962a9156259106244ae62a4a162a09e61808c615c36629c2560b40d6060086299a461d0a061583462911461cca062943062919c621524628cb862189461a410628a18626d946241266179106284ae6280ad61f896627c9561c49462788c61543660b019627412605c086271a8626d1461c0a05a921862699462652662611a625d196259106254ae623ca262109661f49561bc9459c48c61502a611c1960ac0d6058086201a861f0a0614834625218624d26622d2561dd24624919624510624091623c8c62383161181960500861ac9c623430623218622d9e622994622526622125621d1062189d61cc9562149162108c614436620c2662082561301d612c19604c0862061862019e61fd9461f91561f51061f0ae619c8c61403661ec2661e82560e81960d41160cc0d60480861e59461e11b61dd1a61d91161d51061d0a361cc9761c89361c49161c08d61bc8c61682b613c2a61b81b61b41a61b01960d41360f40f60840960440861ad2461a8b861a410 15 6 10 14 0 5 (i - 1472) (compactToken t)))))) else (if i < 2304 then (if i < 1920 then (if i < 1728 then (if i < 1600 then dagLookupLinks 0xfe0bf02f423b86ed0778fdb0f642d123287c906f8bba12dc3b40ebc5ad0a78f9c0a6048a3a1c383120818009fc17c0de827905e01711dc406f0994a630980353354034d0d0ca4108e873904d442a2ca02231484217285c0170058110183820e003410b082c00a041c3040c0c10204002 0x6615a866209c65f530661124661d2665fd1965d910659c95656c8c65282960741250b408660d9e65d5946598a165648c607012509408660920661a1866159465f525661119660d106594ad65c0a165ac9665608c65442a65482965402864741d606c1250b0086609a866052466001c65fda865f83065f59e65f194658ca165588c65ec2665e82460681250480865e59465dd1065548c64402965e02660641250400865dd2465d99d65d59465d12665cd1a65c91565a4a265c49565508c64702960601250340865953065c12465bca860541065bd3065b8a065b410658d2465849460501065b19465acae65a8a265a48c4ffc0865a1a4604c105ec218659d9d659994659526659121658d1a6589106584a265748c653c36646c296048126348116044104fd8086580ac657c106579206574946570306040105ebe18656d256569196565106560ae655c9e65589665549565508c653836654c2664681d63d80d4fa0085e292c6549246464286544a26540a0653c11653808643e2065359c64c0ac65311865312464bcac63441c652da864b8a064a5246529a865261865092564dd1064aca964788c64383663381e645da8643028652618652199651d1964d51064c0ae65189d64708c65142663341e5a88086511a4650118650ca8642c2863281c650a1865059465012664e11064bcae64fc9e64f89d646c8c64f42a63241e633c1d63201c5a840864f13064ec9464e81c64e5a464e118631c1c64dd9464d92264511964d51064b8a264a89164688c64d03264281e5a800864cda464a49c64ca1864c52264c11064bc9564b88c64241e63181264b5206448b864b0a0641c3464201064ae1864a99464a526647d1064a0ad649ca26498a164948c63142a6490125a7c08648d986488906489186358b86484ac630c286310106481a8647c9c647994647526644119647110646c9564688c64643664181e6308125a7808641424646218645d9464511064408c63041e5a7408643440641024643e20645da86430406459306454a8642c4063001c64519c642834640c18642434644d206448b8642040 14 6 10 14 0 4 (i - 1536) (compactToken t) else (if i < 1664 then dagLookupLinks 0x81970109e673a4a7012dd0db41b5c36a84d20da0133826214c2098012fc15d88ba057012dc15b02b30d5c2aa845308a40940227434c88960d261a38545868a04f481d453888623cb83160423a245088220f831e043a087208b0d148629005008982120422083e187420d0619042c18541039c05080220001 0x680a1868059e68019467fd2666411067f4a267c4a064a03567f83261082a59600867f4b861002867f21867ed9e67e99467e52667e11067dcae66b09d674491663c8c649c3561041e635c1d60fc1c595c0867da1867d59e67d19467cd2666391067c8ae67c4ac64983567b01159580867c19467bd1a67b910669ca967b4a265d08c64942960f81e59540864a13067b0ac6490406791a467ad9867389067a9a467349067a43c67a1a4673090679d986798a8672c9067961c67289c67961c67249c67921867859e677194678d2667791a676cae66308c648c3560d82a594c086720906788406785146780b4677ca86779986774a867409060d41c677114676d146768b46764a8673d1467391866d4b860c02867351866d0b8671cac67603c60bc2867311866ecb866e8ac60b828675d9c672d186708b860b428674d2466c4a06741186704b860cc2860e810675918644ca06754286751a46700ac66bca060e410674d2466fcac66b8a067491866f8b866e494673d9c67452466f4b866b09460a83467412466f0b860d010673d20673a1867359e67319d672d946729216725156721106718ae6714ad66e0a266dca166ac8c64883563e42566a81259480866d1a8671d9c66fcac67189460a41c67151866d8ac60a02866a410671218670d9e66ed9d67099467051967011066fcae66f89e66f49d66f096662c8c63583563e02560c81e59440866ee2066e9a8644d2066e4a866e094609c1c66dd1866d8b860982866a01066d61866d19e66cd9d66c99466c5265ec11966c11666bd1066b8ae66b49e66b09d66288c64843560c41e63501d60941c59400866ac9460901c66a91860eca066a44066a0346695a86670ac66589c669a206654a86620b466243466489c669e1866959d669994667d2566811a6675106648aa666ca26634965e4c8c648029608c1e593c086696206690a8668c3066189c667da860881c66892466841c668130665090667da866789c60841c667530664c906671a8666d3066692066649c6649a86660ac665c946614b866599d66559466511a664d105e4cae6648ad6644a26640a1663c9666389565d08c647c2960801e5938086635a8663114662cac6628a060781c607c10662524 15 6 10 14 0 5 (i - 1600) (compactToken t) else dagLookupLinks 0x8282fa2df013d047982f109cc5b9027200de19ba0b6c26b88d3119e233426506c125800afc15b12b6015c42b02538a9a352e1a2cc44068410fa39f013d827a04f011dc13a847404e801c04311c6008be097812e825a0cb0115822a825308a601442241244107450cc7170a2620461864a0c800f28142800a 0x69d52469d19d69cd9469c92269c51a69c11568c8a269bc9165508c69903264d42959a80869ad2c69b4a869b9a469b53069b09c617c0c69ad2c64d0ac69a83469a59d69a194699d2269991a69951969911068c4a2683891654c8c698c2959cc0869899c6834a869851969651066688c64cc3561701e59a00868809c6981a4697c9c6975306979246768a0616c2869761c696d1868309c674c906971a4696d2469689c61681c696520682c90694da4667124696118693d94695d256959196920ad6904a168d48c64c8356164125358086954b4695094694e186949106918a169449669409568cc8c64c429616012599c08693e186939226914a169349568c88c64c029615c1259980869312c692ca8692d3069112466fcac6928a0614c1c69261866fd99692194691d2669191669151069109e69089668f49568f09468dc8c614812599408690da46908ac61441069061869012268fd2168f91068f4a168f0a068d88c64bc29614012636011613c1059900868ecb868e8ac68e41068e12c68dca068d89461381068d59468d0aa68cc9e68c88c68c43264b81d598c0868b12c68c12c66159c68ad1468bc3c68a920669d9868a51468b9a468b530688d246764a061342868b21868ad9e68a99d68a59468a126689d2566c1196899106884ae68949666648c64b43568901e598808688d9861301c6889a468849c6864a06881246860a068243c685cb8687cac6870b8612c28686cac68819c685494685d30687d24687a18687526687119686d1066608c64483568683261281e5984085ec19c66e49c67489061241c68661868619e685d266859106854ae685092665c8c64b035644429598008683d9466551067f0a267d8a167c08c61202a59780868312467ecb86818ac67e4a0611828684e186651106848ae67d4ad6828a16814a067bc8c59700867e0a068443c61142868419d683d94682d1a664d106810a26800a167b88c68383264a829596c08683618683119682d1067fca167dc9667cc9567b48c64a42961101e59680867d5a868299c67fd2467c8a068243c682218681d2667ed2568191968151868111066448c680c32610c1e596408 15 6 10 14 0 4 (i - 1664) (compactToken t))) else (if i < 1792 then dagLookupLinks 0x958b290a4e149429185210a400c7438d85190a2e1458189090145f04bd047514e70db07b5826692cb09787ab4f540aa41144127844d8699092e12407470484290411dcb3a06710ce009b4331165e10b8116042a085304a21110d208641008008fc11e06351c6610bc4139021183e1074208980f080e40007 0x6b7a186b75266b709165a48c5a08086b6d2c6b68a86b69306b64a06b612c6b5d246b4cb462301c6b58b4622c1c62281c6b489c6b543c62241c6b44a862201c6b409c621c1c6908ac6b3c9c620c1c677d186b50b8688cac6208286b4e186b499e6b459d6b41946b3d266b39196a59106b34ae6b30ad66b4a16850956b2c8c650c3564542962341e638c1d5a04086b0e186a51106aecaa6ad0a965988c62041e63881d61e41c59fc086b28b46ae89c6b243c61e01c6b22186a4d106b1caa6b18a9658c8c6b143262001e63841d61dc1c59f8086b10ac6ae49c61d81c6b0e186b099e5ec1946af5266b051a69c91068f8ae6b00a26afc9d65888c65043561fc1e63801d61d41c59f40868f4ac61f01c6afa186af510696ca168f0a06ae0926acc9165848c65302959e8086af0b861b8286aee186ae99e6ae5946ae1266a49106adcae6ad8ad6ad48c64fc356ab82961ec1e63741d61b41c6abc1159e4086ad2186acd9e6a459469692667751a6679106ac8ae6ac4ad6778a26ac08c64f83561e82a63702961b02859e0086abca86ab89c64f4406ab42461cc1c6ab4ac636ca06ab040637c286a9c946a8c1c6aa99c6a98946aac3c6a881c6aa99c6a94946a841c61ac286a801c68ecb868e8ac6aa6186a41106aa0ae65808c64f03561a81e59dc08644d1467589c6a9e186a999e6a95266a3d1068ecae6894916a908c64ec3561a41e59d80864f13064e8406a8e186a899e6a85266a81196a39106a7cad5a90966a788c68e436675419657c086a61246a551861981c6a761c6a512461941c61901c6a1d186a303c618c1c6a76186a719e6a5d265ec11969ad1068e0ae67509165788c64e43561a01e59d0086a6e1c6a4d306a683c61881c6a283061841c6a65a469fd186a243c61801c6a61a86a5d2c6a4d2468dca06a589c6a203c619c1c6a559d6a519469ad226a4d1a69c91068d8a26a48926a449165748c6a34356a2c3264e02959c8086a41246a3c946a381c6174286a35186a31a46a2d186a181c6a299d6a25946a2119617d1068449d65708c5a901e6a1d186a181c69ad2c6a0d20617c3c69a4306a0d2269f91969d11068409165688c69a432652c2959bc086a099a69cd94683c9d65648c69a03259b8086a1520617c3c6a15a86a11246a0d9d6a09946a051a6a011969fd1069b8a968d0a269b091655c8c699c3264d82959b40869f99c69f43c69f21869ed9969e8a965588c69e43269e03069982659b00869de1869d51065548c64503569d83269942659ac08 15 6 10 14 0 5 (i - 1728) (compactToken t) else (if i < 1856 then dagLookupLinks 0x8711032dfe23c8d7804ec11b68b5856320c1157e12f035c08b7056a12cc25902b0095e0ab815214a20934425c34a069209201220844007f24ee41d4236906a0cd0119c132846500c8097082d825a04a6394032800491c8630f4619943108600890c11041f0c3a106c20c06141022182c6050202200010000 0x6de6186de1946ddca96dd89e6dd48c6dd0366dcc266dc8086dc6186dc1996dbd946db9266db5106d789d6d3c916d148c6db0366dac2a6da81e6da5a46d6ca06da0346d9c186d9a186d959e6d919d6d8d946d89266d85196d81106d7ca26d789d6d6c966d108c6d74296d70086d6c186d380c6d69246d38946d64406d60346d5e186d599e6d559d6d51946d4d216d49196d45106d40a26d3c9d6d38966d0c8c6d34366d30356d2c346d282a6d24296d20086d1da86d18b86d14246d10186d0c0c6d09946d05266d01256cfd246cf91a6cf5196cf1106cecae6ce89d6ce4956ce08c6cdc366cd82a6cd41e6cd01d6ccc086cc9106cbc8c6cb4316cc4194fd4086cc21c6cbc946cb9996cb0314f9c086cb5196cb1105df48c6cac1e6ca92c6ca4346ca0286c9d245df43c6c981c6c94946c901c6c8ca06c881c6bfd9d6bdd946b55196aad1569f51068bca168249d65f88c6c841e6c801c6c483c6c7c1c69f1946c79256c751a6c709165f08c62e02a6c6c1e5a54086c68b46c443062d01c6c64946c403c6c601c6c5d2c6c3c306c58a06c383c69e9946691106c54a26c50a16c4c8c62cc2a6c380e5a50086c4a186c45256c412169e5106c3cad6c38a965ec8c6c341e6c301c6a691169e11067a497676093668c8d65e88c6c2c1e6c281c6bf43c6c241c6bd21869dd9465e48c62c82a6c201e6c1c1d6c181c5a40086c14b46c103c62c01c6c0c946c081c6c052c6c00a06bfc0c6bf8286bf6186bd99469d91065e08c6bf01e6bec1d6be81c6be4086be1a46bdc3c6bd21869d51065dc8c645c356bd83262bc1e5a3c085ec12462b8286bd41c6bd19a6bc92569cd106bbca965d48c62b41e5a340869c510669ca965cc8c65342962b01e5a300869c1106bc0a965c88c6bcc2962ac1e5a2c086bca186bad2669fd106934ae669c9d675c9165c48c651c3562a41e5a280862a0286bc41c6bc21c6bbe186b719e69bd94697d2667991a6619106bb8ae6bb4a266148c651835629c2a5a24086514b86bb0406af9246924b862501c691ca0624c1c6aa91462481c6bad186914ac62441c6781186974b86ba8ac6238286b91a86a61246ba5146b79946ba1256b9d15684c9d65b08c5a10086b98b46b96186b91946b8caa6b88a965a88c6b84326b5c295a0c086b80946b7c1c 15 6 10 14 0 5 (i - 1792) (compactToken t) else dagLookupLinks 0xa903500a9c15149a2033f167a14f019c873122620488f8e0d0f361c0c2068208ff15f42bd84788ae921ce1370b6c86cb39901af0c5d04b9057202d445a02af155e02ac45484a8054c129805204a2093e1a60746188810fa59cca3494660cb46168027184b0c7a70e83159e2b0046405cc0b02073c0818004 0x706d3070693070649c5ac8b8703040706194705d1a7059107038ae6d149651183651143470542a70501e704da87049a86d0c947044347040286d1010703d247038187031a8700930702d246f703470299e70259d70199c6ffd946fbca16f9c8c6f6c366d0812703618703194700925702d197029106fb8ad6ff8a16ff49d6fd4966f988c6f48356f682a6f78296d041250ac08702594700d1a6fd0a26fc0956f948c6d0012702195701d1b7019107014a36ff49f6fe0976fcc966fa88d6f908c70102b6f28136cfc1250a808700d3070099e7005946fb4a16f888c6f64366cf8127001946f848c6f60366cf4126ffd946fc4a26f808c6f5c366cf0126fb9306ff9246ff0a86cec406cdc106ff5a86ff1306feca06fe8106fe61c6fe1306fb5246fac946cd8106fdd996fd9946fd4ae6fd0ad6fccac6fc8a26fc48c6f58366fc1306cd4106fbd946fb9266fb51a6fb1106faca26fa48c6f54365934356f241d6cd0124fd4086fa9306fa4946ccc106fa1196f9d106f98ae6f94ad6f90ac6f8c9e6f88966f84956f808c6f503654d8356f7c266f44114f9c086f49306f79246f401c5df6186f75226f71196f6d106f68a26f64966f60956f5c8c6cec356f581e6f54116f50086f35186f1c1c6f448c6f14a06f4c406f30346f18105abc406f49266f24956f448c6f40366f10126f35106f3c9d6f248c6e341e6f3a206f20286e34346f35186f1c286f30ac6f18346f14ac6f2c406f29a86f25186f10286e35196f21106e34a16f1c8c6f18196f140d6f10086ee2186ec9256f0d156e9d106e60ae6e44ad6e1c8c6de4366dc4316d98196d5c0d6d08086f092c6e5cb86e7cac6e54a06f06186ec5256f01226e95106efcae6e40ad6e108c6ef8316d94196d580d6cf8086ef6186ef1226eed216ee9206e91106ee4ae6e0c8c6d90196d540d6cf4086ee2186ed1216e8d106e78ae6e088c6edc256ed8246d8c196d500d6cf0086ec5a86eb9186ed43c6ed2186eb59d6ea9946e51266e39256e05106eccae6ddc366dc0316da4256d4c196ce8086eca186ec59e6ec1996ebd946eb9266eb5216ea5106e74ae6e008c6eb0256d480d6ce4086eae206ea9206ea5186ea19e6e9d946e99226e951a6e91196e8d106e70a26e4c966e30956cb88c6dd41e6dbc196d440d6ce0086e41a86e2ca06e883c6e86186e81266e5d256e7d196e79106e74956e708c6e6c326e68316e64306df0296dd01e6db8196d880d6cd8086e62186e5d9e6e59946e55266e50a96e4c8c6e48256cd4086e46186e419e6e3d946e39216e35196e31106e2cae6e248c6e28256d84196d680d6cd0086e24a06e219d6e1d946e19256e15226e111a6e0d196e09106e049d6e00956cb88c6dfc316dc81e6db4196d800d6ccc086df92c6df4b46df0ac6ded206de8a86d7c186d400c 15 6 10 14 0 4 (i - 1856) (compactToken t)))) else (if i < 2112 then (if i < 1984 then dagLookupLinks 0xbc12ec1b80ec08ae0aa45a60e8069f066c497124c48f1234289122408121e097705d817505cc27205c417005c007001bc16f01bc06f01bc06c0da0464118045e096c3580d54350153434d01283470cdd0340cc43253088321048011e087411c0444b0f083810c082820808182030c003 0x719e187170aa71548c6de41271a4b4706924716c9c71a034719e1871991a5115187178ae7194a2714c8c71902a6de012718da46dd010718a18718522718121717d207179107174b86dcc1c6dd810717218716d947168ae7164ad71608c715c126dc81071599d715594715121714d10713d947061106dc4a271242a6db8a0712040713034711828714a18705d10714436712c286db4a071142871419d713d9470591071282a713a18713526712125713119712d1871291070548c6db01e71261871219e711d9471192671151070989d70ec9170508c6da81e711198710da47109a47105987100a870fe1c70fe1c70f84070f4a86d5ca070b4406d98106d58a070b04070e8346d94106d54a070c04070bc346d901070f1206d50a070dc406d8c1070a4286d88106d68a070d8406d841070d434709c286d80106d409470cc406d7c106d3d2470ecac70c8406d781c7098106d389470c4406d6c1070b1a870e99c6d341c6d30a070b83470941070e61870e19e70c19d70dd9470d91970d51070d0aa70cca270c89d70c49670448c6f4c296d641e6f2c1d6d2c1c6ca40870c22070bda86d281c6d24a070b84070901070b61870b19e70ad9d70a99470a52670a116709d1070989d70408c6f30296d601e6ca0086d9ca07094407090346d201c7089a8708e207060a8703c347068a070899d708d94707925707d1a707110706ca2704c9670489251188c6d1c1e6c9c08708a207084a85ad84070349c5ad4407079a86d181c7081245b181c707d30705c907079a870749c5ad0407071307058905acc40 14 6 10 14 0 5 (i - 1920) (compactToken t) else (if i < 2048 then dagLookupLinks 0x930644290063c18f023038716181801a0007725d426f19b81632d8c0600d7825d056c2580d5c1540d443510140147251c0460518044090824104ec63614d803114c012c10a8224188c1210884020047c11f007c01d08644160c50214004c112044020f043810e0028402200410004000 0x6e601c72acb46e5c1c6e581c6e541c6e48a072a84071ac347296187245107270a96fbc8c6e441e72a4b472a218724110729caa7298a96fb48c6e401e72961872919e727d26720510728c9d6fb08c7288296e3c1e6cc8087284b46e2c1c728218727d107278aa71d8a1726c916fac8c727440727218726d9e723d9470f51a7075106e28a26cc48c7268367264356f3c127260087251247249186e201c7245246e1c1c6e181c7235186e141c725e1c7241306e101c6e0c1c7259a472549c6e081c7251a8724124724ca86e241c72499d72459472411a720510723c916fa48c7238326f341d6cbc086dfca072391872301c72351872301c722d20722d22722119720d107158967140916fa08c72299a7209947154a2713c9d6f9c8c722d9d72299472251a71f8a96f8c8c72219c721e187219997214a96f888c7212186f848c720d9d72099472052272009171fc906f808c71f4a871f9a471f5306f7c8c71f19c71eda471e89c71e13071e5246df4286df81c71e21c71d9186df01c71dda471d92471c52c71d52c70319c71d03471c11471cda471c93071ad246de8286dec1c71c61871c19e71bd2671b92570a11971b51070648c71b01e71ad9871a9a4 14 6 10 14 0 4 (i - 1984) (compactToken t) else dagLookupLinks 0xc90f1c2c6070c3c00ef43bc06ec1ba06e02b50ec83af0eb42ab0aa03a60a8c3a10a7449a0e602960a502920a14d830a042762dd027401cc17109c016f05a07660990263058815c196c1571154253094815105305412cd8b3408c823008b432a0c9c31d28683131c4810c181c50604006 0x743d2474384074341c743124742c407428ac742524742040741c347419a46ca92c7414a0741040740828740c1c741120740d2074092073bc406d981073b84073fc346d941073c84073c4346d901074052073f0406d8c1073ac286d881073ec406d841073e83473a8286d801073e4406d7c1073e0406d781c73a41073dc406d6c107401a873d83473a0286d101073d4406f30346f181073d040739c3473cc3473982873b9a873fd9c73c03473941073fa1873f59e73c99d73f19473ed1973e91073e4a273e09d73dc9673d88c73d42973d01e73cc0873ca2073c5a873c04073901073be1873b99e73b59d73b19473ad2673a91073a49d73a08c6f3029739c1e739808739440739034738c1c73889473841c738028737c1c721d9473791a73749170048c6f042a73701e736c1c7368b46efc1c73649473601c735d2c7358287215947085106ef8a273542a735029734c0873481c72119470008c6ef42a73441e7340b46ee41c733c9473381c73352c733028720910732ca97320a86ffc8c6ee01e732e1872d19e72019471e92671011a70f1167035106edca273283673242a70300873219473151b72cd1a72551171fd106ed896731c2b73181f70f01b7020095114087281246e841c7310a86e801c7308a86e7c1c7304b473149c6e781c7311a87279186e6c946e68a071e040730c3473099d730594728519724d106e88966e649470d03573002a72fc2972f80872e1a872512472c4b472d59472f52572f1157188a271489d72ec966fd88c72e8b472e61872e19472dcaa72d8a972c09e6fc88c72d61872bcaa72d09172cc906fc48c72c82872c61872c12672bd1072b81e72b41d72b008 14 6 10 14 0 4 (i - 2048) (compactToken t))) else (if i < 2176 then dagLookupLinks 0xa7029c0a7029c0a702981a506901a10e801a002800a0027439c06682980a60097064c4910a3c28a161067f15ec47615d027011bc16e05a8468097c9542d3474130d8b330cc033000b432b08a8129049c22700903230484220047821b0c2d00b002810a00241051010102080410004000 0x71d03475983475943475a93075a5246dec1c75a598758c9475a040759010759d307599247594ac759018758c0c75702875859c758930757c3475801c5e5840756828758514757828758120757118757d147578a074782875759475711a756d167569107564a274782a7555947549107538a275082a74dc28752ca0750440751c3474fc28756218754510755c3674d4347518287528a074f82875599d75559475411075142a74c82874c4287525247550b874f03474f410754c4074bc2875499475451a754110752096753c3651043475102a74ec1e74b81c753a18753599753194752d2675291075249175208c750c366dac2a74e41e74e01c75052574d524751d1975191875151075108c750c1e750a1875059e75019474fd2674f91074f49d74c49574f09174ec8c74e82a74e41e74e01c74dd9474d91b74d51a74d11174cd1074c8a374c49774c09374bc8d74b88c74b41e74b12074a0405ff80c74aca0749c4074a81c63551874a4ac60ec1c74a124749ca87478287485307499a47481307495987490a8748c3474791874751870f8407481a8744028743c247488a874281c74241874861874819e747d947479157475107460ae74709e746c9d74589274488c74443674682a74642660d41e74301a7414087460a0745c2874592460d0a07454405a9010745034744da87448a07444a07440a0 14 6 10 14 0 5 (i - 2112) (compactToken t) else (if i < 2240 then dagLookupLinks 0x900a3438912201860a0c37f11ec47a05dc37605d417501cc27205b0668115d1550950150113434a0d1c3401ce86331cc422c14a822a009c32604941250090123048031d0c7011c007001c007001b046811904601160850213044c012044800b1c2c009082010800200050c101010c001 0x76709076c03c76bda476909c766c9076b8a8768c9c76689076b43076649076609c75343c76b0a8765c9076ac3076aa2076589067884075302476a4b47694ac75e434752c2476a0a8769ca876983074281c7528247694ac740920767d146d6c2876919d768d947688a176848c75902a768012767d206355187678b875243076761876719e766d9d766994766526766121765d197659107654ae7650ac764ca275b435758c2a7584256d381e63541d5aac087649a8752024764434764118763cb874242860e8107638ac762ca060e4107641247634b860d0107630ac7628a0607c10763d1976391076349676308c63583574201e5aa8085ec119762d1076288c75b035741c1e5aa408762519761110760c925e288c75ac3574181e5a9c0876212466841c761da476189c6cb43c76142474141c76112c6cb03c760da47608ac7604a076012476009c75e82875fc9c75f53075f9246df81c75f61c75f11875e41c75f12475ed3075e92475e4ac75d12c75e12075dcac75d92074a02875cd1475d52075d21875cd9464a52675c8a2749c2a75c41d5b300875b51875c0ac75bda86448b875b8a064201075b4906358b875b0ac63101075ada4 14 6 10 14 0 5 (i - 2176) (compactToken t) else dagLookupLinks 0xb70ed42b20eb84a916983a2124908f0e04e7d11e447901e017609d027401c82624180260017825d05683570d54255015015209384432d0033f04f423c04d863504c442e0cb802e00b022c00a822a00a802a00a802a00a80261098024088c1200c74317184c40d18283070c1420308003 0x75f44075a43476801076751877a4b876711877a0b877c4ac766d1877acb877a8ac76909477cd2476691877b8b8768c9477c8307665307729247794a077a1a877c59c7724ac76549477c21877bd9e77ad9d77b99477b4ae7708a177049e76d49576509476088c77b03275a02a75882571e0126974115ae00877ae2077a9a8764c9477a61877a19e779d9d7799947795267720ae76d8a177909e76048c75c03574a41d71ac12688c115adc086d9ca071e04071ac347680106355186974b8688cac60ec285e5cb87789a8771cac778e2075483077009c759c2877899d778d9477752577791a776d107700aa7718a27648965e548c75ec2a75bc29744c1e74001a703012661411511c08778a207784307780a0777c247775a87779307714a07544187775a877702474481c776d30754018759828775d2477689c775118773c9c772c94772890776618776126775d107758aa77489677409177389077148c77543275941e5ac408775124774c9c74441c7734907748ac77449c77419c773d197739187735107730967600295ac008772cac7665307729247724ac7720a0771da87719307714a077103c75e834770c3074401c76cd187708b876d8ac76d09476fcb8743c2876f8ac76ed187704b876f0947701a876f4ac76e09476fd1976f91076f48c64483574381e5ab8085ec19c76f09c76ec9074341c76e91076e49276e08c75b83576dc1e5ab40876d92476d0ac76801076cd2476d4b86d9c1c76d09c76cc9076c83476801076c59876749075383c 14 6 10 14 0 5 (i - 2240) (compactToken t))))) else (if i < 2688 then (if i < 2496 then (if i < 2368 then dagLookupLinks 0xee0f11b707b80dc06d07681ac2d216807305980c61df12d896c0b40da02d01680b40580ab054c3a605302903441a00ce0a7011c78e0460630110288044021830037a1b911a0acc1583a420d1450628013049024411e10e046823401808c005042800a28500106002 0x788c4078859477dd1a7771107698a276148c6f3c1278891478804078842478811878291475582478252075543078692c787d2c78783c7875147870a0786c247869a4786130786494785c4069ad2c7864b47860a8617c3c785ca87859a47854a0784d187694947851a4784d2474601c78452c5e5d9c7841147849a47748ac78461878419e783d267744ae75d435644c115b04087839a47741247834ac78359c77d12077d914745c287825947808a25afc08773d247804b87818ac77fca0783218773918782cae7814a05af80877f8a078299d78259477351a7810a275cc2969b01d5af408782218781d26780525781919781518781110780cae5af008780a1878059e78019477fd2677f9107730ae75c83574ac1d6778115aec0869b1946621106778a275c43574a82a59140877f59877f1a477eda477e99877e43077e21c77e21c772cac76409077dc30767d9c77d92477d4b87408a077d09477d5207678a075503077d120745028 13 6 10 14 0 4 (i - 2304) (compactToken t) else (if i < 2432 then dagLookupLinks 0xf03bb43e5238c2d63728cc70efc8bd0ac0dad0ea839c3a508920a18c8211e0a7801dc17701d817601d417309c427005bc16f01a466805a00660984560057c15d096c25b016815809600493d0093a18e023608cc33108b832b0ca812808982230c8421f08742191058315041110208002 0x7a8e187a899e7a85997a6d267a81197a45107a34ae7a7ca179dc8c79c8357a782679681e6d8c125b44087a65a87a5d187a30ac7a76187a71267a6d107a40a17a189579d88c79981e6d881276f0a87994287a6a187a659e7a61947a5d267a2cae7a589e79d48c79c4357a542a797c1d6d84125ec0115b40087a51947a4d1a7a49197a45107a28a27a109579d08c79c02979901e6d80125ebc115b3c087a21a87a41247a0ca07a3e187a39267a35107a30a17a2c957a288c798c1e795c126d7c347988287a26187a219e7a1d947a19267a15167a11107a0cae79f48c79bc357a082a79581e6d74125b38087a04b87a00a079fc1079f9a479f4a06d701079f19d79ed9479e92279e51a79e11979dd1079d8a279d49579d08c79cc3279b82979841e7954125b340879b59d79c99479c51979c11079bca179b88c79b02a79781e79b62079b04079ae1879a99d79a59479a125799d107998ae79949579908c798c366d7c2979881d798408798198797d247978405a901079761879719e796d9d796994796515796110795c367958296d6c1d7954087951a476861c794ca07710ac7948287945147940a0793d2c7938a0787d947934a27930a1792c9579288c5b2c087924307924b879202878799477851076c0a2791c2a79182879142879112c790ca07908947908b479043c79002878fd2c78ecb878fe1878d99e78759477692676b91a78f8ae78f4a278f0955e5c8c75fc3675e03574902a740426669c1d5b240878ee1878d5267871107854ae77cc9277808c75dc35748c1e5b2008786d9477e51a77c916777d1076b4a278e82a76a51878e4ac75f44078e0347831207764b875603078dd2c7760a078d914775cac78d4a078cd3077592478d0a078cca87754ac78c82876a11878c4b8770cac78c04075a43478b12c74842878bd2c74802878b920747c28784d2478ad147750ac75f03478b4b8789494747028746c3478b21878ad9e788994774d26769d1a76191078a8ae78a4ad78a095789c8c75d83574882a74b02970981e66b01d7898125b10087894a874681c7890b8746428 14 6 10 14 0 5 (i - 2368) (compactToken t) else dagLookupLinks 0x8004ff05fa13dc6788cf101d63384a7002d335a01b2086382be25665ac03548ea9014c1a941510695351a422c243888118fe11f423c887510e419bc337026c08d0219c132066208c4018022a1852089e1934225843d387610e421b8435086610c4218022f045a10ac2128c211036304c809800c1c0450002 0x7c10407aa81c7c0c347c08407aa0107c159d7c11947b28a17c0c8c7c082a73c0127bf6187bd5257bc5107b20ad7b808c73bc127c06187bd1257bc1107b1cad7b788c73b8127c02187bf9947bbd107b748c7b4c357bfc327b3c1d73b4126018115b60087bf9a87bf6187bf19e7bed997bdd267bb9107ba8ae7be8a17b708c7b5c357b381d73b0126014115b5c087bd1a87bc9187ba4ac7be6187be1267bdd107bb4a17ba0a07b14957b6c8c73ac127bd8a87bd6187bd19e7bcd947bc9267b9cae7b58355f1c1d5ec0115124087bc5947bc11a7bbd197bb9107b98a27b0c957b688c7b542973a8126010115b58087b1da87bb5247b04a07bb2187bad267ba9107ba4a17ba0a07b9c957b988c7b94b87b90a07b8c10739c107b89a47ae0a07398107b859d7b81947b7d227b791a7b75197b71107b6ca27b688c7b64357b60327b50297b2c115b54087b4d9d7b5d947b59197b55107adca17b508c7b482a7b401e7b4e207b48407b45985f1d247b40406004107b3d9d7b39947b35157b31107acca17b2c8c7b284076881c7b24407688347b29247b24ac75f41c73941076d9247688ac75a41c7390107b21307b00b86d98107b1d307afcb86d94106d90107a7cac6d8c107b15187b08ac7af4a06d88106d84107b0d187af0a06d80107b1da87aeca06f301c6d74107b22187b1d9e7b19947b15267b11167b0d107b04ae7ae08c7adc357acc1d6f30125b50087ae8a06d70107afda87b09247b04a06d7c347ad42876d9246f18107b02187afd9e7af9947af5267af1107aecae7688a17ae88c7ad8357ae42a7ad01e7ac81d6f18125b4c0879f9a47ae0a07add247ad8ac6d7c347ad4287ad0346d6c287acd247ac8ac7ab4407ab0347ac4407ac0407abc347aa4287ab8407aa0287ab59d7ac5947ac0a17abc8c7ab82a7394127ab6207ab1a87590347aa0287aad9d7aa9947688a17aa48c7aa02a7390127a8e187a69257a51107a24ad79ec8c79ac3679741e6d98127a9e187a65257a4d107a20ad79e48c79701e6d94127a9a187a91947a491079e08c79b4357a943279a02a796c1e6d90125b48087a91a8799c28 15 6 10 14 0 4 (i - 2432) (compactToken t))) else (if i < 2560 then dagLookupLinks 0xf607d02f20bc41f007a47e60f884de13702d51f444ce0f302c90f201c60b141c30aec8ba06cc7b10a8cea00e782913614c8309ec87909b8b6b0da42660d60e50213c1442d0433728d423308c422d10b402d00b01212c801200078211344010f043420c042c1090818304080820104001 0x7b34287da8407b30287acc347ac81c7b2c287c52207da6187d4d257da1107d88ad7d808c7d781e73fc127d699c7a34b87d94ac7d4d9c7d45247a2cb87d90ac7bc1247da1187a28ac7d8ca07d89a87d84a07d9e187d99267d95107d90957d8c8c7d7c1e7d74127b1da87d899c7aecb87d84ac7ceda87b79247d8118798c407d7c347d799c795c407d74347ac41c7b28347b241c7c0c287c08287ab8107d6e187d51257d39107d18ad7ce88c7ca8367c7c1e73f8127cc8307d72187d4d257d35107d14ad7ce08c7c781e73f4127c41a87c9c287d6e187d699e7d65997d61197d31107d24ae7d5ca17cdc8c7cc4327d58267c741e73f0126038115b7c087d4da87d45187a30ac7d54a87c98287d52187d4d9e7d49947d45267d20ae7d409e7cd88c7cc0327d3c2a7c801d73ec126034115b78087d39947d351a7c3d197d31107d1ca27d0c957cd48c7cbc267c941e73e8126030115b74087d15a87d08a07d2e187d29267d25107a30a17d20957d1c8c7c901e7c681273e4347c8c287d1a187d159e7d11947d0d107d08ae7cf08c7cb8327d042a7c641e73d4125b70087d00b87cfca07cf81073dc2873d0107cf5a47cf0a073cc107ced9d7ce9947ce5227ce11a7c31197cdd107cd8957cd48c7cd0357ccc327cb4267c881e7c60125b6c087cc99d7cc5947cc1197cbd107cb8a17cb48c7cb02a7cac125f92207caa187ca59d7ca1947c29257c9d107c98957c948c7c903673e4297c8c1d7c88087c85987c81246024107c7e187c799e7c219d7c75947c71157c6d107c68367c642973dc1d7c60087c14347ab41c7c14407ab01c7c5c407590107c52207c15a87c5c347c08287c28347c5a187c41947c3d107c308c5f90357c54327c282a7c201e73c8126020115b68087c49a87c52207c24287c4e187c159d7c49947c39107c2c8c7b4c357c44327c242a7c1c1e7c181d73c412601c115b64087c41a87c34ac7c3d9c7c39247c34ac76d99c7c319c7c2d245f92207b4da87b48287c29a87c25307c22207c1da87c19a87aac1c 14 6 10 14 0 4 (i - 2496) (compactToken t) else (if i < 2624 then dagLookupLinks 0x8c12243860df497a0ddc3740dc826f0db426a0d9c3631184261017835b0d603570550352094024f053424b0924248051c145090c24108fc23e04f023a08e023704d423308c813104bc22c0ca82280898224088431f087811b0c5c4140c4c111083830b0c242060c10202080410004000 0x7dd5187bac407dc8347d98287dd1247a34407d94347dcd187a30347ba4287de2187ddd947dd9267dd51a7dd1107db8967dc42a7c341e7ba01c7dcd247a2c407d90347a28347d8c287b981c7bad307dc9247dc4a07b20407b001c7b1c407d88347afc1c7d10407af81c7dc1247b14287af41c7d0c347b0c287af01c7dc1247aec407d84347b04287d04407ae4107d00407b94347a041c7cfc407b90347a001c7cf8407b8c3479fc1c7d00b87cf4407b883479f81c7cf0347ae0287cec347b84287b80347ce4347b7c287b78347d80287c30347c2c287cdc347b6c1c7dbda47cd8347cd4287b681c7cd0347b64287ccc347b602879c81c7db4a079c41c7b542879c01c7adc347ad81c7b50287b4c3479b41c7b482879b01079ac1079a8107ca04079a4107c28407c242879a0107c9c40799c107db8ac7998107c98407994107c94347990107db8ac798c407d7c347c8c407ad4107c88347c84407b442879801c7db4b8603c947c8040797c1c7db5247b40347978107974107d78347970107c20407c1c34796c107db1987c74407968107c70407964107dac407c6c34796010795c407d74347c64407ad0107c60347c1834 14 6 10 14 0 4 (i - 2560) (compactToken t) else dagLookupLinks 0x893a2018802182840a10084021007c21f007b05e817809d827601d417309cc07205c417005b826d05a44660d902610d7835a11602550d4c24c1d2824220fc33d08f403a0cd843408c823104bc22d08ac229089c2240c88220087431c04682170c50312084020e082c3080c182030c003 0x7ea19d7e9d947e99227e35197e95167e91107e8c917e888c7e84327e80267e7c1e7e781d7e741c7e70086304107e6c406300107e5e207e6ca07e6a187e59947e65227e4d107e60aa7e448c7e3c117e34087e48ac7e5e207e59a87e55207e50b861a4107e4d9c7e49247e40347e459c7e40347e38107e3e207e38287e359c7e30b862fc947e2c407e241c7e31247e281c7e20107e2d2462f8105f1d247e28406218107e25247e20405a90107e1cac62f4945ef4407e08287e18ac62f0947e14b87df8347df41c7e10ac7e001c7e1d947e19107e14957e108c7e0c1e7dfc1c7df0127e0c4061f8107e09947e05107570a17df8957e008c7dfc3474781261c4107df9187df4a07df0407da4407a9c1c7deca07c4c407a981c7de4407c44347a941c7de8107de83c7de4307c40407a901c7a8c1c7d68347a881c7d64347a841c7d60407a801c7d5c407a7c1c7d58407a781c7de1307be4347a741c7dd9187a701c7dd1247a6c1c7d54407bd83476f01c7a681c7d4c347a641c7d48405f5c347a601c7dcd247d44347a5c1c7d40407a581c7d3c407a54107bc4347a501c7bc0407da0287a4c1c7c3c407c38287a481c7d30347a441c7dc1187bb4287b081c7ddd307d9c407bb034 14 6 10 14 0 4 (i - 2624) (compactToken t)))) else (if i < 2880 then (if i < 2752 then dagLookupLinks 0xa8054e0a9425202a287430a801cf43981b2e0a5a0cac290171f063e047428d07180a2e0c44687070b0e1213ece7c06f609ec03d417906ef0dc46b7c36d88d41d9e2b00f5e86bb096e22a0f52869541241a3c343908508ee71acc2a2e510c9e1108d1f8631385c18b0211921f103a106050b0408380a18005 0x8170ac814c407e5e208178a081819c817d14615c40814434615440814034816094615034813c288174a06148348179246144408138348174ac614040813434817218816d218169198165107fcca181608c815836746035613c34815429813028815c1a812008613834812c2881581c8154a081282881521863199d814d94814926814510814091813c8c81381e81341d81301c812c088128348125a881201c8119a4811130633810811d98633410633010811a1880f99480f4ae81142a6340115bfc088105187e1c24632c107e6c287e30246328107db418632410811218810d9481091681051080f0ae81009e80ec8c7fc42a80fc2674a012633c1163201060000e5bf80880f9147e1824631c1080f51480f0a07e143080eca080e8407e10247fe4ac7f684080e42480aa1880e19e80dd9c8079218055108018ae7ff8ad7fe0ac7f988c7f2c3580d8267ee8117e9c0880d52c80d0b48010a080cd18800cac80c8a080c428804d1080c0a180bca07f8c8c80b8297ee4117e940880b61c7e59a880b12080aca88008a080aa1880a59980a198809d168099158095148049108034aa8090a1808c9e7f888c7f60368088297ee0117e90088075987fc9248084107fc4a08080308005247e50b87e2894807c10807a1880759a8059948031227f81108070ad7e0c96806c957dfc9480688c7f58367ed01d8064128060117e8c08805da88059147fbca05dc2188055948051267e4d19804d168049108044ae802c9e8000967ff0957fb8945d3c8c7f542a7f201d7ecc117e88088041a47fcca06158347fed24803cac803810803594803115802d108028a28024a07f1c298020117e80087fa89c801c30801a18801594801126800d228009107e289d7fc49580049180008c7f4c367ffc267f301d7f10197e7c087ffa187ff5947e0d157ff1107fccae7fecaa7f9c8c7f48367fe8267eec117ebc0d7e78087fe5957fe1947fdd1b7fd9177fd5117fd1107fcca37fc89f7fc4977fc0937dfc917fbc8d7fb88c7f702b7f442a7f3c277fb41f7fb01b7fac1a7efc137ef80f7eac097e74087fa9247e50b87fa4107fa1a47f9ca07f99947f95257f91227e45197f8d167f89107f84aa7f80915d3c8c7f7c357f402a7f141d7e70087f79a47f74b47f70a07f6e187f69947f65227f61107f5caa6158a17f58917f548c7f50326158297f4c1e7f481d7f441c7f40087f3d247f38347f341c7f30a07ec8107f2e187f29947f25157f21107f1caa7f18a27f148c7ec4117ea8087f11247f0c407f08287f041c7f01987efcac7ef9247ec0947454407ef4345fa01c7ef1a47eecac7eea187e3d9d7ee59a7ee1947edd217ed9197ed5107ed09d5fa0917ecc8c7ec82a7ec4297ec00e7ea4087ebd247454407eb8347eb5a47eb0b47eaca07ea8287ea410 15 6 10 14 0 5 (i - 2688) (compactToken t) else (if i < 2816 then dagLookupLinks 0x94064c192064029002304890e201850e0837f0df817915cc6700dac569099c266059416501901610d84060057825c096825905640570958154094c14e15284470d10343050423d10f013b04e033608d413110bc22e04ac32a04a0226088c322048021d0c3500c042820808182030c003 0x8234ac7f18407f14348234ac8128348230b87f1040743c1c822c108231247f0c407438107f08405f1d9c7f0440743410822d247f0c405a901074ad187f004060d81075711874ad987571208228907efc4060d4108229188224b85fa4ac7ef84074301c7458108229248220b860d0108225248220a0820094745440742c105fa5247ef4407eec40742810821c408219987e3c408215207ee040821030820c1c7ed8408208308206207ed4347df9247ed0407ecc347ec8407e38287ec4408200b87ec04081fc4076411881f8b87ebc4074241c74581081f9247634a07454407420105f1d247eb840741c1081f5247eb4407418106ca81081f1247eb04081eda481e83c7eac347414107ea8347ea43481e92481e4405a901081b8a081243481b4ac81d12c81ccb481e0a07e983481dd2081a4ac7e343481d9147e903481d42481d1a47e00947e8c34819c947e882881cda481c8a07e843481a52481c5a47e7c3481c1a47e783481bc2481b99d81b59481b12281ad2181a92081a51a81a1107e0091819c8c81943581903281202a80ec297e742881981a5b84087e70288194a080e8348190a0818c346364b88188ac6360b88184ac6344108189148184a0631840 14 6 10 14 0 5 (i - 2752) (compactToken t) else dagLookupLinks 0x87810d0a141c1c382850309fc2bd0a768ee329b83b34f6506c611765ae425b06a641461a7c4481e8c111021ecd3c847708ea11c8338826d10d611a4233846508c6118422e0a5810ac113c727024c08921914421063e107810e0417922b105600a030e961b0830182cd040607040a10140020202080208001 0x83b99482cd107ff03483a82461f4108264ac81743461f0107fe84083b41083b04083ac1083a99482c91077dca181bc8c83a412837e18836922834d108330aa81b48c82f83274841263881161e4105bc40883a12c836514839cb4832c9c83983c81683461e010839618839122834910838caa81a48c83883274801263841161dc105bbc088361148384ac83289c7fd44083803482f42461d810837e1883799e5f1d948345108258ae8374a281a08c816436810c357fd03483702a747c1263801161d4105bb8088254ac7fcc3461d01083099c7fc040836c1861c810836a1883659e836194835d268359108250ae8108358308295f1c1d637c115bb4088355118351107e09147fbc3461c0105f1e18834d9483491a834510824ca2832492819c8c83403681602a8104297fb82882f01a74741263781161bc1055e4087fb440833c307468108338b87fb04074641c833410833218832d9e8329948325108320ae831cad83188c815c368100357fac3482ec26831412831011830c105bb0088309148304a87fc44061cc1080fcb8636c9483004082fc1c82fa1882f59482f1108248ae82ec9e81988c82e83682e43582e03482dc1282d81182d41082d0087fa84061ac107e504061a8107fa44061a4105f1d247fa04061a01082cd1882cd147f9c3482c824619c1082b11461981082ad206194107f94346190107f9034618c1082c52c6188107e444061841082c1a482bd147f883482b8246180107f84ac617c9482b43478641c7f803461781082b19d82ad9482a91a8244a280f8296368115ba8087f7c348234a0772c947460408154347444108299208284b88260ac81504082a52c827ca081482882a1148278ac615c408144348254a0615834827524829cac615440814034829a18828d198271188245108294ae8290a06364358188295b9c08826ca0824c94615034813c28828d148264a0614834828a18828594828126827d1a827910827491827090826c8c8268327e401e5b98086144408138348264ac614040813434826218825d218259108254a1825092824c8c824036636035613c3481842981302882481a5b9408824490613834812c2882401c7f3040744010823da48239987f28407f24407f2034 15 6 10 14 0 5 (i - 2816) (compactToken t))) else (if i < 3008 then (if i < 2944 then dagLookupLinks 0xa30e8429f0a703990e583940a14f830a0427e0dec37321c426e0db026a09a026705942620d8025d0d6835809582530d3074a09202450d0c2400cf823c08e43360cd41320cc413004b432b08a42260c90220107431b08603150c50113044420f083810c08282080818204080c10204002 0x5f1d2480ac4062b810842c40842810841da462b41083fda481803462b0108421a484243462ac1084221c809c4084143080984062a810841e1883dd9e82bd9482a0ae8214a184189581d88c817c36811c358094347db02684141a74941263a0115be00880904062a410808c4062a01083fd98808840748c10841598841040840c1083e99482b91077e4a182109581d48c8408348404128400108040406298108305248080406294108309186290107e5040628c10807c4061a410628810829cac62841083f894807040628010806c40627c1083fda480683462781083f8b880644062741c7df91880604080713062741c82ad94639c115bd80883f61883f12682a91083ecae8290a06398115bd408811440639410805c346270107e0918805834626c10834d2462681083e4348050286264108349306260107e4c40625c1080483483e82462581058183480442862541070f81083e5245818ac834094828cac83e01083d9208288b86250108280a0624c107e482862481083dd148278ac6244108274ac62401083da188270a06390115bd008834924826ca0623c108268ac83d41083d124801c40629410836d2483cc4083c810623010622c10801440622810817834622410622010800840621c108004406214108000346210107ffc4083c41083c04083bc106204106200107ff44061fc10 14 6 10 14 0 4 (i - 2880) (compactToken t) else dagLookupLinks 0x95852a064e1c94291851d1a380c5088a0107360c0bf887f00f135d6338897082e005a8633086210c10d7c1af025b8aaf21503a6cd469c88150431d4d36906814ca197c62d0a5808a43130621143d146650bc416842c045410a021304240842187c20e841a0c320838b06820c0416081c4028404040410002 0x86282884781c84741c862c3483542884701c862834846c1c862d94862910861d9486091084c8a185d09585b48c75081285ecac86261886051084c4ad85fca185e8a085c09585b08c75041286219d861d9486111a8461108618ad85e4a285bc9585ac8c85a0297e041d75001263d0115c2c0885dcac86161886111085ccad85f8a185d8a084b89585a88c74fc12860d9d86099486051a8461108600ad85d4a284b49585a48c856835859c2974f81263cc115c280884c5a885fd9c85cd3085f92484a4a085b89485f61885f12685ed1985e91885e51085e0ae85dca185d8a085d48c74e81074e41085d21885cd9e85c99985c59485c12685bd1085b8ae85983575702975781174e0105c240885b59485b11a85ad1085a8a285a48c8594297e00115c200885a194859d108480a185989585948c7e0c2a7e0c1e7dfc1c82cc4085903484681c846036858c2884641c859111858d10857511855d10852c9785108c74dc12858a188571108528ad8550a1853ca0851c95850c8c74d812858595858194857ca3854c9585389485088c74d41285799d85759485711a856cad8534a285189585048c85683584fc297e041d74d01263bc115c1c0883559585651b856119855d108558a385489785309685008c85542b84f81d75741374cc1263b8115c1808852925855119854d188549108514968545948540a3853c9585389485348d85308c852e1885299e852599852194851d268519108514ae84f4357570297df81d75641174b4105c1408851110850c9785089685048d85008c84f01d7e00135c100884fd1184f91084f49784f08c7dfc1e84dd9484c91a84a0a284c53084d52484b918849cb884b0ac8490a084ee1884e92684d11884e4ae84aca084b518848ca084e19d84dd9484cd1a84a8a28484295c0c0884da1884c52584d51984d11884cd1084889684ca1884c59e84c19984bd9484b92684b51084a4ae8480357df81d5c0808849d2584b11984ad1884a91084a49684a218849d9e849999849594849126848d108488ae847c357df41d5c040884859484811a847ca27df02a847834846c28847428847911847510847194846d1084691184651083ba1c56343c846199835198558830845c9462e41084592062e010845494843c1c62dc1062d81082c594845119844d1084489684449581dc8c84401e74981263a41162d4105be40862d010843d2c62c81084351884389484301c62c41084352c62c01084312c7e584062bc1080b0407e5434 15 6 10 14 0 4 (i - 2944) (compactToken t)) else (if i < 3072 then dagLookupLinks 0xf81bd43f017b82eb0fa03e50f6cada074c7ce172c3c80f1c1c312f07b716bc8ad0ab01a8129c1a606941a5028839f0e7c09f02685941a4438b1a1857d25d87730dc036a19945611170558114864f0d2854809143420cf843d04e053608d023010b04251c7c61c0c5c51214306051c005 0x875a188755268750a1874ca082509587488c8109198745107e281e87419d873d9487391587351063e810872525870d108732188721258709108721a88719188700ac872e1887292686fca087261887219e871d9487192687151086f8ae86f0357e241d5ec0115c3c0887151887119d870d9487091a86f4a286ec295ebc115c38088706188700a186fca086f89586f48c86f11986ed107e201e86cd30866c4086142886c4a086d99c86c12486e04086683486e99d86d52586bd2486811075609686643484ec1e86b91884e84086dc3486602884e41c86e61886e19484e8ad86dca186d09586b094867c8c755c1286d99c860c2886082886d9a886ad18860434865c2886002885682882cc2886791075589684e01e86751075549684dc1e86851885fc4084d43485f82884b01c86d61886b92686d036854c3484d02884ac1c84cc3486582884a81c86c92586b52486a91086543485f41e85441c86b91885f04086a03486502885e01c86ce1886c99486b91a86ad1086c43685e834869c2a85dc1e85d81c86c19586bd9486b91b86b51086b02a85382886981e86ad18864c2885d41c86a99486942a86481c86a61885f0ad86a0a1869c9586989486948c86921c75389484c83485d02884a01c84c44086443485cc28849c1c75349484c04085c834868c2884981c868a2075309485c42884941c868524752c9485c04086403484b82884901c75289484b428848c1c868524848840863c3484a42885b81c84c1a46dac1086751085b41e85101c85b03486382885a81c868194867c2a85082886341c85a41c8679198675108670955c348c86301e7e18a0859c2886711084841e7e14a0848034859828847c1c8671107e109685941e84f01c866e18865d108644ad84d4a186409586388c751c128669958665948660a384d09586348c751812860524865d18864ca084cca186589586489486308c75141286452585fd19854d18865910863c968655948650a385e895853894864c8d86488c84c5a886459c85c1308641248488b8863cac750c1085b0a18508a086389586349486308c 14 6 10 14 0 4 (i - 3008) (compactToken t) else dagLookupLinks 0xb402c43af0aa46a806943a406900a0127829c0a6439512483900a3828b0e1c48606102820a04181020017d0de837611b886a11a02670590363058425e0d7025b05642560d4844f0d24647091424308ec83a04d453014b822a109c326048c322047841a105c315084440e0c2c30908009 0x8835948831108804088831245c50a0882d9488291588249650549488142a880008882120881d9488189e88148c881034880d1988091088049588008c877c3487301c878c3487902887fd3087dc40872c1c87f51887703487d82887281c7be13087712487eca083682887241c83642887201c87b840836028871c1c87e924835c4087d43487181c876c2887b03487141c87ac3487101c870c1c87081c87f93087d04087581c87f11887cc2887541c87e91887884087003487841c87fe1887f99487f52687f11a87ec36874c3487e42a86fc2887e92486f84087c83482501c86f43487c42887e4a07e30a081082886f01c86ec1c64149487402864109487e034873c288780347b4428640c9487d5188700ac87de1887d92686fca0835d3087d52486f8b887c8ac87ada886f4ac87c4a087d21887cd268788a1874ca087c89587c48c87bd2587a91087b51887a0ac87c218879ca087be1887b99487b52687b1108798ae7e2c1d6404115c480887b11887ad9d87a9948794a26400115c440887a61887a0a1879ca087989587948c7bd5a88369307bd1a88791a4836530878d2c7bd1a8835d188788ac8359188365a87bc9188784ac876da88789247b9d188784ac8250a07b599c8109245dc0287e281c7b459887812063f810836925876510877e18836525877921875d108365a8835d188750ac877618877126874ca0876da883591887699d876594876126875d1a8748a287442987341d63f4115c4008 14 6 10 14 0 4 (i - 3072) (compactToken t))))))) else (if i < 4672 then (if i < 3904 then (if i < 3520 then (if i < 3328 then (if i < 3200 then dagLookupLinks 0xc406f86bc0ac0cb002bc1ac0e947a502940a20e8029a1a641941648291062c68a061458309e896e31ac36a05a41660d94164058c163018815f0d7425d0168352214024f053424a0d28046111023b24dc43214c022f04a85251488320087821c08643160c4c3100c3820d042c20224002 0x89dd9c89da1889d51689d11089a08c88941188040889d1245c60a089cd9d89c99489c51589aca189c096555c9555449454fc8c89182a89bc1d88901188000889b99c89b61889b12589ad1089a99d89a59489a0a1899c9155889054fc8c89142a898cac899828888c1c88881c886410899618899122898d1089583688e01e888410888010898594897d10897035895434891c0889883c89482889443489861889809653348c896829894028891808893828897e1853348c89642989342889140889792c895828897618897194896d2289691089648c89582a89301a892412892008896195895d9489591b89551089509f894c9e89489789448d89408c893c2b89381f8934088930ac892c40892834892434892028891d9489188c8914088904b48910b4759d248900a85b092488fc9c71a034890da488e0348908b8885c1c88601089061889019d88fd9488f8ae88f4ad88f08c88dc3688ec1288e8b86dd81088e5a488e03488dc2488cd9488988c88581288da1888d51088948c88541288d53088d03488ce1888c99988c51a88acae88908c888c3688c02a88bc2888501288b92c884c40888834883c1088b61888b0aa88ac8c88a83688842888a4b888a010883810889d9d8899948894a188908c88802a888c8c884c35888829888428888008887d146de44088583488792c8854285c319c8850288875a4884c1c8870ac6ddc40884834886cb8884428886010886a206dd42888401c8864346dd028883c1c6dc82888381c8864348860a8885c30885a18885525885110884cae8848a988449288408c883c36883808882d94880808 14 6 10 14 0 4 (i - 3136) (compactToken t) else (if i < 3264 then dagLookupLinks 0xa60a6cb9a066029706542920e2498709f0b7b05c896f0dac4680da00631588162017c35e057415a0d584530d44251013c24d0930140310003f04f423034c002f04b422d00ac22a048c721087c21e047801e007021a0864119006011704503130444210044001000400091c1050304003 0x8ad5308ae41c8acd9d8ac9948a65258a2d1a8ae1108a10a289f88c88b8298adc1e8ad81d8820088ad61c8ad1a48968348acd988ac92c8964348ab9a489fcac8960348aa9948a91108ac4ad8ac0a1899435895c3471882988b41d881c088950348abc108aba188a95258a8d108a98968ab48c899029894c2888b01d8ab0128aac118818088944348aaa188aa5228aa09657688c898c298940288a9c1d88ac118814088a992c8a9520893c288a92188a8caa57688c8934288a892c89582888a8108a86188a819a8a75108a7caa89f48c8a79247e55988a75308a71208a4c108a48105c759c8a60b88a44108a0d187c28b87c24a08a40108a6d988a5cb88a3c108930348a38108a58b88a3410892c408928348a50108a6a187ca59d8a659a8a61947c29258a5d108a58a189f08c8a543688e82988a41d8810088a50406dd83488a0288a4e188a499d8a45948a41258a3d108a38ae8a34a18a089689ec8c892c366dd82988ec0d8a30088a2da48a1d308a28348a19305c4d248a24b48a22188a1d947c25158a19108a14aa8a0c9289e88c8a112c8924348a0d308a081089fcac8a02208a05308a019889f4a055811889e89456351489fda889f92089202889f52489f0ac89ec1089e8ac89dd1989cd1089b8a189a88c71581d889c11880c0889c99489a51071542988981d88080889e52089e5a889d59c89e0ac 14 6 10 14 0 4 (i - 3200) (compactToken t) else dagLookupLinks 0xbf06f81b42ad00b012ac5a80ea00a4129009a2a6028d2e34085221018011f437911e407709d816c29a4368059c1670194265019015c216c15a0564157094074f0518945051013638d023010b04251c94025008c2230080320007431d006c21710581130c442110028704180820104001 0x8c381c8b15a88c36188b15258c2d228c311a5da1108c00958be48c8bc8368bac1d8b94088c2d948c28958c24948bdc8c8c22188af5985da1108bd88c8bc0368c1cac8c18a08c14108bfd188c10b87b48a08c0c108c0a188c05947b49158c01108bfc928bf08c8bbc368bf8268ba0118b90088bf5a48bf0948bed948be92289b1198be5108be0aa89b0a18bdc9e8bd88c8bb82a8ba8118b8c088bd6188bd1948bcd228bc9108bc4aa8bc08c8bbc118bb8088bb4a88bb2188bad108ba88c8b9c128ba52c8ba0a08b9c288b99948b95108b90118b8c088ad4b88b88108b84a08b62188afd948a852589d9108b80a28b7ca18b78a07ca48c88d8298834088a7d248a80ac8b74108b70b48b192c8b159c8b6d245c8d248b62188b691a5c91198ae9108b64a189d08c88d41d8830088b69248b65a85c78a071a02888d01c8b519e5875948b612289c88c8b283588cc29882c088b4d188b49268b5d198b59185871108b3ca989c48c8b243588c81d8828088b15a88b0d245f76188b559a8b51948b4d1a8b49158aa0a28b40958b389189c08c88c4358b443289802a8b2c1d8824088b41188b349c8b3e1c8b399c8b35248b30a08b25a488c5248b2d1888c01c8b2a188b25998b211a8a9cae89bc8c89983688bc1c8a25188b1c108b12188a211989b5108b1a188b159489b08c8b15a85c85248b12188b0d1a8a189589ac8c8b09a48a15188b04ac8b001058759489a48c8afe188af99a8af5988af1158ae9108a749589a08c8af19d5f75948a71198a6d15899d108aec108ae9305f7520897440896c34 14 6 10 14 0 4 (i - 3264) (compactToken t))) else (if i < 3392 then dagLookupLinks 0xc81620b0837c2b62502e6872c2940c9064031828c0460230118088143060850017e0bd09e02ec17213709b80dc06e03311902c806403009686ac2540a905402a004e0a5091848423e11f00f806073001800b825c024291048804011c10c085042801400a00482009 0x8cd8b48cc8a08cc4ac8c58348cbca08cb8ac8c54348cb09c8ca4947e40107db80c8cd6188cd1948ccd228cc91a8cc5108cc0ae8cbca28cb88c8cb4328ca02a5c58088cb1248cacb88ca8ac8ca4ac8c50348c4c288ca0288c9d208c9e208bb4408c98ac8bac408c90ac8c953076d9248ba8348c90ac8c8da47e3c1c8c89308ba0408b9c407e38108c84407590108c81948c708c7e34125c54088b94348c7cac8c74a08c79a48c75148b90348c71188b8c286424408c5c408c58348c54347c5cb88c6c107c5e1c8c68948c68ac8c50348c65a88c4c288c621864259d8c5d948c59108c548c8c50118c4c086438105f8e188c41107e5c1e643c1158dc086434106430108c49308c44947e6c1c642c108c419c6428108bd0408c36188c21948b811a8b79188c08a18bec8c8bb0298c3c1a8b9808 13 6 10 14 0 4 (i - 3328) (compactToken t) else (if i < 3456 then dagLookupLinks 0x82160418101f837b0de817809dc17605d417309cc0700dc006e09ac36a05a0264118435e0d702503138242310024000f823c08e823904e403900e013800d823114c012e08ac32908a01250c8c2200c7c11d086c21b0060317045c0101c3c10e043800c0824308041820600141020c002 0x8d72188ce9107e581e645c115c80088d6ca08d55148d68307e481c8d69a87c5c408d64108cd4b88cccac8d60948cc4ac8cc0a08cb8ac8cb4ac8d5c108d159c7b4d248d58945f92208c10408d5a208d11188c0c408d40948d559c8d3c948d219c7c51308d25248d38948d4d308d34948a6c308d559c8cb0ac8d30948cacb88ca8ac8d52187c519d8d4d948d48ae8c94a18c7c8c8c48358d44328ad42a75a8126458115c700876d9246dec108d42188d3d9e8d399d8d35948d31268d1d1a8cacae8d2c8c8c443588602a8d28125c6c088ad4b88860107c52208d25a88d25988d21148d21a88d1c948d18408c04407b4d988d15147c159d79519476d8a18c748c75a4128c00408ca4ac8c68348d15a88d10948bfc407bd9988bf8408d0c408d09a88d05248bf4408cfc307e441c8d052c8d00408bf0348d00948cfe208cf8408cf19c8c64348cf5248ce4408be8348cf19c8cee188ce9108c708c8ce02689b01e6450115c64088be4348be0348c41a889b0408ce9248bd834899c248ce5208ce19c8cdc347598107748a08c90947594108cd0b88c6040 14 6 10 14 0 4 (i - 3392) (compactToken t) else dagLookupLinks 0xb40acc1b00ebc1ae06b02aa0a9c3a3128039d0e68399064488a1e2418121f83771dd037209c026f05ac469098c66301842562d406500130446190843f0cf033030b4321307051c007001b046810f2c3030b042c00a042410708181040810004000c10300081020004101000400100001 0x8ea2207ed41c8ba0288e9da48e88907eec1c8e99208e94b48b9c287ec8108e91a47ec41c8e8e208e70b88e64108e89188e80b87ebc288e60108e7cac8e6ca08e5c108e78ac8e68a08e58108e89248e74b88e54108e78ac8e86188e81198e7d108e78ae8e749674541e6358115cd0088e72187b59198e6d108e68ae7eb81e75b0115ccc0863101c8e66188e61198e5d108e58ae8e54965dc01e6310118e50088e4a1c8e4d9c8e2cac8e4a188e45198e35108e30ae7eb41e75ac115cc4088e41247eb0288e3c1c8e39a47eac1c8e352c8e28948e312c8e2d948e288c7ea8125cc0088e25207ea4108e21948de89d8ddc958dbc8c7ea0125cbc088e222064c92c8e119a8e01948e1d218e191a8e15188dd8a18db88c8da0358b982a7e9c125090088e11948df4a98e0c958db48c7e98125cb0088e08958e04948dac8c7e94128e01948dfd148da88c8df8187e90125cac088df5a48df0a07e841c8dec108dea208de4a07e801c8de1a48b901c7e7c108ddd9d8dd9948dd5228dd1218dcd208dc9108dc48c8d9c357e781280ec117e74105ca4088dc4948dc0307e70108dbd258db9108db4aa8db09e8c70958dac928da88c8d98358da4268b8c1286700d5ca0088da1948d9c958d988c80e8125d14088d741c8d941c8d72188ced948d91255f91108c808c8b18367e682a8d8c1e5f941d64601158c8088d88947e60287e641c8d852c5f8da48d799c8d819c8d7c348c30348c98a071d0108d799c8d741c8b14408af030 14 6 10 14 0 4 (i - 3456) (compactToken t)))) else (if i < 3712 then (if i < 3584 then dagLookupLinks 0xcd07301cc03147c5030c2c00ef82bd06ec2b02ea47a8069439c267009b064c8910a2c6890a0487e0dc0e6d0da4460257435c05643560d502520944151014014f053c04f012854905144420d0023e08e063800dc1340cc432f08b422d009c6240c7861d04587130c3c40b102810220002 0x901d9c901a1c901a1890151990011064c4ae7f781e64cc115d10089011a4900ca09009248e94a07f74289005a47f701c9001208fe5a48ffd188e1e188fcd948ff9258ff5198fa8ad8f9ca18f608c8bd42a8ff01e7f6c125d0c088e1e188fe19a8fc9948f98a18f588c8bd02a7f68128fecb48fe8948bc4288bcc1c8fe6188fe1948fdd108fd8968fd4958f508c8fd01e7f64125d08088bc01c8fce188fc9948fc5228fc0958f4c8c8fbc1a7f60125d04088fb92c8fb4a88fb5308fa5248e78ac8fb0a07f501c7f5c108fad2c8f88948e79998fa9948fa49e8f84958f80948f688c6158125d00088fa1a48bbc1c7f4c108f9e188f99948f95228f91218f8d108f88a28f84a18f80a08f648c8f7c1e7f481280f0117f44105cfc088f78b88f74ac8f70108f6d2c8f68a08f64947f40108f61948f5d228f59108f54aa8f509e8f4c8c8f48328bb8125cf8088f40ac8f3ca07f3c288f44a08f41198f45107f381e8f419c8f3d247f341c8f39198f35108f319c8bb0348f2d2c7f301c8ba81c8f26188f11108e2c8c7f2c1e521c088f292c8f26188f09107f281e5cf0088f21248f1c947f1c288f1a1c7f181c8f143c7f141c8f11948f0d228f09108e288c8f04325ce8088f01208efe208eeca08edc108ef4b87f10288ed8108ef0ac8ed4108ee4948ed0108efa188ef5198ef1107f0c1e6448115ce0087b599c7f08287f041c8eee188ee9108ee4ae8ee01e75b8115cdc0864201c8ede188ed9198ed5108ed0ae7f081e6420118ecc088eca208ec5987ee81c8ec19c8ebd248eb8ac7ee41c8eb61c8eada48eb0307ee01c7edc288eae188e9d9d8e99948ea9268e90ad8e248c8ba4367ef02a8ea61c7ed81c 14 6 10 14 0 4 (i - 3520) (compactToken t) else (if i < 3648 then dagLookupLinks 0x87850e06161c2038286fd21fa03e057618ea09ca2b805691cd0098e4b1426184c00d666ac03550ca70d481a88250049a192832482458e8a050c2214141067b1cf211cc638846f08da11ac22f985c0cb6096812b864f209a11283230844087258dc21988292852009c2128421102a6048308040e08161800b 0x8c042880141c80101c91851891dca0800c1c91da1c91d43080081c8bf8287ffc1c91d01091ce1891c91990ed1091c4ae801c1e91c01191bc105d780891893091b9148f98b891b49c7fe41c919a1891b11690e5109168aa91ac9e8dd88c9144367ff81e81101d7fe01c65081157100891a8b47fdc1c91813091851891a4a09140347fd81c91a0ac91649c919c30913c287fd41c919a187b5994917d2691951a9061108f8cae9190a28dc88c918c267ff41e810c1d7fd01c6504115d70088f84ac7fcc1c918994918521918115917d108f88a28f80a091381e6500115d64089178947fec2891761c7fb41c9170b87fb028916c10916a1891659490e1109160ae915cad91588c7fe81e81001d7fac1c915412915011914c105d60089148a87fc41c64f410914618914122913d109138ae90dc8c8f7c3680fca081082891341c91322091249491201c7fa828911c1c8f78b88f74ac912e1890d9109128ae7e501e64f0115d580891261890d5108f78ae7fa41e64ec115d540864ec9464e810912218911d1990d1105dc09691188c8f703691141290e918910e1c91119c90e5247f981c7f941c90b51890c83c7f901c910e187b59199041108f6cae7fa01e64e4115d48089109187f8c1c9105a491019890811890c03c90fc247f881c90f9208f68a090f51890f09490ec9c8bf01c90bc3c7f9c1c90e99d90e5949041229061108f64a290e0928dc48c90cc3590c43290dc1e64e0115d400890d92490d49490d01c7f7c1c90cd1890c9a490c51890b01c8cfd9d90c19490bd197f85108f14a18dc08c90b82a5dc01e90b51890b01c90ad9890412c90343090ae208f5cac90a8a07f84248f58ac90a49090899a90659490a11a909d188f10a19098928db88c9030328bec2a64dc1155a4089095207f843c9095a89091248be028908c1c9089949085199081108f54a2907c958db08c902c3290781e64d8115d30089074948bdc289070958dac8c906d988ce9249068248bd81c906594906122905d159059148f4ca29054958da88c90283290501a904c1864d4115d2c0890412c9048a87f843c9049309044a090412c903c30903cb864d09490381c90359d903194902d228ce1199029108f48a28f04958da48c90241e9020115d4408 15 6 10 14 0 4 (i - 3584) (compactToken t) else dagLookupLinks 0xd903601d7075c0d6074c3d207402cb172c0cb03242c9031c2c11b040c102f83bc0ae04b60acc3af1294a9e1e74199125c28d2a3018c022048315fc47c0dd086f15ac4680d90464018435e0d74153294814b1d1854018f043618d022d1ca0526088061f047421c0460410203430424004 0x92c8b892dd2c92c4ac92d13092d92492d49492d21c92cda892c0a092c99492c51092c08c8128125dcc087694ac75e41092be205eb92c92bd9492b89d92ac9592a08c8124125dc80892ba2092b0ac92b4a092b19892a49492ada892a92c92a4a081201092a130929d2491b99c92992492941c91b51990a51080e41e92901092319491e11991311590a1108f30a18efc9d8e188c8b802a8b782880e01e911111909d108ec8978e8c938e4c8d8e148c80dc1e928c2891b1a89289309278a892841c9280b8927c10923a1891ad259279159099109274ad8e208c8c3c3680d81e927012926c1092681c8c493092649480d02880d41c7b599c9185248c283480cc2880c81c9185199261108c2428925c1e91dca190748c80c4129259949109108ec0a18ebc958e088c92542a80c01e80bc1c925111924d109248978e048c92441e8ec1199071108eb89680b81e5f8da492319c8c203491d919906d108af42880b41e7b592480ac2892401c91d519906910923c1e8fc8b88d719a922925906510921cad92389e8e008c92143280a81e6524115880089234a0923194922521905d10922ca280a41e6520115d9c089101119059108eb4978dfc8c80a01e922a189081108fc0ae80901e651c115d980892261c921030808c2892201c921e18905510900cae80881e75dc115d940865149492181c9216189211159051108fbcae920c1e9208115da40890fd11904d108eb0978df88c92041e92021c91892492021890f9108facae80401e6510115d800891f49491f09480342891ec945f92208c1c348c182880281c91fd947b591990f5108f20a18de48c91f82a803c1e80241c8f21248f1cac80202891f59d91f19491ed2591791990f11091e8a191e48c8c142a80381e91e19c91ccb48c083480181c 14 6 10 14 0 4 (i - 3648) (compactToken t))) else (if i < 3776 then dagLookupLinks 0xb406c43af0ab42ad02b01aa0a9c3a3128039b16642970a24e84160828009f827c09ec17909e017705d037011b82681970c590d6405805504510d4014f053c04f013c04e053024b05203470518145051014304f07351cd402e1cb802d048ca23008421f084cc100c343022c0410100001 0x93b1247d4d98691ca093c83093ce1c6914ac93c9a893a51881781c6908ac8c681c93b1309320b881701c93c1a893ad3093c4a0816c1c93c21c93bcb481681c93b99c93a92468f8b89318ac81641c9360ac9314a068f4ac81741c93b6187d459a93b19493ad1593a910935ca2784ca168f0a093a09292a48c93a43275f0126530115de80893a124939cb89398ac815c1c93941068ecb8930cac9310b868e8ac68ecb89310ac68e440930834938d1868e0b89304ac93911868dca0938da868d8ac9300a093862082b59c92f8ac9388a0937e2092f4ac82b5a493859890412c9379207f843c936c3093819a937d949379228cf1199375109358a292cc95929c8c936c328c641e652c115de4089379a868d0ac92f0a08c41a89375a893711868c8ac92e8a0936da868c4ac92e4a092e0ac65292493691893652c936094935c949360ac935ca081581093593092c8ac9354a081541c92c094935218933d949324a192fc8c8c602a8150125de00893521893459e9339949320a192f48c8c5c2a814c12934e1893492293451092ec8c9340328148125ddc088c541c933e1864c19d93399493352693309592e88c64c035932c1a8144125dd80893292c9314948c501c81381093261864bd9d932194931d219319109314a293008c64bc358134128184118130105dd4089310b8930cac93081093052c930094812c1092fd9492f92264b91992f51092f0aa92eca292e88c92e43264b8298c4c125dd00892e12c75e810 14 6 10 14 0 4 (i - 3712) (compactToken t) else (if i < 3840 then dagLookupLinks 0xa902a01a60a980a40a8829f0e7819d063ce8e063028b0628186121027c21dc57509d407015bc16b11a03611d8015d0d58755054c24f113814e0124548051823f1cf813c08dc53508cc23108bc22e04b802b0cac02b00a42280488620087821d046c219085c215084440e0c2060608006 0x94949494e59894a8ac94e12094dc1894d92c94d49494d12494a8a094cc2494c92c94c52c94c12594bd1994b91094b4aa94b0a994aca894a89694608c944035941c3294a0298dc41d94a40d4fa40894a0948dc0ac949c3494991894949494911a948d1892a01d4f940894913094889c948d2494889e947c9594688c929c1d880c1286780d4f900894851694651088081e8674194f8c088db41d4f7c089489199485109480968db01d4f7808947d189479949475159470254f7408946d948c70294f700894691994651094609e8da81d945c0d94580c4f6c089454249454ac8da4a0945028944d2194492094451094408c8d9c2981941153a0089440948d981d539c08943da4819094943434942c1c94302894399494349594308c818c125df008942ca092b0348c7428942921942520942110941c8c941429940c1150d808941c9494101d50d40894199494149594108c940812940408940ca09408345df61c94042894019493911093fd1193f91092681c8c493093f49480d41c93ee209338b893f0a093ed949371109368a281801e6534115dec086934b89330ac7854b89354ac932cac9364b89328ac7c513093e09493cd3093dc947c522093e83493e59492d8a192b48c75f81292d92492d4ac6df81093e19d93dd9493d8a193d48c8c6c2a93d01293b5246924b87c519d93cd9492d0a192b08c7c5c2a75f412 14 6 10 14 0 4 (i - 3776) (compactToken t) else dagLookupLinks 0xd907640d60f502d3074c0d2073c3cf03303ca0b241c903201c50f005b822b8aad06987a5068c2a2068029f067429b0a6429122383871e1427e1de847905cc67205c80672d942650190163058425a1d50653052c8402cb922b0c907230460b17045420e1c2c3090820106080c30204002 0x96581c94791096549650440896521c964c3c96481096441c94711096401e963c1c946d1096381150380896361c96303c962c1096281c94648c961c24502c08945d108df8a081d49696242896201e961d1095f89795ac9694dc8d94588c96181d961413505408961119960d1894d9109518a19448a096048c8df43581cc1d960011500c089519a495852194492096091094d48c8df02981c81150080896052c9601a48dec34950ca095fe1c95f42495ec2495e83095f81895f52494fc9492b03495f02895ed1995e91095109594cc8c7cb42995e41e95e01d95dc0895b92494d0a095a43095b11095d8a195d491881c1e86801995d0124ff40895ce1c95c83c95c61895c19a95bd9895b91095b43295a01a4fe80895b194959c2695ac0c4fe40895a81c95a59495a0a2959c8c959812959411959008958e1c958e1895899e95792695851a9574ae944c9594c88c8de0358c781d81c4114fe00895821c957c3c95792c95752c9570348c7428944d2194492095291094c08c92ac2981b8114fcc08956999955d9895259494b88c81b4114fc80894283c956d109518a994b48c943c319424308dd42981b0114fc408956a1895459e952d949565269561109508ae94b08c8dd03594f82581ac114fc008955d9495591b95551a9551119514a39504a2954c9795189394c48d94ac8c92a82b8dcc2994f81b81c01381a8117dbc0f5e04094fbc08954a1c95452095403c953e1895399a95359894a88c95303281a4114fb808952d2c95299d952594952125951d1a9500a294608c9444359420328dc82981a0114fb4089519a495152c951030950d949508a99504a895008c94fc2692a41d4fac0894f9a481989494f43494a51081bc9694f19c94ed9c94c09494eda894d0a094bc9494b8a094d8b494e894 14 6 10 14 0 5 (i - 3840) (compactToken t))))) else (if i < 4288 then (if i < 4096 then (if i < 3968 then dagLookupLinks 0xdb07681d907583d40b4c1d10b383c623102be1ae45b512cc2ae169499e1e6c3951a48389261448111fc27c0dd47720db0664218435c1558651153c24e051c7440d0824008f823c08e043608c843104c012e08b412b08a8129049c222147c31c0c68214184c1100c3430a0c0490100001 0x6d6c1081fc1c76441097484097443476901c975840768c1c975440975034973828974c4076d83476d01c97499d975994975519975110974ca1968c8c8c842a821c1e974a209745a897419d973d9497391076d8a196888c76c812973524972918971cb896b4ac96fc1097219c97193097089475801c9714b896f410973220972518972cb89710ac96f010972994972510970cac8e883597202576401d97041196ec10513c08971d94970c948e803597182581f81d763c115130088e7c29763811512c08971519971110970ca08e743576341d5128088e6c29762c115120089705188e80b87580a85f1ca05ec0948e604097083074582860e81c8e7cac5ebc948e5c3460e41c9705248e74b88e544060d02863589460e01c9701a88e503460dc1096fd9496ec9496e43596f82574581d60e81196c40896e02960e41196c00896f51996f11096eca096d83560d01d96bc0896ea1896e51996e11096dcae96d89674541e60e01196d00896d5a896d03460dc1096cd2696c92496c49596c08c96bc1296b99496a5108e443581f41d76241151000896b5948e403581f01d76201150f8088e3c4066841096b0ac96a11096b0a29694968e383581ec1d761c1150f008956ca096783c6cc810944da496b12c76149496ac1c96aa206cc01096a5189604b896a12c96909496743c6cbc10969d9c6cb8109698ae8e342976101150e4089698b49690948e281d50cc089695a494492096908c9695a4969094968c3496882881e8a06cb494968440967c285ec01c6cb0949680345ebc1c96851996811081e41e967d246cac1096799496751096703596681d6cb411593408967518966c296cb01154d808967119966d1096641e9669249664406cac10954d219449209661109610a9960ca894e88c8e0c2981e011505008965c10 14 6 10 14 0 4 (i - 3904) (compactToken t) else (if i < 4032 then dagLookupLinks 0xd416907385942c61600ef056c3b21570aa85501a60d3029034029c14d06507241900c8024011438614109e88f40780bb05c84dc26a13405904c025e0ae05700b415612b01502a024e0a5092025cd2c09504a804832209100802382161880c2860c20408104080001 0x8ea2206788106ed4109790b86e8410978ca06e80109768b86e7c109788ac97d8246e78109784ac6e741097d5a89780a06e7010977cac97d01097cd146e60109778ac6e5c106e58106e54106e501097ca206e4c1097c5986e44106e401097c0ac9728906e3c1097bc3c6e381097ba209724906e30109774ac6e2c1097b4b897b01097211477dcac76989476b01c6e24106e201097ad146e1c109764a06e181097a8a06e14106e101097a52c6e0c1097a0246e0810979c306e04106e001096908c6f34129778b89788ac9798249784ac9795a89780a09774a0979218978d2697792597691997891097849597808c977c3276942988641e868419772c11514c0897799c9774ac9771146de4408858349768ac884c1c6ddc40884834976e206dd42888401c97699c6dd028883c1c9765306dc82888381c9762206f20106e34106f1c10975c30 13 6 10 14 0 4 (i - 3968) (compactToken t) else dagLookupLinks 0xba02e41b806d04b20ab06a90ea01a706846a00678299165c2950a4838f0e08d8009f827b0de817905d447309c816f0db81662190262097c3572128d490520148011c145091404014f823c08ec1380cdc13604cc33204c412d10ac229089c2240c88210483c10e042450708142020c002 0x98d8b898d8b898d4ae8ee82976e8115198088ee04076dc108ef4b8740ca85ec0948ed84098d030822c288ef0ac5ebc948ed4346448948ecc3498cd9498c51098bc3598c82598b41d98a40898c51898b82998a00898c21898bd1998b91098b01e98ac0898b52498b0405e69a898ac3498a92698a49598a08c980e20989d306f0c1098521897cd9e97c59d97ad9498992596a9109770ae887c3686903182182998941d76c41151940898901c6f0810988d246f041098849498881c6f00106efc1098852c76c094988034987c2898781c9875206ef41098703c985894986c1c6ef0106eec1097a59498691098649698601e985c1d76bc116ee8105188089854ac6ee41098592c9854ac985198983c3c6ee0108eb0b877e4ac8210a076b494984c4098483498442898401c983e1898259e98159997e59497d92697a1109798ae98383598342998301d982c119828105c30086ed41096a9a8982030981c3c98242498219d981d9497bd19979d1098182a98143c6ed0108870346ecc10820c2898121c980d986ec8106ec4106ec010980a2097c0ac6ebc106eb8106eb410975cac8208a076ac9476b01c98059c6eac1096a9306ea8109806206ea41097fd9897e0ac6ea01097d5249794ac97ed9d97fd9a97e99497c91a97b919969d109800ae976ca29760a197309294f08c8ea03588682a86882582041d6f381276a8115170086e9c1097ee2097fe2097f91897dcb897f4a06e981097f21c6e941097ee206e901097ea2097e4246e8c1097e19c97dd20 14 6 10 14 0 5 (i - 4032) (compactToken t))) else (if i < 4160 then dagLookupLinks 0x9f067429c067009c026c19a06641960e5809602580940a50093063858a12280831e0c0800de867a01e417511c05672574a5c056c1561554154054c151094404f0918945051014208fc33e04ec33320c422b18a8124189001f146851904640170854211103c20c0c2820a001060304003 0x999cac9a084076d83499f9249a05189a021c99fc2499f9a89998a099f4308f14b899f04099ed2099ed2299d91092cc29991c1e51dc0899e99a99d59499182a51d80899ed9d99e99499e51a9994a299cc318f0c2951cc0899e21899dd9951c80899d99d99d5949990a28f082999d01851c40899c83099cda499c8b88f04ac99c43499bca199a8a099908c92c42951b80899c21899bd10999c9699988c99b83299081e8234117dc00d51b40899b59599b19499aca399a88c99a42799a026996c139904125e740951b008999cac9998a09994aa99908c92c01d98fc1251ac0899852c8c98ac998114998da4996cac99893076d92499861899819e997d269979257b11199975109968ae8f00355e6c0876d9989971a4996cac99689c995e189930aa99188c9964b45e7124992c9c996034995e1899591a9938ae9954a299108c990c3699502a88bc28994da4990834994a18994522994121993d209939109904289934b8993218992d949928ae9924ad99208c990036991d9d99199499152199111098fc2a990d1099082999042899001a98fc0898f42898f99498f51098f11198ed1098e92498e0b896b8ac98cc1098d094740c1c98e53098dcac98c41098e51898d89498e19498dd108ef43582301d76fc1151a40898dd188ef02976f81151a008 14 6 10 14 0 4 (i - 4096) (compactToken t) else (if i < 4224 then dagLookupLinks 0x8205fc37b11e817611a8c670d9816601941640588261058405e0d6c359096015411500530548152014414e0d3414d012c24909240490124047090073f04f813d04f013b04e81370cd813504d013304c422f08b812e00b022a089c31f20703151c4c20f1030304200c102040800008000 0x9aeca09b1d2c9b19249ae8a09b11309b09247724ac9b14a09b10a877261c9b0d209b08a89adc949b06189b019a9afd949af8ae8cc8a19af49e9af09c9aec959ae88c9ae4328ca0125e7c089ae12c9adca08240109ad8a89a98949ad41c7710949ad0289768949acc349ac8289ac4109aa8b871883488b4289aa4a09ac03c88a8109aa0ac9abc289ab81c9ab4109ab03c9a0cac9a9cac770c949aac4076d834976494715828889c1c7154348898289a9c9488881c9aaa189aa4ae9aa03277481d8c90118884105224089a9cac8880109a98949a941c9a90289a8c9499e1949a8896520c089a843c9a801c9a7d2c9a782899d51052040899fd1199d11099c0b899bcac9a683c99b8ac9a741092d0409a70349a6c1c9a699499f5107cb8359a642a9a60299a5c119a58109a540899f92499b4ac9a343c9a41949a51259a4d1599b0ac99482a9a481e51f00899aca09a443c9a421899a8a09a303251e80899a5249a3c289a381c9a36189a311099a0a09a2c1e9a281d9a24119a20109a1c089a19a49a143c9a12209a0cac 14 6 10 14 0 4 (i - 4160) (compactToken t) else dagLookupLinks 0xa09334364e6c74a871f0621f65bad07484e805ce0b9817204e401c60b58d6692cb0986430035b14b409525a6504a0a910d1c1a2c341128008fe09e4638906c14c8418c130065f04ba1154829844f109c093021f1c3e007a08d48190630085e08a46140226083e387c00d88190822403c2050a070c0c08006 0x9dc2189dbd949db9269d9d1a9c0ca29ce8329db4119db01052b8089dae189da9999da5949da0a29d9c9e9d688c8cc8359ce4269aec1d8938128cbc1187f00d52b4089d99959d95949d911b9d8d179d89119d85109d802b9d7c279d241f9d141b9ce01a5e940952b0089d7a189d75949d71229d6cae9d68a29cdc329d64188cb81189341052ac089d61959d5d949d591b9d55109d50a29d4c9f9d48969d10279cd8269ae81f9d440f9d400e9d3c0c5e900952a8089d39949d35109d30a89d2ca29d28a09d24969d0c265e8c089d22189d1d949d19269d151a9d11109d0cae9ae4a28cb4967dc42a9d081e9d041c9d01959cfd949cf91b9cf5109cf0a39ceca29ce89f9ce4979ce0969cdc8d9cd88c9cd41f9cd0139ccc129cc8119cc4089cc1209cb4b89cb0b89cacac9ca4a09ca0ac9cbc249c10909cba189cb5949cb1159cad109ca8aa9ca4a29ca08c9c9c326908298924128ca41187e80d52a0089c81949c99169c95149c6cad9c50ac9b888c9324358260115298089c4ca09c903c9c85949c68ad9c48ac9b848c931c359c8c1d825c115294089c89a89c852c9c44ac9c82189c7d259c64a19c40a09c78969b448c68f8359318298258115290089c54a09c743c9c72189c6d949c69159c65109c54a29b8c8c9c603268f4298264117dcc0d5288089c5d959c59949c551b9c51109c4c979c48919c448d9c408c9c3c2b9c38279c34269adc1f68f01d9c300f5e84095284089c31248248949c2c409c283482501c9c21309bfcb89bec109c19189bf8a09be8109c11189c04ac9be4109c26189c21949c1d269c191a9c0ca29c14329bf0119be010527c089c11249bf4ac9c0ca09c0a189c04a19b808c68ec359310295278089c02189bfd949bf91a9bf4959b7c8c930c3568e8295274089bf12468ecb8930cac68e4409308349bee189be9269be4a19be0a09b788c9bdc359bd8299bd4089bb0a09bcda49bacac9b88a09ba8a09ba4a09bd0949bce189bc9269bb4a19ba0a07b9c9568e035930429526c089bc61c9b98949bc12c9b94a09b5c949bbc189bb8309bb52c9b8c949bb1259bad109ba8ad9ba4aa9ba0a89b9ca29b98969b948c9b74359b902668dc1d89201286ac0d5268089b8ca09b89949b34aa9b849d9b448c9b703568d82993001d5264089b80ac9b7ca09b78109b74a09b70949b34b49b65229b491092fc29891c1e86a819525c089b6ca89b6d309b68109b65949b60a29b5c8c68d02992f01d9b58125250089b56189b519992ec11524c089b4c188914109b49949b44aa9b40a268c82992e81d9b3c0e9b380c5248089b34b49b30309b30b868c4ac92e4a09b2c349b2828771d249b25189afcac9af4a09b0ca19af0a09b20959ad88c92e0295e8008 15 6 10 14 0 5 (i - 4224) (compactToken t)))) else (if i < 4480 then (if i < 4352 then dagLookupLinks 0xa80f4c128455041a08140067e0cfc09f033d066a44d0199053202620cbc297812d0a580cac194852806423c7c28e071a0a2c244c388850e0e10340087d0cf31de01bb047210de19b8136c16d80d80dae0b446660abc415c72b024f9a9c0d321a3ca45887b40f211d833908633c9ab0e9317961f402270011 0x9fa6189d58ae9fa0949f88329f9c18775c1153780899a5187754949f98289f941c9f92189f8d269f89109cf8ae9aa09699a0949f841e9f801d9f7c119f78089778949a9c949f743c9f6d249774949f72189f6d109c54ae9f64969f6832784c297750115374089f64ac9f60b89998949f60a09f5d249f58949f54949f50189b34b49dad249ec5249f4c109d99189ec1199d95189b55109f48ad9f44a1934c295348089d90949f403c9eb5189ebca09f3c109f38b49d80949d7d189340a09348289f341c9d74b89f2c30897c289d68a09f28189eb1249f30ac7b9ca09f2e189f29269eaca19d64a09cbc959b4c8c9ea4ad9d54ac9f24a19b488c933c359f14269f04245338089e9c959d48949b408c9b182993341d5330089f26189e98a19e94a09b5c8c693435933029532c089e91249f20ac9f10249d4524932cac9f1c409f18349f16189e8ca19d40a09f10919b3c8c9f0c359f08295340089f05949f00a39e88959d3c949bbc8d9b388c9795249e1cac9e14949d58a09efc3c9f00189e10a09efd109e84a19e0ca09c74959bb88c9ef81e9ed9a89ef5149c5ca09e743c9ef01c9ee6189eb99e9ea9949eed159e18ae9cb8a29c70a19c58a09c249e69243589742a86cc259ee81e8288117de00d5308089ee6189ed19e9ea5949cb4a29c6ca19c50a09c209e9bac8c9e703289702a86c8258284117ddc0d5300089c1c909ee03c9ede189ed9949ed5229ed1109dd0969b9c8c9ecc329e7c299e6c26691c1d8280117dd80d52f4089c05249ca8a09ec81c9ec4b49ca4949c18909ec2189ebd9a9eb9949d90ae9eb4aa9b988c9e6826827c117dd40d52f0089eb09c9ca0949eac2489641c9eaa189ea5949ea1269e9d1a9d58a29e98959e94949e90929b948c9e64326914299e8c1a9e88188278117dd00d52ec089c54949e843c9e812c9e7d249c3c949c39188268947a30349e78289e76189e71949e6d269e691a9e65109cf8a29c9c969c60959c34949c14929b908c9e60299e5c1e9e581d9e54089e199d9e09949de1269dfd259ddd249dc1219d891a9d61109bb0a29e50969e4c919e48909d38359d00329d20319cfc3089601e86c0199e44129e40119e3c1052dc089e05949da51b9d851a9d79119d5d109e38a39e34979e30939e2c919b042b8cd41f895c1e87fc1b86bc199e28139e24129e200f5ea00952d8089e1e189e19949e14ae9dd0a29d588c9e10329e0c309cf82689581286b80d52d4089e09959e05949df51b9dcd1a9dbd179d75119d55109d342b9d1c279cf4268cd01f89541e87f81b86b4195e9c0952d0089e02189dfd949df9229df5109db89e9da0969d6c8c9df0329dec309cf026893c128cc01187f40d52c0089de9959de5949de1119ddd109dd8a39dd49e9dd0979dcc8c9dc8279dc4269d2c1f9d281d9d181b9cec1a9af8135e980952bc08 15 6 10 14 0 5 (i - 4288) (compactToken t) else (if i < 4416 then dagLookupLinks 0x89811302221438385870a0610141828108fe11ea4bcc27806e725bc4b6c3669cc815862ae895b86af21503a68e4c8298053002543490690091c123414584851906120813f087a10ee19cc438066b14cc298c32b98540ca02110c208641008008f04179a2f005230905108620043a186830a8a0a2c1010008 0x69d894a1181ca10924a0fc2489a81ca11520a0f83089a428a110a0a10d2ca0f418a1099ca0f018a0de188ce83569d411550c089068ac899ca0a10434a1001ca0fd9da0f994a0f526a0f11a9b4ca2a0ec29899c1da0e811555c087bcda4563424a0e52ca0d520a07818a0e122a0b09594688c937429a09c1aa07418720c1269d011550408a0d19aa0dd16a0aca194648ca09826a0702472081269cc11550008a0b998a0d894a094247bce18a0d59da0d194a0cd1a9b44a2a0c896a0c495a0c09494608ca0383590602972041269c81154f808a0bd9a55882493701d69c41154f408a0b99aa09024a0b41d69c01154f008a0b19da0ad94a0a922a058ae9f54a290542955881878701154ec089050aca0a434a0a01ca09d9da09994a09522a091149b3ca2a08c29a08811551008945d10a034ae904ca0786c96a08428a0801ea07c1c563595a0791ba07519a07110a054a39f50979b389694588ca0342ba06c1da06813a06412a06011554408a049a4a0421ca05d2ca05894a05418904829a0501154dc0890442954d408a051305ebc94a04c08a049a4a03030a04994a0451a9b34a290402969ac1154e408a0421ca02c24a02824a03d2ca03920a02430a03418936cac69a4949380349ff41ca030b869a0949ff01c902cac699c94a018349fec1ca02cac6998949fe81c8ce0b8a028ac699494a008409fe41ca024b89028ac699094a014349fe01c903caca00c349fd41ca03194a02d1aa02919a025109b30a299c89594548ca02029a0041ea000129ffc115818089381a89b2cac9b28a0a020b87f84ac698c949ff81c93819da01d94a01922a00919a01510a010a299c49594508ca00c358cdc1e69a8115edc08a0099ca00440902434a000409ffcb89020ac617c949ff8349ff59d9ff1949fed229fe91a9fe5199fe1109b2ca29fdc919fd88c9fd4359038295ebc115ed8089fd0a19fa0a09f548c7854359354295398089825259fcd199f9d189f51109798969f712499c0ac979094978c949fd0a09788949fcc249f691899b8a0977c949fada89e18b899b4a09fc8949f903c9fa5949fc5259fc1159aa8a299b0a09fbc9689942a86d4259fb81e7764115388089aa4949fb43c9fb2189fad949dd8ae9dd0a29fa8329f8c26776011537c08 15 6 10 14 0 4 (i - 4352) (compactToken t) else dagLookupLinks 0xc40b100c307081c00b000be0aec3ba06b8caa12984a40a8829e1268495163878c0a300861a1807f1df817c09ec1780dd827019b8269159c26215649521d4414b191853e20e063608c453004b822c0888a21048011e08780171c58115043c60f003c00d08244090008701040010000000 0x72381ca1f410a1f518a1e524a1f21ca1dd305f5da4a1ec24a1dd249b74a0a1e8308d001ca1e594a1e121a1dd1aa039109b70a2a1d89294a08c90cc29a1d41e7880126a341156b00890c8b86a3094a1d040a1c81c90c4ac6a2c94a1cc34a1c41ca1d1a4a1cd18a1c9a4a1c5188cfcb86a2894a1b840a1b41c90c0b86a2494a1c040a1b01c90bcb86a2094a1bc405f1c28a1ac1ca1b99da1c194a1bd1982b51099f0a1949c8c8cf82aa1ba2090b840a1b59da1b194a1ad19786510a1a89d5e148ca10d10a1a49294948c90b4297234126a1c1155b00872301090b0346a1810a1a198a1499ca15124a1941ca1a220a19028a1a194a19d1a9b6ca29094296a1411556008a1519ca19d24a19a18a1519e9090356a1011555808909124908c34a1959da19194a18ca1a1888c9b682aa17d19a17910a1709594888c937829a1681e722c126a0c11555008a17594a16ca194848ca1642a7228126a0811554c08a17d9ca186189f5cad94808c7224126a0411554008a18218a17d9e9084356a0011553c08a1799da17594a10d229b5ca290802955881869fc11553808a1719da16d949f5d1a9f58a2907c2955340890859c907834a1699da16594a16119a15d109b582aa15620a159a8a14d30a159a4a14914a15618a15199a14916a10910947c8c8cf03589b81e72201269f811553008a14da4a1499c69f494a1441ca14122a13d19a1389594788c721c1269f011552808a13598a13620a13194a12ca194748c72181269ec1155240869e494a1281c94711078789669e094a1241ea0dd94946c8c89b42aa1201d72101269dc11551c08a11d98a11e20 14 6 10 14 0 4 (i - 4416) (compactToken t))) else (if i < 4544 then dagLookupLinks 0xd90f583ca33202c60b102c307003bd0edc6aa36945a30a60b97064c48d1a24488060c57f11f037031bc16d09b406b09a4268059c16701903620988061058015e097805c094c94b212424414e8a3808e003608a8c2610902210c7c21d086c216144060c10186060014105000830104001 0xa34e1ca17524a31c30a33e1ca350a0a33830a34e18a3499ea2e926a10d109bc0aea344a294e08c91043582c01d7258126a6411560c08a3421c563430a33e1ca334307bcda4563424a3302496b9a4a1fcb8563424a339a4a33598a33114a1ecb890fcac82b8a0a32c34a32828a3241ca3219da31d94a2e51aa1f8ad9bbca297a09594dc8ca1ec35a31829a3141da31012a30c115580087bd1a8a3099c7bc9189bb4aca3043ca305a4a28d18a2f11aa2ad19a2ed1099f89594d08ca2e02689fc1e86d8197250126a601155f8089ba8a0a30124a2fd189ba4a0a2cc307be126a2f9189ba0a0a2dc326a5c1155f008a2f61ca2f1249b9c94a2d824a2c824a2eda8a2e92c9b94a0a2c430a2e418a2e1a8a2dd2ca2d9249b90a0a1e8b8a2d428a2d01ca2cd22a2c919a2c51099f49594cc8ca1e8357cbc29a2c01ea2bc1da2b812a2b411a2b008a1a518a2ad9ca2a524a2ad9ca2a83ca27e1ca2a59c89e81ca2a02490ec29a29c1155e808a29834a2941ca1f21ca290a09b8ca0a28c3082c8a082cc28a28921a27919a0d510a2549294bc8c938c297248126a541155dc08a0499aa0d194a2509e94b88ca1e4357244126a501155d808a28524a2801ca27e1ca2799ca274b4a24c90a2703ca14218a26d9aa04199a268aa94a88ca26432a1dc297240126a4c1155d408a260a0a24890a25caca25810a2559da25194a24d1aa24910a244a2a240a1a23c8ca1d83590e029a23812a2341155d0088d05a4a2309ca1d44090dc34a22c34a2281c94a510788496a2241ea21894a2101ca21494a20c1c9b80ac9b7ca0a22194a21ca290d8296a401155c808a21994a2151a9b80a290d4296a3c1155c40890d9246a3c9490d0346a3810a21194a20d1aa208a1a2048c9b782aa20012a1f21c96b5a4a1fca0a1f8249f60a098e490 14 6 10 14 0 4 (i - 4480) (compactToken t) else (if i < 4608 then dagLookupLinks 0x9d026c29a066029706581960254191123c2881e182830df467a0dd847409c046c119c565098c26109783571d5034e1930246190c33c1cc8a3200c413004bc12d08b012b04a81270c8071f047421d006c21b0068119044480f083420b082c00b002c00b00281080820006081800408004 0xa42924a424ac9c10aca3eca07b44289c00b89bf4aca414b8a22110a420296aa4115654089c04aca41c3ca41a18a415949c04a1a21c8c6aa035a410295650086aa0b8a410aca219106a9c11564808a40e18a40926a40519a215106a9811564408a4059c9c04aca4003ca3fe18a3f8326a94115640086a9c946a8c10a3f19ca3f52c6a98946a8810a3f19c9bf0ac6a94946a84107b45205f1d18911c40a3ec306a8010a3e8946a7c109118346a7810a3e8b8911440a21110a3b88ca3a812a3e618a3dd19a3d118a20d10a3e0a9a3b08ca3a412a3dd9ca3d8b49be434a3d618a3d118a3ccaaa3ac8c9be028a3a0129bdc409bd834a3ca18a209107e5096a3c08ca3c436a394125ef9a8a3c0aca39010a3bd9aa3b994a3b526a3b11aa3aca2a2048c9bd42aa3aa18a3a59ea3a126a201109bdcaea39c91a3988ca3943561a41ea39008a28518a280a0a38d24a30130a2fd18a2851897a894a280947bd5256a7411561808a38a18a385267bd125a30919a2f9186a7011561408a27d18a2ad30a2a518a3812ca13118a26d30a30124a37e18a26d267bd125a378ad94e48c725c126a6c11561008a26d98a3743ca37094a36c1c6a6894a36828a3643ca36094a35c1c7bcda4a35824a359a8a2a118a355a4a2ed24a17918a32024 14 6 10 14 0 4 (i - 4544) (compactToken t) else dagLookupLinks 0x8b91140e10641047c18f609ea0bc447394e605cc039027200e401c60b8036e86dd01ac3b406650cc515880af865e82af395a129874f109621281234744888318e489bc3348c660cc8118042e085810ac1154129844e149618f0f1c863708681894f12021d1c32206010a86130820183040582041c0020000 0xa56d94a28d10a4e09e95108c7cc035a56812a56411a560089c5caca52c3ca55c1ca54594a55925a555159f70ad9c58aca4dc9e950c8c93b435a5501e7280126af811569c08a54d9c9c44aca548a0a4d890a54618a54119a53d189f6ca19c40a0a5389695008ca5283293a829727c126af4115698089c54a0a5343c9c3ca09c392493a4ac7d4434a5301ca52e18a529109f68a19c34a0a4d49294fc8ca52429a52012a51c11a51808a515a4a512209560ac9f64ac833ca0a50c4078941ca4e524a508b8a50410a50994a25d1097b49691703583381d7890115694089170b877d0a85ec094916c40a48030833428a50594a2591097b096a50035789825a4fc08a4ee18a2511083301da4a411568c08a4f83ca4f618a24d10a4f032832c1da4a0115688089560aca4ee18a4e99ea4d926a24910a4d0aea4c4ada344a2a4e4a195208c91643583281da4b812a49c11568408a4ccaca4e03ca4de18a4d910a4c8a0a4d43293a029a49811567c08a4d110a4cca1a4c8a0a2448c939c35939829832011567808a4c594a24110a4c096915c35831c1da4bc11a4ac10567408a4c0b8a4a810944d21944920952110a23c8c915829831811567008915d30a4bcb8915440831428a4b994a23910a4b4ada4b08ca4ac34a4a81ea4a618a4a19ea49d94a49926a23510939caea494ad6b389ea4908c939436915035914c34a4842683b41e83101d830c1c5f1008a48caca4889c913c40a48994a2311091483583041d6abc115f080882f8a0836828a4501c836428a44c1c82f4a0a47440836028a4481c9c3124835c40a47c34a4441c82eca0a48494a468406b381ca4809477d01ca460406ab494830828835d30a47d249c2cb89c28ac82e81c82e4a0a45c28a4581ca47a18a47594a47126a22d10a46caea4689e94f48ca46432a4602a83b01e83001d82e01c788c126ab0115f0408836ca0a45c40a4541c77d12082dc2882d8a0a45840a45428a45218a44d9ea44994a44526a229109c2cae6b389e78a09da4408c91343583ac1e82fc1d82d41c5ec0115f000882d01ca22594a43d1076b0a296ac8c83a42a6f3c1e6f3c12a43620a38918a40ca0a3e428a408946aac94a43834a3f428a40494a3dc1ca41d30a40094a3d81ca432209c24b8a3fc94a3d41c9c1ca0a43618a43194a42c26a3f01da3d01c6aa811566008a42d9c9c14aca3f894a3cc1c 15 6 10 14 0 5 (i - 4608) (compactToken t)))))) else (if i < 5440 then (if i < 5056 then (if i < 4864 then (if i < 4736 then dagLookupLinks 0xec2bb00eb07a42e807982e507940e407900e4038c1e207784d81b408cc132c1c713142c20f002bd0ed09b306b07a90ea01a21a8029b164898d1608b8105ec67711bc86d09a446511901620984154354824e111884210dcb3508cc22c1cac11d3860512183c30b1018505040830104001 0xa69218a68d9ea33994a67926a2a1109cbcaea68835a6841da680115c4c089cb8b8a67d9c9cacac9ca8ac9ca0aca678249c9caca6743ca670aca670ac66e4a891d040a6643083c41ca5b594a1a51091c83583d01d6abc1153f0086abd19a29d10a66cada6688c91c03591bc3462941e5f3808a66494a660407bd83466e41ca65c40a660a8a65c348d0c2883c01c66e4a883bc1c7c50408d2434a6541ca65840a6501c836ca093c04078941c7c519da6599493c119a299109aaca195708c8d182a83cc1e78c01276d924a6559da65194789519a29510a64c9da6488c83c81ea4f520a644a0a64094a6383ca5dd94a2751093bc35839c1da63c11570008a638b4a4f09c8398a06b249493c04083a028a6341ca5d994a27110a4f89e95408ca46435a6301da62c12a62811a62408a6052ca5e0aca620a0a61c94a5f83ca14194953d10a618ada37ca2a614a1a6109583942972a01e6b201da60c1256f808a6083ca60618a26910a5f432838c1da6001156f4088388a06b1494839028a5fc1ca5fa18a26510a5f4aa95308ca5f01da5ec12a5e811a5e408a5d0b8a4eca8a5e19ca54d249c88b8a4e89ca5e19ca5dcb4a5cca0a5d83ca5d4a0a5b520a5d4a0a4e49ca5d2189c899e944d94a5cd26a4e516a34510a548aea2608c91a0356b1029a48c1d83841156f0086b10ac83801c919cb8a5c840a5c428a5c01ca5b126a0d110a5a8ae95248c837c1d7294126b0c1156e808a54124a5ad189c7cb8a5a4a0a5bd26a57519a53d18a0cd10a5b8ae951c8c93b82983781d7290126b081156e4089560aca5b49ca59ca0a33830a5b218a5ad269c78aea5a0969194356b041156e008a5949ca5aa189c7d9e952d94a5a526956110a538aea5a096a59c95a0c88c9190356b0029a5881d83741156dc08a0c51097c096973492956c8c728812955111944910a59897973493a2908da0c08ca59524a590a0a58c106b00aca588a0a5842483701c918cb8a584aca58040a57c28a5781c9c70b8a5759c9c64aca56c3c9c60aca5701c 14 6 10 14 0 4 (i - 4672) (compactToken t) else (if i < 4800 then dagLookupLinks 0xd60f445cf0b246c21f002be0af41bb0aec0b80edc1b216bc3ab12a81a41a8049e0a7029b0668192223c3891a1447739d816d25a4467097895d056c251292094410f08351cb482c04b002b04a81231c8c0230084220047c11d08548130848111044010d0c3010b0424207081810408004 0x9d4caca7a824a7a418a7b6189fa0a0a7243278d4115760089d4524a7b01ca7ae18a7a9229d40a0a7a432a7a011577408a79d95a79994a790a39f9c959d3c9495ac8ca7941297d5249e1cac9e18aca78c3c9e14949dd094a788309d58a0a7843ca790189e10a0a78e18a78926a785109e0ca0a7801ea779a4a77d249d38aca77a189d30a06b60115f40089d2c94a7761887719a9d2894a770326b5c115f3c089d2130a740a0a76c34a7641c9d1918a7601c9d1124a75c1c9d0ca09d08aca76e187be126a769109f98a19d04a09a3c9595a88c78c8129a3d189f94ac9a38a0a76618a76126a75d10a75895a7548c8d5c1ea739a8a2e124a751149d00aca72d94a74d25a749159f90ad9cfcac9a34a195a48ca7202aa70c29a7441ea7401da6fc12a6e81157c0089cf0a0a73e18a73994a734aa9f8c959cec9495a08ca6f812a6e411a6cc089ce8aca73094a71428a71c1c9cdcaca7101ca72e18a729269f88a19cd8a0a72495959c8ca6f412a6e011a6c8089cf8a09cd0aca6d410a72218a71d22a71910a714aaa7108c9f84299ccc289abc1d9ab811959808a70e18a70926a705109f80a19cc8a09a289595948ca70012a6d0109a29189f7cac9a24a0a70028a6fe18a6f926a6f5109abc96a6f095a6ec8c9ab41e9a201ca6ea18a6e526a6e110a6dc95a6d88ca6d41ea6d01c54a19957c194a6cca2a6c88c9f781d9cc41c9a1c11959008a674a8a6c43ca6c4b47de99da69d94a2a9109ab0a1957c8c8a2c2aa6c012a6b19ca67d24a6bca0a6bd189a0ca098e89ca6a525a6b91a98e916a35110956095a42491a1108c8a281ea6b4948a2428a64518a6b19ca6ac946b549483a028a6a81c8a20347de83ca6a4ac8a1c28a6a0948a1428a6903ca69c3ca68c2491d4b8a69840a5c428a6941c 14 6 10 14 0 4 (i - 4736) (compactToken t) else dagLookupLinks 0xa7014b0e901d104a0093c127024d43998532065834a829111182a2c1438885090221f443d847614e421bc336846c82d4159c333416488c60d822ac8f568aa911386a5c5498885390221fc23e067a08f011c08358a5d38b2212ce2484421c7a28c8b17862e0454209c3110a1f0c3a106830b8611180a60005 0xa949a8a525189e60aca945a4a9412c9e5c34a93da8a939189e58aca92c10a935a8a521189a742897d01ca931a8a51d189e60aca92c2854a61ca92924a518949e54288d68ac7c5040a91c1c93cc40a9181c7c5220a92594a92119a2d5109a70a195f08c78e0129a71249a6caca91d9da91994a57119a2d110a914a1a9108c8d642a83e01ea90e18a90994a2c91095ec8c7cc8358b082aa8fc29a8dc12a8cc11a8b408a909a8a8f028a90519a2c510a900a195e88c7cc435a8d812a8c811a8b0087cca20a8fda87cb040a8bc10a8f99da8f5948b0925a8f110a2c08c9acc299ac81d95e408a8ed9da8e994a8e519a2bd109a60a195e08ca8e012a8b8109a61249a5cac7cac40a8e034a8dd9da8d994a56919a2b9109acca2a8d4a1a8d08c9ac42a9a58286ed41ea8cd9da8c994a56519a2b510a8c4a1a8c08ca8bc2aa8b828a8b519a8b110a56095a2b08c9a541d95dc08a8259ca8ad14a74c30a89c1c9e50aca8ad9ca8a930a8a5249e4caca7483c7be126a2f9189e48a0a750326ba41157c4089fc8aca821a8a8a12ca89cac9e4434a81da89e40aca7403ca82926a81924a740a954a08c9e3c28a8999aa7c594a8951aa885159fc4ad9a50a195d88c8ac42a86e825a86c1ea8701da8681c72f4126ba01157bc08a89530a891149e34b88ac034a8641ca8919ca88d309e30b8a8881ca8859da88125a87d24a7b9109fc0ad9e2caca8789595d48ca8602aa8741e72f0126b9c1157b8089fc5a8a555989fbcb872ec28a85c1ca55598a871309e28b8a85818a7bd948ac11aa8611557c910a86cada868aca864a2a8609d9fb8359e24349a482972ec1da85c1195d0089e2130a858a0a85440a8501c9e0124a67caca2ad249dfcaca8483c9df8a0a84c3ca84cb49df0a0a84a18a7d5109fb4a19deca09ac09595c88c8a981ea84412a8112c9de918a840a0a83c94a8003ca7c2189fb1199de51895c510a838ada834a1a53ca0a83095a77435a73c3272e41e6b941da82c12579808a2f1189de0a0a73830a8281ca7c218a55521a82519a80caa9faca19ddca095b88ca7fc32a8201ea81c1da8181c72e0126b90115788089dd894a8143ca81218a80d949dd494a7f832a73426a808115784089dc918a770ac6b8494877034a8041ca80218a7fd94a7f8aa9fa8959dc49495b48ca7f429a70826a7f012a7ec11a7e8089dc0b8a7e4a0a7e0289db8a0a7e618a730326b8011577c089db4ac6b80946b7c10a7e218a71caaa7dc8c9db028a7d8129d78b8a7d0308a90287be1189d70ac9d6ca0a7d43ca7cc18a7d218a7cd269d64a0a7b9a8a2ed24a7c9149d60aca72c3ca79c24a7c525a7c1159fa4ad9d5caca7b4a195b08ca7ac26a79824a7bc1e72d4126b7811576c08a7b9949d5094a728266b7411576408 15 6 10 14 0 4 (i - 4800) (compactToken t))) else (if i < 4928 then dagLookupLinks 0xdb0b40bce0b1c7c312e4ab60ec45aa1e9459e1e64594163088619ecb741dbc56c0da82690598366018c362057845c096825809600550d4c251093c24e053414b0924247091034010f823c08e823514cc23108b442520901210c8011f047031c006431510483110444009201440308003 0xa33511a09110aa2e18a97d9ea33194aa2926a359109f10aeaa2035aa182984141daa0c11588c089f0cb89f08acaa2618aa2115a08d10aa1caeaa141eaa0011a9f808841598aa1920aa1440a9fc10aa1218a7a126aa0d15a089109f0caeaa089daa048caa0035a9fc1ea9f4085f75a4a9f834a9f410a32d11a08510984c9796248c84081e5ef594a329109848a198449596208c92043478e812a0819498491a5e59109840a284042aa32511a07d10a9f097a9ec93a9e88d5e2c8c84001ea31d11a07110983c97961c8ca9d412a31911a06d1098389796188ca9e01ea9e594a315109834a198309596148ca9e034a9d812a9b010a0699498351a77c916a9dd10982ca2a9d82aa9d594a9711ba7951aa31111a06510a9d0a3a9cc97a9c893a9c48d51048c98281ea30d11a06110a9c097a9bc93a9b88da9b48ca9b01e7bd1a8a3099ca9ad189ef4aca9603ca999a8a55ca09ef034a55924a9a028a995a8a9a9a8a9a5189eecb8a9a130a550ac9ee8409ee0ac9edd24a574aca99ca0a95c3c9ed8aca998289ed4a0a958309ecca0a93c30a9919c9c0524a9543ca9452c9ec834a43598a90c3ca9959ca43120a990a0a98c94a989a87bd19ca98998a908307bc9189eb0aca68da8a679189eacaca38198a985249ea8b8a974309ea0a0a95030a98030a978249e98aca9043ca986189e94a0a94c326bac1157e4089e90aca97c249fd0aca9003ca981a4a97d149e8caca9783ca97618a2e5109824ad9fcca19e88a097d89595f88ca97012a96c30a96da8a535189e84ac9e80ac9e7ca093c8ac7d4c34a9641c7bd1a8a969189e78aca965a8a531187a30ac83d41ca96198a52d249e74b89e6ca0a95e18a2d910a958aa95f48ca94829a93412a93011a92808a41da8a954a0a94034a94428a41e1ca42d14a951a8a94d189e64ac 14 6 10 14 0 4 (i - 4864) (compactToken t) else (if i < 4992 then dagLookupLinks 0xba06e02ab36a81a61270a9c027009a0a641960e580950648391063c28f022c48b02281880a1827d25f407b09d467309bc46c0da4369019c26509940620d8415f097035a095c355093c64d09283470d1033e18e843418c433004b43291098325047c61d08701151c48310083820428004 0xaadc10733c1c733810aaf218aa8994aaed26aae925a6a11aa361109864a9aae48caabc358b002aaae0126c0c1158b408aadc105f91306c0c947e64406c0810aada18aa8594aad525a35d107e64ad8b04a2aad08caacc12733c11962c08985894aac81c985494790494aac42879081c8d941c7c5130aac09484301c7c521caabc947e641c6bf494aab8345f9428aaa81caaa01c7de8246bf0106bec94aaac1caaba18aa8194aab51096288caab01a7900126bf8116be8105f88086bfc94aaac28aaaa18aa7d94a11910aaa48caaa0355f840858d21c6be410a115945f941d6be01158ac08aa9c94aa7030aa981c6bdc94aa9428aa901ca989a4aa8c3caa8894aa841c6bd894aa8028aa7c1c7bd5307bd130aa79247bd1a8aa799c9f30ac9240406bd410a69919a10510842c1ea5c524923c40a69519a10110aa74a15e348c8aec2884281ea69125a0f910a68d25aa7121a0f110a68919a0ed10aa6c1ea68524aa6c40aa6010a68119a0e910aa68a1aa648c8aec28aa601ea0dd94aa5c1d6bd011587c08aa5994a0b510aa54a284241e6bcc115f7808a175106bc811586808aa2c3c9f20aca9783caa282483fd20922040aa50306bc410a0ad1078ec11586008aa381c9210b8aa50a0aa4840aa403483fc28aa341c9f1cb89f18acaa3c1caa4e18aa4915a0a510aa44ae84101e6bb0115f700883fd98aa4120920c4093cc40768c1c9208b8aa3c40aa3a18a7b126aa3515a0a1109f1cae78f09daa308c921835840c1e5f6c08aa2d21a09910aa1011589808 14 6 10 14 0 4 (i - 4928) (compactToken t) else dagLookupLinks 0x990a60193164038d0e3018a0a24188060c5800dfc17f01f817d05ec2741dcc1700da0868019c165099016305881620180260018005d0d683570d542550140548212004314f073618c843200c413004b822b0ca812808a0027049421b28603160854114044c10f1014a03080810008000 0xabb59cabb130737010a13994988d1a794011736c1058e808abad30aba8186c6c10aba8a0aba440aba01ca6b0aca62118ab983cab9c3cab9cb4ab9a18a37510ab6cad964c8cab9412a37d18ab90a0ab7c28ab8c94a1f21cab801073641c736010ab9218ab8d26a37110ab888cab84126c641158e008ab8010ab612c6c64946c6010ab7e18a36d108440a9ab788cab6835ab74127364119648089a8c94988494ab701cab6c3cab681c8d7924ab6494843c1c6c4894ab5834ab4c1c6c4494839028ab481c6c4094ab5c34ab6028792494ab50287bd1a8ab61a4839130ab5d2c6c3410ab5a18839125845121ab5510ab50ad96448c7920126c3010ab4e18ab4925a12910792ca9ab448cab4194a369109880a1987c9596408c791c126c2c10ab3d11ab3910ab3497963c8c7918126c2810a1259498811aab31109878a2ab2d247348108d94406c24105f9040ab2834ab241cab2114ab219cab1d30734410ab18186c2010aa5e18a1219458d11096388c8d74367dec267914126c1c116c181058cc08ab18a0ab1440ab101ca994acab0c94ab003cab083cab08b46c10947c5040843428ab041cab0218aa8d94a3651096308c7c54358b082aaab01daafc12aaf811aaf408aaf0a0aad828aaec94aae894aad41c 14 6 10 14 0 4 (i - 4992) (compactToken t)))) else (if i < 5248 then (if i < 5120 then dagLookupLinks 0xe817307981c81e017003783b81dc06e03605ac1d40ea03501906c60e3030857c2be05e06f01741b80da0ac055c1aa1550278d3819a0cd02681340980ca0a4052008e0c40e2010828013725988a4a52028054009434221824c0048624011047843421808810382007 0xac3c28ac481cac44acac448cac4114ac3ca8ac38acac389cac309cac2030ac349cac2d14ac3116ac2d10ac2896ac1c26ac141eac1008ac2514ac2120ac1c9cac1920ac1424ac1024ac0c28abf834ac0894abf434ac08a0abf034abecacac0520abf824ac0116abfd15abf826abf41dabf011abec08abe834abe834a645249a98ac738c109268406c9810abe494abe530a98d24a6ad1898589484301c73881c73841098599daa9d94a6b51aabe08c93f4358b1c2aabdc126c941158f4088c49306c949480d4406c901084319daa9994abd8ad93e8a2abd49dabd08c9ad429abcc12738811965c086c88106bfc9484342879081ca9219c83a124a439206c841084359daa9594abc919abc515abc1109ad0a196588c7948126c801079099daa9194a6a919a14510abbc9dabb88ca621307bd130aa79249a8cb8737c106c7c10a13d94abac1d6c781158f008abb514a1f194a13110988ca196548c7378126c741158ec08 13 6 10 14 0 4 (i - 5056) (compactToken t) else (if i < 5184 then dagLookupLinks 0xa00a009c19819029009009008c18818418017c17817807417407407407407017007007007007007006c16c06426406015c15c05c05425014824023c13813412c22c02c02c02812412402402402402402401c21c01c01421400c2081002000000 0xac7c34ac84acac8198ac7834ac7c9cac7834ac7808ac7834ac7524ac7198ac6114ac0c08ac6d20ac689cac0408ac6d20ac6d98ac689cac0008abfc08ac6914abf808ac6514abf408abec08ac60a0abe808ac349cac5024ac5d20ac5d98ac2094ac581cac5920ac549cac5094ac341cac349cac4ca0ac1810 12 6 10 14 0 2 (i - 5120) (compactToken t) else dagLookupLinks 0x8818418017c17817807807807807807417407407407407016c16815845805805805805805805415405015005005005005005004c14814804804414014004003c13423403012c12812802021c1181102100100100100082080080080002000000 0xacb428acb01cacac28aca81caca41cac7808aca81caca41cacb598acb115acad10aca829aca408aca19caca114ac9d24ac9d18ac9828ac941cac941cac9998ac94acac901cac8c28ac8828ac908cac8c12ac8810ac90acac8d24ac881cac848cac7412ac808cac7012 12 6 10 14 0 3 (i - 5184) (compactToken t))) else (if i < 5312 then dagLookupLinks 0xd626a074839c2cc0e40ac975449c3cb0e28cf877423a01b86bc85c0ad05506a024432104f847423611a04c825c22c08e206042c11600a044822010a1850028010108003041800c006003001800c00408200100080020800400000000000000000000000000000000 0xadd110adcc8cad7012acc408adc920adc520adc198adbc10adb810ad5428adb41cada594ad90a1ad8c8cad502aad6429ad4c28adb01eadac1dada81cad3012ad2008ada598ad78acad48a0ada00cad8910ad80a1ad74a0ad2c96ad1c8cad9c29ad980dad9598ad9120ad7034ad8d15ad8910ad7ca1ad6ca0ad4096ad188cad8515ad8110ad7c8cad601ead3c1aad3812ad2408ad788dad748cad7013ad6c08ad6998ad6520ad6034ad5d15ad5910ad549ead509dad4c9cad488cad441aad4008ad3cacad3834ad3510ad309dad2c8cad28a8ad2434ad2115ad1d10ad188cad1425ad101ead0c12ad041cad0998ad0434acfc30ace01cad0090acdc28acd828acd41cacfd98acf81cacf598acf116aced15ace914ace510ace09eacdc8cacd80dacd408acd094accc1cacd0acacccacacc410acc01cacc920acc434acc024acbcacacbc8cacb81cacb81cacb834 13 6 10 14 0 4 (i - 5248) (compactToken t) else (if i < 5376 then dagLookupLinks 0xb20d70ab815c0ae05702b815c0ae05606b01580ac05602a834c29e24e067013809c04d066032c1940c70e3030457c1bd05d84e426e13509a80d016412e11682b405a02c05486a014e0a605282940480a3051028413c19c08d0464130096089862891010608186003 0xae3998ae3598ae1c1cae1808ae201cae3198ae1c10ae2d15ae2910ae241eae2008ae1c1cae1808ac349cae1834ae041cae0094acb41cac9810ac9410ae08acae14a0ad9034ae1028acb010ae0d24adfc34acac1cacb810ae0d10ad701eae0920adf834adf434ae0410ae0198adf034adf41cadd598adf010ad8515adfd10adf81eadf408adf01cad7c28adcc1dad6c1cacbc08ad3810ad3494ad2828ad241cad1828ad1428ad0c10adbc1cacfc94adec28ade81caded20acf810ade998adb81cad941cad7010addd20acf010adc8acade4a0acec10add910ade0a2adc496adc08cad901ead0812acf411ace810acc808add124ace41caddd98ace010add998adcd24acdc1cadd598ad0410acd00c 13 6 10 14 0 4 (i - 5312) (compactToken t) else dagLookupLinks 0x9009009009008c18c08818418408408408017c17c07c07c07c07c07c07427016435835414c24814414404404404013823803803803803803803803803803803803803803803803803803803803803022c1203143101082041040001000000000 0xae6418ae64a0ae64acae6198ae5198ae5118ae60a0ae6198ae5d24ae4c94add428ae54acae58a0ad841cadfc28ae5520adf810adf41cae50a8ae5198ae4d98adf01cae3918ae48a0ae4998ae4524ae3494ae3028ae3cacae40a0ae2c1cae2828ae3d20ae2410ae201cae38a8 12 6 10 14 0 2 (i - 5376) (compactToken t))))) else (if i < 5824 then (if i < 5632 then (if i < 5504 then dagLookupLinks 0x809824090040100401004010040100401004010040100401004010040100401004010040100400c130081104401004010040100401004010001000000000000000000000000000000000000000000000 0xae7120ae6cacae6ca0acc410ae6894acc01cabf808abf008abec08abe808 10 6 10 14 0 2 (i - 5440) (compactToken t) else (if i < 5568 then dagLookupLinks 0x9c09c09c09819809419019009009009008c17c47c07c07c07817417016c16426014c54813c33c03813803803803412c22812802412402402012001c11c01c01c01c01c01c01c01c01c01c01c01c01811801801801801411401401011000c1003 0xae94a8ae8894ae9920ae3830ae9510ae908cae841aac2008ae9598acf81cae9120acf428ae3430acf01cacec1cae8c8cae001dace81cae800eac1808ace428ae8d98ae8894acd41cae84a8ae8598ae8198ae7c1cae7c1cac349cacd01caccc1cae6c94ae6894ae7894ae7920ae7124ae74a0acc81c 12 6 10 14 0 3 (i - 5504) (compactToken t) else dagLookupLinks 0x9604a06483240900c7063031028414105e0aec1701b609a82d016413105784ac452128052868c24019e08e826052e09508a0250026092048824011e08e046823011608a0448220110006083001410808400200100060810808004002001000800010000000000000 0xadd028adc81cadc028adbc1cadb81cae4030adb410ae559cadb010adac1caead10aeb026ae1411ada810ac4808ae101caead24ae70a0ada428ae6894ada01cad9c28aea524aea8a0ad9828ad8028ae6c94ad781caea495ae0c1dad741cac4408ae58acad681cad641cae5998ae5520ad6010ae5514ad5c10aea198ad5894ae881cae3c30ad5410ad5010aea194ae9c26ae0811ad4c10ac3c08ad481cae9d20ad4410ad3c1cad2828ad241cad201cad1c28ad1428ad1010ae041cad941cad901cad7010ae6118ae5d24ae6120ae50a8ae6198ae5d98ad0828ae4d98ad041cae5090 13 6 10 14 0 3 (i - 5568) (compactToken t))) else (if i < 5696 then dagLookupLinks 0xa81502a0540a81502a0540a0340260cc0981302604c098130240c8088310200c008010020040080100200400801002004008010020040080100200400800f05e0381508a0140241480804e09c0380700e018128230860003 0xaec998aec810aec520aec524aec518ae5118ae4830aec110ae788caebc1aac5808aec198aebd98ae9094ae4430ade41caeb8acade01cae748caeb426ac4c08 11 6 10 14 0 3 (i - 5632) (compactToken t) else (if i < 5760 then dagLookupLinks 0xa0280a028090640902409020180200705c0701c0701c07018160180601806014140500401004010040100304c03008110440004000000000000000000000000000000000000000000000000000000000 0xaed41caedc94aedd98aed998aed410aed41caed01caed094aecc1caecc28 10 6 10 14 0 1 (i - 5696) (compactToken t) else dagLookupLinks 0xc8590300e00c0160a81500983302604c098120620c4088110200b82700e01c0380700e01a0b01600c0180300600b05602c0484708c0980300600c01803002104004108010020040080100008000000000000000000000000 0xaef894af001caf0094aef494aefc28aefd24aef010aec998aef80caef894aef40caef524aef028aeeca0aeec1caec998aec998aee920aee99caec924aec998aee594aee110aed88cac5c08aee198aec998 11 6 10 14 0 3 (i - 5760) (compactToken t)))) else (if i < 6016 then (if i < 5888 then dagLookupLinks 0xa8340660c819012024048090110600bc1702d05a0340680d01a0340680d01a02c2502a0140241402608618c0180300600c018020420840080100200400020000000000000000000000000000000000000000000000000000 0xaf2c30af2ca0af28a0af24acaf201caf1c1caf28a8ae50a8af2520af1c94af201caf1c0caf141caf1998af1598af109caf0c34af0828af0410af0998af0998af0598 11 6 10 14 0 2 (i - 5824) (compactToken t) else (if i < 5952 then dagLookupLinks 0xf03c0f0381e0380e0380e0341c0700c0300c02c1b0281a028090601705c0701c0701c0701c070181601806018060180601806018050540501405014050101401004010040100304c0204802008000800 0xaf4d98af4828af4924af4598af3808af4120af3c9caf3834af0d98af3598abe834af3008af3008af2c34aeec10 10 6 10 14 0 2 (i - 5888) (compactToken t) else dagLookupLinks 0xe87d03a0740d85b03606c0d81b03606c0d03a0320e01b83702e05c0b81702c0d41a81501e3381700c0980300600b056028150080900200400800e09813005048090020020840080100200400801002004008010020020801 0xaf8598ae1828af3810af6598aed41caf4598af80a0af801caf2c1caf7d98af7d98af7919af7510af6895af5c8caf4c1daf4008af7598af7124af6494af6d98af6998af6598af501caf5894af6198af5d20af5998af5515af3808af5010af501c 11 6 10 14 0 3 (i - 5952) (compactToken t))) else (if i < 6144 then (if i < 6080 then dagLookupLinks 0x9409018828808418018008008007c17c07c07c07c07817807807417016c16816026006005825805804c34814023c13813803803803803803413013003002c12c02c02c02c02812802802412401c2181180180180180180141140101043001000 0xaf6028af5828aedc10af541caed810aec810aeec1caf9c94afb0a0af9894afb094afa8acafaca0afa920afa01cad8598afa424afa01caf9ca0af9998aed41caf941caf9418af4828af4828af9198af4428af341caf848caf1812af9124af8d20af1410af88a8af3c28af1010af8920 12 6 10 14 0 2 (i - 6016) (compactToken t) else dagLookupLinks 0xf03e03c0741e03c03806c1d81a0740680d01a0320e01b83702e0581b0150680c8288300600400801001e0bc0780e05c0341680d01a0340680d0180ac150290500982300504a0140280500808820040000000000000000000 0xafc034afc010afc01cafc0a0afbca0afbc1caf801caeec1cafbc1cafbc34afbca0afb828aee810afb924aee410aee010afb410afb520af7028afb0a0afac94afa894afa41cae5520afa010af241caf9ca0af8034aeec10af98a0af6428 11 6 10 14 0 2 (i - 6080) (compactToken t)) else (if i < 6208 then dagLookupLinks 0x8403f0df02f417613b01d80ec0740b809b82d816a0b405982c42600b001782b815a0ab09502a41500a0210007c13c09c08d826c03409904c025822811400a004822208f087023801c0052428010108003041800c0060020410008004002001000800400104002000 0xb02c94b03834b03c24b038a0b03428b02c94aeec1cb03094b03114b02c0cb02ca0b02834b028a0aeeca0b01834b01434b02428b02028b0081cb0041cb00010b01524b02518b01c28b02124b01c34b01994b0151ab01119b00d10b00891b0048cb00019aff008affcacaffd24affd24aff818aff410aff01cafe41cafe028afdc34afe828afec9cafd428af1834afcc10afc810afdcacafe8a0afd4a0aeed94afe519afe110afdca2afd89dafd496afd08cafcc0dafc808afc434afc41cafc4a0aeeca0afbc28 13 6 10 14 0 4 (i - 6144) (compactToken t) else dagLookupLinks 0xc206103003800be0da16c05486a014822383142880c011f82dc86c0b01948ea405202901402a005002801400a004e0a7013029804c02601282901460a205082840400a000f827813a09c04d825462a0140498248122090047823811810c005822421008800382007 0xb07828b0301cb0f594b0d48cb0c426b0ac25afe008b110a8b10c30b10994b1049eb0d08cb10026b0fc25afd408b0f828b0c018b0f594b0f11aaeed10b0cc8cb0682ab0ec1eb0e819afd008b06428b0e090b0e424b0e118b0d910b0dc8cb03c0dafcc08b0d890aeed94b0d510b0d096b0cc8cb0601eb0bc0eb0a80dafc808b0c834b0c594b0c110b0bc8cb0b82ab0b429b0b008b0ad94b0a910aff88cb0a42ab0a029b03c1ab09c08aeeca0b098a8b09520b090a0b08ca0b08920b07428b0841cb0641cb06010b0801cb0781cb07d20b07828b07594b0709eb06c9db0688cb0641db06008b034a0b03514b05c34b05ca0aeed18b0501cb0441cb04c34b05828b04010b04cacb058a0b0541cb05434b05194b04d1ab04910b0448cb0402ab00019aff408 13 6 10 14 0 4 (i - 6208) (compactToken t)))))))) else (if i < 9408 then (if i < 7808 then (if i < 7040 then (if i < 6656 then (if i < 6464 then (if i < 6336 then dagLookupLinks 0xd83a0740641b85702e05c0b8121620c01800f05a1340602c0180300600c0180300600b0540a80500a0140280500a0140241402800e09c0380700e01c0380700e0181282404800c1180300600c00841002004000200000000 0xb13ca0b0d81cb03c10af1834afcc10b09910b13895b1348cb13012afec08b12c30b1281cb12494b124a8b12030aeeca0b0e4a0b0e094b0d894b0d4a0b0d0acb0d0a0b11c28b118a0b11430b0e118aeeca0b03428 11 6 10 14 0 3 (i - 6272) (compactToken t) else (if i < 6400 then dagLookupLinks 0xd80d41d40d01c04bc1b81b80b41b40b01b00a82a41a019c19819418838808028007c17c07c07c07c07817807807416c26816025c15815805805415015005004c14814414014004003c13813803413403401871801411011000c1081080041001 0xb1841cb1801cb18d19b18910b1848cb18008b1781cb17c28af8434b0dc1cb17918b03c28b17cacafcc10b0dc1cb1708cb17890b17918b174acb03c28b1708cafcc12b16834b14028b16034b0e028aeec1cb15c28b15834b0e410b15434b16c34b15028b14c34b14834af90acb14428b15028b164acb16914b15c94b16594b16110b15c8cb1502ab1581ab15419b14408b1501cb14c1cb14828b1441cb14024b13c34 12 6 10 14 0 3 (i - 6336) (compactToken t) else dagLookupLinks 0xa8340680500a0140280500a0140280500a01402804c198130240c8090120220c01704e01a0b40680c0580300600b056028150090500a00400704e01c0380604c0180300600c0180300600c0141280404608c008400400000 0xb15428b1a024b15010b19028b19ca0b14c1cb19cacb19810b19828b1481cb19428b14410b194a0aee41cb1401cb19034b1901cb18c1cb1881caf3434b18010b13c1c 11 6 10 14 0 2 (i - 6400) (compactToken t))) else (if i < 6528 then dagLookupLinks 0xd03a0340641a8940660cc0981302604c098130240c809012024048090120240441802f05c0b41602c0180300600c01802c1502a0120a4040280100200304600a094020240080100200400801002004008010018220440002 0xb1c810b1c410b1a88cb1c02ab1bc12b1b810b1b410b1b010afe810afe410afe010afdc10afd810afd410afd010b1ad18b1ad24b1a428b1a824af9198b1941cb1a408b1a428b1641cb1601cb1581cb1a010 11 6 10 14 0 3 (i - 6464) (compactToken t) else (if i < 6592 then dagLookupLinks 0x9c19819419408c28c08427c27427016c16816416015c15c05815805415014c14c04424404404404403c23c03c03c03813413403403403403403403012c12c02812802411c21811410c20c00c00c0081080080080080080080080041040001000 0xb20c94b208a0b204a0b20094b0201cb20124b1fc9cb1f8acb1e810b1f894b01c1cb0181cb0141cb0101cb00c1cb1f0a0b1f41cb1f0a0b00028b1eca8b1e828b1e894b0341cb1e434b1e01caffc1caff81cb1d524b1dca0b1d894b1d494b1dd24b1d894b1d094aff410b1d4acb1d0a0aff010b1cc1cb1cd24 12 6 10 14 0 2 (i - 6528) (compactToken t) else dagLookupLinks 0xa82a41a019c19819419408c28c08c08818808807067007007007006826416405c25c05c05c05c05c05c05c05c05c05c05815805805805805804844804804804804414013c13423403012822412402402402011431010c10c0081080002000000 0xb234a0b24428b0541cb0501cb04c1cb0481cb240a0b240a0b04010b238a0b23d94b23910b1d08cb19c29b23426aecc08b19cacb19834b2249cb22090b2301cb0301cb22118b218acb22c28b22810b1f094b20cacb208acb204acb02c10b22514b214a0b22030b200a0b21cacb21494b21830b0241cb21518b1f8a0b21030b20494b0281c 12 6 10 14 0 3 (i - 6592) (compactToken t)))) else (if i < 6848 then (if i < 6720 then dagLookupLinks 0xd05906634c0981302604c0981302604c098130260481901202404809012024048090120220c0180100200400801001e0bc0702e01c0380700e01a0b01600c0180300600c0160ac0580a0520a404023146004200200000000 0xb268a0b06810b07810b27994b27510b27092b26c91b2688caed408b2641cb1f4a0b0341cb05c1cb2601cb25cacb254acb24094b25828b25124b0581cb25594b25110b1d88cb24c1aaed008b24d18b2481cb23ca0 11 6 10 14 0 3 (i - 6656) (compactToken t) else (if i < 6784 then dagLookupLinks 0xc0180300600c01802e0d81b01602c0580b01602c0580b01602c0580b01602c0580b01602c0580b01506a0540a0340260c8188310220401782f01e03c0780f01a1340680d01a0340584a0520a40402800e098130040841002 0xb1a88cb28c1cb0901cb08c1cb0881cb28890b28918b28518b28524b280a0b08410b27ca0b08010b278a0b274a0b28094b27c94b07c10b274acb07410b270a0b07010b26cacb06c10 11 6 10 14 0 2 (i - 6720) (compactToken t) else dagLookupLinks 0xf83d0b80ec1d81a0720dc2b0350680cc190310600b82700d0580a824829012024048090120240384604a09402805008090018220440041080100200400801002004008010020040080100008000000000000000000000000 0xb278acb2a918b268a0b0c81cb0c41cb0c01cb2a4a0b2a4a0b0b810b0b41cb0b010b0ac28b28918b0a41cb0a028b09c1cb1a034b0e41cb0e01cb16c1cb2a028b29c1cb2981cb29918b29ca8b29918aeec94b29118b2941cb0941cb29118aeec1c 11 6 10 14 0 2 (i - 6784) (compactToken t))) else (if i < 6912 then dagLookupLinks 0xf81d0ba0740c89806e0d81a8350280d00a0140280500a01402805009832064044188100600400801002004008010020040080100200400782e05c0380700e01c0380682d0180b00582a0520a01382604a090110420020801 0xb2c028aee41cb2c194b2b510b2bc8cb1b008aec998aee41cb2b81cb2b41cb2b01cb11c1cb29118b2ad24b2a8a0b1141cb1101cb1181cb25c94b10c1cb1101cb10828b1001cb0fc28b1041cb0f810b0f41cb2a918b0f01cb0ec10b0e828 11 6 10 14 0 3 (i - 6848) (compactToken t) else (if i < 6976 then dagLookupLinks 0xec0e81e80e80e41e40e01dc1d81d41d40d01d00d00d00d00d00cc1cc0c81c80c80c80c80c80c80c80c80c80c02a08a009c19c09c09819419409019009008c18c08c08818417c27817416834c73461c61c01c01c00c4081041040040040040001 0xb3189cb3159cb310acb30ca0b308acb304acb300acb2fc1cb2fca0b110a0b2a09cb12519b2b910b2f895b2f491b2f08cb2641db25819b1c808b2ec1cb2ecacb12c1cb2e8a8b1281cb2e028b1041cb2e428b2e81cb2d81cb2d428b2e920b104acb2e4a8b2e194b104a1b1389db2dc8cb2d829b2d425b1c408b2d110b2948cb22819b23011b22c0db1bc08b2cc8db2c88cb23013b2c40fb1e009b1b808b2b194b28d10aec88cb1b408b1201cb1241cb1241c 12 6 10 14 0 4 (i - 6912) (compactToken t) else dagLookupLinks 0xe00dc1d81d80d41d40d01d00d00d00cc1c81c80c80c80c80c41c40c01c00c00c00c00bc1bc0bc0bc0b81b80b80b80b80b80b80b80b80b41ac2ac0ac0a81a029829419018c18818418017c178148c4023c13c03423403012c12422011c1181006 0xb374acb37598b384acac7518b38120b37c34b37828b378a0b37434b3709cb36c34b36ca0b33c10b36428b33834b33428b3689cb35834b3541cb35034b34c28b34434b34034b33c34b36518b33028b36194b35d1ab33919b35910b3549db35095b34c8cb34826b3441eb34019b33c12b32408b3399cb33524b33034b32c18b3280cac7434b32d24b32924b32428b3219cb30c28b3041cb32110b31491b3108cb31c2ab3081eb30008 12 6 10 14 0 4 (i - 6976) (compactToken t))))) else (if i < 7424 then (if i < 7232 then (if i < 7104 then dagLookupLinks 0xb80b80b80b80a84a41a019827c77c07817807027007006c16c06c06c06816806416406406015c15c05815415405014c14424013c13813411481401011001001001000c10c00c00c00c00c00c0081080080080080080080080041001000000000 0xb38d10b3ec8cb3e812b31808b3e430b3e030b3709cb36890b3e194b3dd15b3c110b3bca2b3888cb3680dac7408b3dc30b3d998b3d514b3d19cb3cd18b3cd9cb3c894b3c598b3c018b390a0b3b824b3b424b3b030b3bc18b3ac30b3a824b3b924b37434b3b519b3b110b3ac95b3a88cb34829b3a41eb3a01db39c08b39830b39434b39030b38ca8b38818 12 6 10 14 0 4 (i - 7040) (compactToken t) else (if i < 7168 then dagLookupLinks 0xe03b0760681c83806e0d81a83502a0501a0140260cc0981302604c090320220c01801001822c1580b0160281500a0140280500a0120a404809012020140080100200382700e0181300600a09402804048008210010420001 0xb30c10b41c10b41924b41d24b41924b30810b414a0b41124b41110b30410b30010b40cacb40924b40c95b4088cb4041aac0c08ac84acb404acac5d20b3fc1cb40028b3fc28b4019cb3fc34b3d59cb3f8acb3f4a0b3f030 11 6 10 14 0 3 (i - 7104) (compactToken t) else dagLookupLinks 0x8408407837417016c16816025c15c05815414c24814414013c13c03c03c03c03c03c03c03c03813803803803803803803803803803803803803412c2281241240240183102100100100100100100100100100100082041040040040001000000 0xb36918b43434b3701cb43034b3641cb3601cb35c1cb4349cb3581cb36c1cb34894b34410b340a0b43028b33c10b3381cb3341cb3301cb3741cb42c34b41434b4281cac8434b42894b32894b42428b32c10b42524b32410b4088cb32012b31c10b42010 12 6 10 14 0 2 (i - 7168) (compactToken t))) else (if i < 7296 then dagLookupLinks 0xc0180300600c01802e0dc0b81702e05c0b03602c0580a8350280d00a0140260c81804f05c0b41680d01a0301582a0540241480805001c1380700e0181282500a014020240060803000000000000000000000000000000000 0xb3741cb3841cb4541cb454acb44418b42d9cb45094b44c1cb45094b44c94b38010b4488cb41494b37c10b44428b44010b44034ac8494b43c34b43924b3781cb43d94b43910b4288c 11 6 10 14 0 2 (i - 7232) (compactToken t) else (if i < 7360 then dagLookupLinks 0x88310200c00800f05e03c0780e05c0302600c0180300600c01802c1502a0140280500a0120a40480805001c1380700e01c0380700e01c0380604c0180300600c0180300600c0180300600c0141280500a010118230060003 0xb39c10b46d24b46428b4689cb46994b41408b39894b3941cb46518b39094b46518b38894b4601cb45c90b4589cb45d19b45910ac8408 11 6 10 14 0 2 (i - 7296) (compactToken t) else dagLookupLinks 0x88110200c0080100200400782f01e03c0780f01e03c0780f01e03c0780f01e03c0780f01e03c0780f01e03c0702e01c02c3502a0140280500a0140280500a0120a4048090120240480900c19803005048090018220420801 0xb4749cb47124b3f428b46110b3f496b42008b3f094b3e494b45910b3e096b42c08b3bc94b3b894b3b494b3b094b3a410b3a094 11 6 10 14 0 2 (i - 7360) (compactToken t)))) else (if i < 7616 then (if i < 7488 then dagLookupLinks 0x8003f05f02f417a03d01b0ecc3640b009782b035802c01504a804c21f1cf027023609a04d006413201900c806403009800b825c02e01700a8454028093049024801e18e047003801c00e007003411808b04502241100870430214108084002001000800208004000 0xb4e4a0b4fc34b4e010b4f994b4f515b4f110b4eca2b4e88cb4e40db4e008b4d510b4cc8cb4c01eb4b41cb4dd94b4c88cb4b01cb4d919b4d510b4c48cb4aca0b4d034b4cd10b4c896b4c48cb4a812b4c194b4bd15b4b910b4b4a2b4b08cb4ac0db4a808b0001cb4a434b03010b0301cb03410b4a41cb48094b4a0a8b49c34b49810b49824b49434b49120b02c94b48c34aeec10b48ca0b48834b488a0aeed18b48434b484a0b48024b47c34b47ca0aeeca0b478a0b47434b3701cb47028b32c10 13 6 10 14 0 3 (i - 7424) (compactToken t) else (if i < 7552 then dagLookupLinks 0xa80a80a80a80a80a80a80a80a80a80a80a80a41a40a40a40a40a40a40a40a40a40a01a00a00a00a009c19428c28818418018008007827807417017007007006826806025435015004c14424013823803022822411c21c01420c2081041001000 0xb4a41cb53010b53034b52d18b52828b52d24b5241cb52518b528acb52490b51d18b520acb51c90b50834b50ca0b4fc28b51834b4cc1cb51434b4c828b5041cac8034b4f81cb4f428b5101cb4f01cb4ec34b50028b50cacb4e410ac7034b4e010b5001cb50994b5048cb4c8a0b50494b4ecacb500a0b4f81cb4ec1cb4e81c 12 6 10 14 0 2 (i - 7488) (compactToken t) else dagLookupLinks 0xc00c00c00bc1bc0b81b41b40b40ac2ac0a81a80a41a01a00a009c19c09c09819809419019009009009009009009008c18428017c17426c26c06816415c258128c2022002001821021000c10c00c00c0081080080080080080041001000000000 0xb588acb584acb58124b57ca0b37410b57cacb56c9cb5781cb56890b56490b574acb4801cb570acb5709cb50c24b56d14b560a0b540acb53ca0b554acb56824b55094b54cacb5659cb548a0b56118b55d94b5591ab54119b55510b5509db54c95b5488cb54426b5301eb52c19b33c12aef008b5419cb53d24b538acb02c10b53894b47c1cb538a0b4781cb534acb53520 12 6 10 14 0 4 (i - 7552) (compactToken t))) else (if i < 7680 then dagLookupLinks 0xa80a80a80a80a80a80a80a80a419c29c09819028c18818417837807417016c16c06c06c06c06816806806806416406406016006006005c15815415014c14814414014003c13c03812c32c02812802412402012001c11811411010c1081041001 0xb5ccacb57118b5cca0b5c8acb56918b5c4acb56094b55c94b55894b5c8a0b55494b5c424b54494b54094b53c94b598a0b5c01cb59494b5b918b5a49cb5bca8b5b890b5b494b5b01cb5ac90b5ad18b5a8a0b59c94b5a594b5a0a2aef808b59ca0b59894b598a0b59494b594acb5901cb58c34b57c94b58894b58094b4881c 12 6 10 14 0 2 (i - 7616) (compactToken t) else (if i < 7744 then dagLookupLinks 0xb81702e05c0b81702e0581a8350280d0098320620c01800f05e0381700e01c0380700d0580b00600c0180300600c0180300600c0180300600c0160ac0580b0160281500a01011c1380700c09803002104004108010020001 0xb5bd18b5b918b5b4a0b5b028b57494b58c28b4a028b49c1cb5ad18b4981cb4941cb4901cb5a8a0b5a524b5d8acb5a094b5d524b5d994b5d510b5d096af0008b5d094b59ca0 11 6 10 14 0 3 (i - 7680) (compactToken t) else dagLookupLinks 0xd0340d0340d0340d0340d0301c0300c02c1b02c0b02c0b02c0b02c0b02c0b02c0b02c0b02c0b02428060080200705c0701c0701c0701c06058060180601806018060141404c100c00000000000000000 0xaf8d20b5ec1cb5ec34aeec10b5eca0b5e914b59028b5e41cb5e434b5781cb5e110b5c08cb5dc1e 10 6 10 14 0 2 (i - 7744) (compactToken t)))))) else (if i < 8576 then (if i < 8192 then (if i < 8000 then (if i < 7872 then dagLookupLinks 0xe070381c0e070381c0e070381c0e070381c0e070381c0e070381c0c0e030180c06030180c06030180c06030141a05028140a05020300804018281402010080209008001000000000 0xb5f81cb5f4a0b5f094b5f494b5f4a0b5f0a0b5f0a0 9 6 10 14 0 1 (i - 7808) (compactToken t) else (if i < 7936 then dagLookupLinks 0xa0140280500a0130640c418811022044080300200400800f05c0b41602b04c2941280500a0140280500a0140280500a0140280500a014020240080100200400608c0180300600c0180300600c01802044008008200400000 0xb614acb60c94b604a0b600a0b5fc94b610acb60894b604a0b60094b61594b61110b60ca2b60896b6048cb600a0af801caf80a0b5fca0b5fc94b5fca0 11 6 10 14 0 3 (i - 7872) (compactToken t) else dagLookupLinks 0xe070381c0e070381c0c0e030180c06030180a0d0281018040201008040201008040182c0602050080402010080402010041201008040201008040201008040201008040201000200 0xb62520b62010b62028afc410b61d14b6181cb6181c 9 6 10 14 0 1 (i - 7936) (compactToken t))) else (if i < 8064 then dagLookupLinks 0xa03306213c2780f01c0b41680b0960281482708c0941280404410801002004008010020040080100200400801002004008010020040080100200400801001042004008010020040080100008000000000000000000000000 0xb63034b62c34b63094b62c1cb61834b5f810b61428b61028b60834b6281cb5f428b62894b608a0b62894b5fc1cb62434b5ec10b61c34b5e810b5f4a0b5f4a0 11 6 10 14 0 2 (i - 8000) (compactToken t) else (if i < 8128 then dagLookupLinks 0xe42e01e00e00dc1d42cc2cc0c81c80c41c40c40c40c40c01bc1b81b41b01b00b00ac1a429c29819028c18818027c17817415485405405405405405405405405405405405405405015005004c14814413c23813023002822412401c2142101004 0xb48c34afbc28afbca0b6ad9cb6a918b6a428b6a198b69c9cb69998b630a0b48c34af80a0b694a0b690a0b68d20b6601cb68918b65c28b67430b6841cb6801cb67d14b67890b63410b64810b67520b6701cb66c1cb66920b66520b66119b65d10b6589eb6549db6509cb64c8cb6340db64808b64520b64010b13c10af80a0b64034aeec10b640a0af6034b63c1cb63028b62c10b63410b63c28b0d810b63828b0dc10b63428b63d10b6388cb63011b63408 12 6 10 14 0 4 (i - 8064) (compactToken t) else dagLookupLinks 0x8e047023811818c04409f8af817813a09a0ccc1640b105880c0154329054028864402201082840400a0010008003a19d00e807403809b04d026413009704b025802c01504a024c12408b1c580281120880440020010008004001820a085002020c10600204082001 0xb75810b6d434b75418b73d94b72c8cb71c26b7501ab65c08b74c30b74894b7441cb74028b71818b73d94af8110b7288cb6c82ab7381eb64c08b06428b73410b73024b63c90af8194b72d10b7288cb6c41eb7140eb64808b72598b72034b71d94b71910b7148cb7102ab70c29b70808af80a0b70518b70120b6fd14b6f890b6f4a0b6f0a0b6ed20b6d828b6d428b6e81cb6e490b6c410b6e01cb6dd20b06428b6d994b6d510b6d09eb6cc9db6c88cb0641db6c408b6c028b6c0a0b6c118b6bca0b6b810b6b598b6b034b6b0a0af8118b4a494b4a514 13 6 10 14 0 3 (i - 8128) (compactToken t)))) else (if i < 8384 then (if i < 8256 then dagLookupLinks 0xe40e40e40dc2d81d41d40c44c01c00c00bc1b81b41b40a449c29c09c09819419018047c17c06856806806416015c15c05c05c05c05c05815805415405014824804023c13c03c03813413403012822801450c2081080080080002000000000000 0xb79520b79034b7901cb754a0b77d10b7048cb6ac11b68808b750acb748a0af8118b75c28b78d10b7788cb6a81db68008b6a8a0b6a410af80a0b78520b78920b77510b6fc8cb6a011b67c08b78998b78594b6f910b6e42ab69c1db67808b78114b734a0b730a0b78120b63094b63c94b77d18b72ca0af6124b77894b77514af80a0b758a0b76894b770acb76494b76d10b76891b7648cb6bc1db66c08b6bca0b6b828b760a0b74894b75c1c 12 6 10 14 0 3 (i - 8192) (compactToken t) else (if i < 8320 then dagLookupLinks 0x981ca0a4832018c14506107080820c005f82f427613a05c82e406e13605a82d015a3ac05582a42500a60928290148023051028414202004f827423611908b845422a01500a024c12409104880401200100050c28014009043841810c006002821010608204082001 0xb53894b48c34b47c10b69434b47810b69034b68c34b7fc34aeec10b7fca0b7dd20b7f4a8b68428b67828b7f828b7f518b7dca0b67434b7dd20b67028b66834b66434b7dd20b7a428b7f198b65828b65434b7f194b7ed1ab7e48cb7a02ab79429b65028af1008b7e998b64c28b7e4a8b6481cb7e028b7dd20b79028b7d828b7d81cb15034b78120b7bc28b07828b7b434b7d124b7d41cb7d198b7cc30b06834b7ac28b06028b7a81cb7c834b7c428b7b828b7b428b7c0a8b7bc90b7a810b7b994b15119b7b510b7b09db7ac8cb7a808b7a41cb7a524b7a0a8b16810b16410b16010af801cb15c10b79c10b79810 13 6 10 14 0 3 (i - 8256) (compactToken t) else dagLookupLinks 0x9c0cc0a4871c28a14405f0cf807a0b719b02d806c03505984c816013001800c005e0ad09584ac0521280518a8c0440a1050808013e09f00d886c03601a04c0458228113049024021c10d046023001800c005042020c1030c10208004001040020000000000000000 0xb85c10b87034b85810b87834b86c28b85410b86434b11810b81434b81028b86010b87594b87110b86c8cb8682ab8641ab7e008b86034b85d94b85910b8548cb8142ab1181ab85008b84ca8b09810b70034b09410b6f828b84828b84410b80c94b83518b7c028b83118b7bc28b82924b83cacb82494b84194b83d10b838a2b80c8caf2008b82c9cb8289cb834a8b83090b82d94b82910b82496af1c08b07828b82114b7b834b7b034b81c1cb06834b7ac28b06428b818a0b06028b7a81cb81434b81028b80c94b808a8b6b034b48810b6b034aeec10b804acb02c10b80494b48c34b48410b804a0b69c34b80034 13 6 10 14 0 3 (i - 8320) (compactToken t))) else (if i < 8448 then dagLookupLinks 0x92048063831c08a14502281101860c3020850017e0bf01f80fc07e03f01f80fc07c0be01e82ec27213805b82d816a0b309902c41600ad0d584a425202901480a0150028014009c14c0a30d1808423e11d08e026c13211708a844c22210f087021880a08308102002 0xb840acb83894b8bc28b8b810b830a0b82cacb76034b0e410b7d0a0b498a0b8b434b11010b7cc34b8b010b7d034b8ac10b1081cb10410b8a810b8a410b74034b0f828b0f828b0f410b0f010b73834b0ec28b8a01cb0ec28b8a01cb7d034b49810b818a0b0d410b0d010b89d24b72828b0cc10b89834b49810b72034b49410b72034aeec10b89010b88c10b71834b88810b71428b88410b7c834b7c428b70c34b89410b7dd20b70828b70cacb89434b79c34b89194b88d1ab88910b8848cb7c82ab88029b1181ab87c08b0e010b73034b0e410b16c10b79834aeec10 13 6 10 14 0 4 (i - 8384) (compactToken t) else (if i < 8512 then dagLookupLinks 0xb01ac1a429c29819419409409018c18038007c17c07c07817417407016826806416016006005c15815805415405014c14c04c04c04c04c04c04c04c04c04c04814414014003c13c03c0381380380380341301300300282241201104100043001 0xb8f88cb6301cb8f88cb63412b8f524b8e0acb8dc94b8ec94b8f124b8cc94b8f594b8f110b8eca2b8e998b8e59cb8d8a0b8d894b8e194b8dca2b8d8a0b8d598b8d19cb8cca0b8cca0b6301cb62c1cb13810b13410b1301cb1301cb12410b8c920b8c834b8c434b8c010b8c514b8c114b8bd10b8488cb80011b7f808b8b910b8448caf1808b78034 12 6 10 14 0 3 (i - 8448) (compactToken t) else dagLookupLinks 0x940c80a3831c086242060830407a23c05d04e80720b709a84d01660b301980cc06603301902c806403105880c40600ae0948aa014e0a7012849404a0250118484242021010027823c01b0cd0258424211048023821c00d0458424210087043021800a08500088001 0xb8d894b96124b954acb8dc94b96594b96110b95c96b94c8cb95094b95c94b95994b95510b8dc96b9508cb94c94b94998b4f810b4f410b9459cb4f010b940a0b4ec10b4e810b940a0b6381cb63410b930acb93918b928a0b93d19b934a1b924a0b9048cb4dc12b92094b93918b93924b91894b9008cb4d812b8fc8cb4d412b90894b93594b920a2b92ca1b91ca0b9148cb92094b93194b92d10b92096b9188cb92911b92510b92097b91c8cb91894b91510b91198b4c010b4bc10b90d9cb4b810b908a0b4b410b4b010b908a0b8fc8cb90510b90095b8fc8cb8f811af3008b6381c 13 6 10 14 0 3 (i - 8512) (compactToken t))))) else (if i < 8960 then (if i < 8768 then (if i < 8640 then dagLookupLinks 0x860c3021030808404009f82f817c03c09d04e416e13701b02d02621ae0d48aa014e0a6052828c23e21f00e066c1321160ca825402a01500a805402a0120c8824402200e0c6823011608b0048420110007043801c00e006042821400a004041040800400104080001 0xb98ca0b6401cb96918b984a0b980a0b95c94b8f434b8e01cb8dcacb95ca0b9581cb96034b9541cb98034b98994b9782ab8dc34b95c28b8ec1cb98994b97c2ab91c28b98594b98110b8dca1b95c95b97c8cb94c28b97028b974a0b8ec94b8dca0b8ec94b97994b8dd1ab97510b8eca2b94834b8e828b8d41cb51010b94428b8d01cb94034b8cc28b8d81cb96c28b8f4a1b96c8cb50812b8ec94b960a1b91ca0b9708cb95c94b94c94b97110b8cca0b50010b940a0b96d10b964acb96918b958acb96924b95094b94c94b94094 13 6 10 14 0 3 (i - 8576) (compactToken t) else (if i < 8704 then dagLookupLinks 0xa81a029c19428c28c08c08818418017c17817417407017007006c16c06c06c06816415c25815805805805415015005005004c14814804804804804804414013c12c42c02c02812412402012001c11811801801801411401401401401010c1003 0xb9a434b9a028b9901cb99c28b60cacb9a0a0b81834b98c28b998acb99094b98ca0b9a4acb99c94b818a0b9b4acb9aca0b9b0acb9ac94b9b594b9b110b9aca0b81894b60094b9a8acb9a094b9a4acb99c94b81894b9a994b9a510b9a0a2b99c96b18c10b18810b18410b998acb99094b98ca0b994acb98c94b99994b99510b990a2 12 6 10 14 0 3 (i - 8640) (compactToken t) else dagLookupLinks 0xf83e07c0741e81d03a0701e01c03806c1d03a0320d44a8140660c428811022044088110200bc1780c0d802c1502a014028048290120201382604c0180300600a094028040480100182204400801002004008010020020801 0xb9f028b9f410b9f434b9f028b9ec34b9e834b9e920b9ed94b9e915b9e42ab9e008b9dc34b9d828b9d428b9e41cb9e01cb9d428b9dd94b9d826b9d408b9cc28b9c828b9c41cb9d034b9cc90b9c8a8b9c59cb9c01cb9bc94b9b998abe810b99834 11 6 10 14 0 3 (i - 8704) (compactToken t))) else (if i < 8832 then dagLookupLinks 0xb40b40b40b40b40b40b40b40b01b00b00b00b00ac1ac0a81a80a80a80a80a80a80a41a019c19819418c28818418017c1781780780780780780741644601504500386341340205182180084080080080080080080080080080080041040040001 0xba4494ba4094b9e010ba3d20ba3810ba3428b9dc1cb9d81cba341cb9d410b9f028ba1434ba0c1cb9fc34ba2c28ba2520ba2994ba1910ba008cba301dba2ca8ba2994ba2116ba1510b9fc8cba2594ba2110ba04a1b9f88cba0812ba1c08b9f198ba1994ba1510ba109eba0c12ad1408ba08a8ba049cba0194b9fd10b9f826ad1408b9d010b44428 12 6 10 14 0 3 (i - 8768) (compactToken t) else (if i < 8896 then dagLookupLinks 0x9418838417056c16c06c06c06c06c06816806806415c25c05815415405405014824413c23813413012c12812412402402402011c11c01c01c01c01c01c01c01c01c01c01c01811801801801801801411011000c10c0081080041001000000000 0xba6c28af7d10ba5c95ba3c8cba6810ba6919afb510ba5895ba388caf3408af7d98ae5d18ba64a0ba64acba3034ba2434ba1c28ba1834ae5894ba1028ba0c1cba3428b9e410ba0828ba0428ba0034b9f828ba2c28ba60a0ba5d98ba5810ba4894ba50acba5410ba5028ba4c10ba4810ba48ac 12 6 10 14 0 3 (i - 8832) (compactToken t) else dagLookupLinks 0xc81806e0d81b01602c0580a83502a0540a81406804c1981302604c0981302604c090320220c4088110220440688d01a0340680c0560ac040680100200400801001c138060481100182204400410801002004008010000800 0xba90a0ba90a8ba4494ba3d14ba8c10ba8920b9c094ba8520ba7d10ba6095ba448cb9c008ba8198ba7ca0ba7994ba408cb9bc08ba74a0ba7094ba7598ba70a0b9ec28b9e81cba5494ba4c94 11 6 10 14 0 3 (i - 8896) (compactToken t)))) else (if i < 9152 then (if i < 9024 then dagLookupLinks 0xb02c0b02c0b02c0b02c0a0680a028090640902409024090240902409024090240902018020080200705c0701c0701c0701c0701c0701c0701c0701c07018160102400822008020080200411004010001 0xb5a8a0b5a998b64428ba8434ba7d18baa118ba9c94ba9d10ba988cba9494ba9410 10 6 10 14 0 2 (i - 8960) (compactToken t) else (if i < 9088 then dagLookupLinks 0xac29c49429019008c18427c27427016c15465014c14c04c04814804804804024004003823803803413013003003003003003003003002c12812802802412402402402402402402402012002002002002001c11811801410c20c0081002000000 0xbabc8cbad812bad518bab8a0b6741cbad010bab920b67010bad120b66c10ba841cb66810bab920b66010bacd98b65c10b65810b65410bacd94bac88cb66412b79411b65010af3c08b64c10bac8a8bac494bac090babc0cbab920b79010bab41cbab4acbab010bab124baa918baad18baac94baad24baa894baa924ba9434baa518baa524ba9034 12 6 10 14 0 3 (i - 9024) (compactToken t) else dagLookupLinks 0x8808418408408408408408018008008008007c17c07817807417016c16c06c06816806806806806806415c25815025005004c14c04c04c04814024004003c13813803803413013002c12c02c02c02c02c02c02c0281202200143101082080002 0xb6b01cbafd9cb6ac1cb6a81cb6a410b6a01cbaf81cb6981cbaec10baf0acbae810baf59cbaf094b48c1cbaf0a0baed9cbae894af801cbae8a0bae524b6941cb6901cb68c1cb9c01cbac48cb68812bab920bad4a8b68410b68010bae08cbadc12bac08cb67c12 12 6 10 14 0 2 (i - 9088) (compactToken t))) else (if i < 9280 then (if i < 9216 then dagLookupLinks 0xa419c29819809419409409409018c18818808808808808808808808028007c17817026826415c24c44424404012861c31c01c01c01c01c01c01c01c01c01c01c01c01c01c01811801801801801801801801411010c10c00c0081080041040001 0xbb2d18bb2d24bb281cbb28a0ba8c1cbb2410b6e810bb2410bb20a0b6e010bb1ca0bb2094ba8828b6dc10bb1cacb6d810b6d410bb18a0b6d010bb14acbb0828bb0c1cb6cc10bb10a0b6c810b06410bb1d10bb1892bb1491bb108cbb0412af5008bb0d20bb08a8bb0428b6c01cb6bc1cb6b81cb6b41cbb0030bb0120bafc10 12 6 10 14 0 3 (i - 9152) (compactToken t) else dagLookupLinks 0xf03c0f0381e0380d0701c0300c0300c0300c02c1b02c0b02c0b028190601705c0701c0701c0701c0701c07018160180601805054050101401004010040100304c0300c0300c030081200801040100000 0xbb4010bb3c10ba9120af801cbb3810ba441cbac48cbb3410ba3c1cbac08cbabc8cbb301cb6f41cb6f01cb6ec1c 10 6 10 14 0 1 (i - 9216) (compactToken t)) else (if i < 9344 then dagLookupLinks 0xf40f40f40f40f40f40f40f01f00ec1ec0e81e02e00e00d04cc1c42bc2b03ac1a429c29819419409018c18c08428017c17817417017006826025c15815025004c13c43423403012c12031c11811801801801411011001000c10c00c0081041001 0xb75c10bb681cbb8410b7601cb1a010bb8594b1a095bb408cbb8008bb7c1cb7541cbb7810bb709cbb741cbb7114b7501cbb6c10b74c1cbb60acb74410bb501cb74010bb681cb73c1cb73810bb641cbb4c28b7481cbb6094bb10a0b7581cb7241cb7201cb71c1cbb5c10b7181cbb5810b71010b70c1cbab920b70810b79c1cbb5d94bb5910bb3c8cbb5408b7301cb1a010bb4c94bb5028b74920bb4ca8bb0428b7981cbb481cbb499caf8094b7041cb7001cb6fc1cbb441c 12 6 10 14 0 3 (i - 9280) (compactToken t) else dagLookupLinks 0xb00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00a82a029c19c09c09c09818c38c08818418408407c27817416056006005c15815415405014c14813843803413013003003003002c12422402402401c2142140044040001 0xbab920b7a410bbb0a0b7a010bbb0a8bb7d18bb7895bb388caf4408bbac9cbb7524bb719cbbad24bba810bba834bb9194bb6ca1bb348cbba425bba008ba981cb748a0b78c1cbb981cbae08cbb941cbb9d10bb988cbb9411badc08bb68a0bb9010bb8c1cbb8d98b7809cbb8828b7801cb78114bb889caf6110bb448cbaf811bad808b76c1c 12 6 10 14 0 3 (i - 9344) (compactToken t))))))) else (if i < 10944 then (if i < 10176 then (if i < 9792 then (if i < 9600 then (if i < 9472 then dagLookupLinks 0xa0140280500a0140280500a0140280500a0120a20c01800f05e0381682d0161242402704e01c0380700e01c0380700e01c0380700e01c0380700e01c0302600c0180300600c0180300408608420020000000000000000000 0xbbc4acb7d410b7d01cb7cc1cb278acbbc494b268a0bbc0a0bbbc10bbc0a0b7c810b7c410bbbca0bbb894bbb514b7b810b7b410bb0c1cb7b010b7ac10 11 6 10 14 0 2 (i - 9408) (compactToken t) else (if i < 9536 then dagLookupLinks 0xc81c02c00bc1b81b80b80b80b41b01b00b00b00b00a82a029c19819808067c17c07817807807417407017007007007007007007007006c16816806025045005005004044003c13423402c22c02812801841801411400c20c0042001000000000 0xbc0c34bc0d20b7e010bc0894bbe0a8bbe094bbe0a8bc0918bbe0a8bc0924bc04a8bc0120bbd430bc0519bc0110bbfc96bbf429bac81dac1008bbf998bbf4a8bbe0a8ac0808bbec0cbbe818babc94bbf01cbbec95bbe88cbbe411abe808bbe08cbab829b7dc11ac3408bbe0a8bbdc34bbd81cbbdd20b7d810bbd920bbd48cbbd029bbcc11ac7c08bbd4a8bbd120bbc810bbcd20bbc828bbc81c 12 6 10 14 0 3 (i - 9472) (compactToken t) else dagLookupLinks 0xac0a81a80a80a80a80a80a80a41a019c19c09c09819418448017c17817417407407017007007007007007007007007007007007007007007007006436015045005005004c14814804413443013002c12c02c02422402011c1181180084041001 0xbc4998bc4010bc44a0bc4028bc1494bc3830bc3d10bc3826bc301aac4008bc3d98bc3998bc3418bc3510bc3198bc008cb7f011ac2c08bc2830bbfc8cbc2c26b7ec11ac2808bc2830bc2920bc2430bbf88cbc2426b7e811ac2408bc2598bc2118bc2124bc1494bc1c30bc1d20bc1920bc1994bc1026bbb01dac1408bc1494bc10a8 12 6 10 14 0 3 (i - 9536) (compactToken t))) else (if i < 9664 then dagLookupLinks 0xb81b80b029869418c28c08c08818418018007827417016826806806806806806416406406406406016006005c15c05815805805415404c24814414404404404404404404404404014004004004004003823413012822412401051000c1042001 0xbc7d18bc899cbc8094bc8510bc808cbc7429bc7c19b02c11bc6408bc799cbc7494b48c1cbc74a0bc7028bc7124bc6c8cbc6812bc6410bc6cacbc6924bc641cbc50acbbe0a8b7fc1cb2fc10bc601cbc6034b2fc10bc60a0bc54a8bc5c8cbbf08cb7f812bad828bbe88cbbe48cbc5812bc5828bc5510bc508cbad429bc4c11ac5008bc5094bc4d18bad034bc4824 12 6 10 14 0 3 (i - 9600) (compactToken t) else (if i < 9728 then dagLookupLinks 0xc43c01bc1bc0b81b02b00ac1a42a40a40a40a40a40a40a40a01a00a00a00a009c19819809419409409409019009009009009008c18818808808418408408408408408408408408408407c27036826025044824023c13c03421c61c00c4081002 0xbcc59cbc50acb3c810bcc19cb3c410bcbc24bcbd9cbcb810bc5094bcaca0bcb410bca890b38c10bcb010bcaca0bcac18b9cc28b9c41cb40010bca0acbc8c10bca918bc9cacbc8810bc9d9cbca494bc98acbc8410bca99cbca4acbc94a0bc8010bc9124b5241cbca0a0bc9894bc9118bc9d9cbc9494bc9910bc948cbaf029bc9019b53811ac8808baf0acb5249cbae834b02c1cbae428bc8ca0bc8494 12 6 10 14 0 3 (i - 9664) (compactToken t) else dagLookupLinks 0x8c08c08c08c08818808808808808808808418408408017c17c07817417407407407407017007007006c16c06c06c06816806806806806416015c15c05c05c05815415405015004824414404013c12072002002002001c1181141101082080002 0xbce410bce4a0bafd9cbce01cbce034bce0a0b3f810b3f410b57810b3ec10b3e81cb3e81cbcdc30b8001cbaf834bcdd98bcd410bcd81cbcd834b56890bcd594bccd15bcb910bcb4a2bcb08cbcd00dac7008bccc10b3d810b3d410b3d010bcc998b3cc10bcc518bcc0a0 12 6 10 14 0 3 (i - 9728) (compactToken t)))) else (if i < 9984 then (if i < 9856 then dagLookupLinks 0xbc0b81b80b80b80b80b80b80b80b80b80b02b00ac1ac0ac0ac0a819459018438016c56c06c06c06c06816806806806416406406406015c15c05815415405014c14814414013c13422c22c02c02812412402402402402402011c1181045001000 0xbd4410bb00acbd4034bd4120bd2830bd3110bd3c91bcfc1ebd3812acac08bd3430bd3194bd2426aca408bd2c1cbd2994bd248cbd2012bd1c11bd1808bd14acbd10a0bd1520bd10a0bd0418b9ec34bd0c1cbd0c1cbd0034bcfc34bcf828bcf434bd088cbcf028bcec28b9e41cbd0428bce828b9e01cbcec28bd0120bcfd94bcf89ebcf49dbcf09cbcec8cbce828 12 6 10 14 0 3 (i - 9792) (compactToken t) else (if i < 9920 then dagLookupLinks 0x9c19c09039008c18c08428018008007c17c07c07c07817807417407407016c16816416406406406406406406406406406406406406406016006005c15035004823c33423012c1281280202182141101100043001000000000000000000000000 0xbd7d20bd7994b5a0a2af9408bd749cbd70a0b80810bd709cb59010bd6ca0bd6828b58c10b9dc1cbd6c30bd6810bd6410b62034bd6510bd448cbd6008bd5d14bd541cbd5d9cbd5924bd3cacbd54acbd3834bd34a0bd30acbd2ca0bd28acbd5010bd24a0bd4c10bd2028bd1ca0bd5194bd4c8cbd4808bd181c 12 6 10 14 0 2 (i - 9856) (compactToken t) else dagLookupLinks 0x9409409409018c18c07857807807417407016c16816416016005c15c05815805804454013c13423013002c12c02c02c02c02c02c02c02c02c02c02c02c02c02c02c02812802802802412402402402402011c11811801411401010c1081041001 0xbdc0acbdbc94bdc594bdc110bdbc96bdb826bdb408bdb41cbdb0acbdac94bda494bda0a0bd9c94b60094bdb120bdb110b60ca2bdac96bd9826acc008bda998bda598bda0a8bd9c0cbd98a8bd9490bd9018bd9110bd80a0bd8ca0bd74a0bd88a0bd8c94bd8894bd7920bd8494bd8094 12 6 10 14 0 3 (i - 9920) (compactToken t))) else (if i < 10048 then dagLookupLinks 0xe406c1b6019c5ca16406f0d741b02d60ab01406962c51a2030c186042061010808404202083040800b91dc02d43680b305902c416203005800bc15e02f01780b424c3a504f8c781322970888c4402008a18404182081030410208002080040000000000000000000 0xbea194be911abe7910be641ebe4c1dbe3c08be9d94be9910be949ebe908cbe3808be581cbe6010be8d98be8994be8516be8110be4429be6c11be3408be5410be7d94be7910be74a2be7096be3008be44a0be6c94be6994be6510be609ebe5c8cbe5826be5408be5194be4d10be48a2be4496be408cad8515ad9d10be3c8cbe381ebe3412be3008be2cacbe28a0be2c9cbe2818be08acbe2519be20a1be04a0bd948cbbb429b82011ad0008be00a0bdf8acbb0c34b81c10bdf4a0bdf0acbde8acbde4a0be10a0be2114bde030be1c10be0d94bdfd15bded10be1891b27829be1412ace408be1030be0d94bde910be0892be0490bddc26acdc08be0030bdfd94bdf110bdd826bdf811acd808bdf518bdf09cbded94bde910bde495bdd426b2681dacd408b5f428bde194bddd10bdd891bdd48cbdd01dbdcc08b81834bdc828bdc8a0b81410b818a0b81010bdc410bdc010bdbc10bdb810 13 6 10 14 0 3 (i - 9984) (compactToken t) else (if i < 10112 then dagLookupLinks 0x9f067429c065c5940e3088a0a0498005ec57a05c887009a4768059c167019c063118c06205880610584061017445c056c1590954454054c151093c24e053024b051c44310f073a08d063010b822b0cac0261488421047c21b106c0161454113084811200402100040010002c50908009 0xbfb030be2ca8bfa830bfb120bfad94bfa910bf4496bf288cba0812bf8120bfa494bf6830bf1194bf7510bfa0a1bf9c95becc29be9c26bf9812ad5808be9824bf9410bf1194bf7d16bf7110be189dbf6426bf9012bf8c11bf8810ad4808bf8430bf8194bf7d10bf6026be941aad4408bf7824bf7594bf7110bf6c9ebe049cbf5c26bec81dbe901aad4008bec4a0b9a028bf6994bf6510bf609ebf5c8cbf581dbe481abf5408bf501cbf4c1cbf5194bf4d10be6026bf4808be8c30bf4430bf3594bf4095be8826ad3408bf3c30be8424be8024bf3810bf3594bd3c9dbf3012ad2c08bf2d20bbb828bf2424ba001cbf2024b9fc1cb60c94bf2830bf1c0cbf180cbf2594bf2110bf1ca2bf1896bf0124bf1490be7c30bee418bf0594bef91abf1091bef41abee018bf0c12ad1c08bf0830bedc0cbf0594befd1abe7826bef01abed818ad1808bf0110befc8cbe741aad1008beec18bee80cbef994be7026ad0c08bef594bef110beec9ebee826ad2408bee511bee110bedc97bed88cbed520bed120bec918bed594bed110b82496afa408becd94b9a116bec88cbec426afa008bec198bea494bebc28beb828b60834b6281cbebd94beb910b60ca2b60896beb48cbe9924beb090bea194be811abe7d10beac91be681ebe501dbea812bea411ad9c08 14 6 10 14 0 4 (i - 10048) (compactToken t) else dagLookupLinks 0xb60da06c055c1ac0d506a81501a60d302903480a405202901480a4052028834019c14c0a60130098048123831818424106081040800bf05f02f807c03d05e02f00760b909c80dc2642b009704a064c1240918274636112248044001e08f007802c40e20118080001 0xbfc428c02494c01924be1c1cc02094be1428be0cacc01c94c0181cbe2120b60094be2894c014a0c00824c010a0c00424c01594c01110bffc26adbc08c00c18c00c90c00994c00510bedc96bd9c8cbe1094c00094bde0a0bddca0bffc94bdd094bff894add598bdcc10bff4acbeac30bfc110b60ca2bdac96beb026ada008bf9124bff0a8bf8d24bea430bfbd10bf94a2bf88a0bf3896bea425ad8408bfed20bfdc10ba3028bfd810bfe810bfb994bfe4a2bf008cbfd41ebfe012ad9808be1914bfd00cbfb594bf311abf0d10ba3096bfd491ada48cbfdc2abfd81ebfd419bfd094bfcc34bfc830bfc994bf78a2bf088cbfc412bf719cbfc09cbea030bfbc10bf0594bfb89dba282ab98825bfb412ad8808bfac30 13 6 10 14 0 4 (i - 10112) (compactToken t))))) else (if i < 10560 then (if i < 10368 then (if i < 10240 then dagLookupLinks 0xb00b00b00b00b00b00b00b00b00b00b00ac1ac0a81a029828c38818808808808027436c26426015c15c05815414c24424014004004004004004004004004004004003c13c03813803413013002c12812412012002001c1142140140083041001 0xbcac94c0401cc04924c04494be1914c03c10c040acbd3828c03c10bd6c94c038a0c03424c03994c03026ae0408c03594bedca2bd2c94b5b010bd2c94bd28a0c03094bd6810bd1c94c02c10bd1c94c02c1cbd1810bf4118bf3c94bf2c94bbb894bf20acbf1894c010acc02818bef0acc00d18c028a0c004a1bed8a0bd908cbedc94bf08a0 12 6 10 14 0 2 (i - 10176) (compactToken t) else (if i < 10304 then dagLookupLinks 0x80100200400782f01e03c0780f01e03c0780f01c0b80700e01c0380682d01a0340680d01a0340680c05802c1580908e118130030c40880082100200010000000000000000000000000000000000000000000000000000000 0xba381cbbe08cc050acbbf08caf848cbbec8cc05c12bbe88cc05812bbe48cc05d19c05910ac808cc0548cc0509cc04cac 11 6 10 14 0 2 (i - 10240) (compactToken t) else dagLookupLinks 0xc06030180c0602050060b0180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c040a010080402008240201008040201000200 0xc06524c0609cc06120b46010b28c10ba381c 9 6 10 14 0 2 (i - 10304) (compactToken t))) else (if i < 10432 then dagLookupLinks 0x889006003c1684b09602424809012024048090120201382604c0180300600c0141280500a0140202400801002004008010020040080100200400801002004006088108200400000000000000000000000000000000000000 0xc08194c0741ab29011ae6808bda894c07818c07d18bda0a0c07924bd9c94c07518bd98a0c07010bd441cc0701cbb4028c06c1cc06810bbe0a8c06828bb3c28 11 6 10 14 0 3 (i - 10368) (compactToken t) else (if i < 10496 then dagLookupLinks 0x8007c17817807807417017007006825454c24814804804804804804413c23c03423013003003003003002c12c02c02c02c02c02c02c02812802802802802802802802412402402402402402402011c1181141140101082041001000000000000 0xb29c10b29810c0a19cc0901cc09d9cbdc434c0a194c09d10c09892c0948cc08c12c09918bdb828bb499cc09494c09494bdb41cc08d18c09030c08d18c0819cb29410c07d18b8481cbb4428b8441cc07918c0881cc08828c08410bcb01cc0841c 12 6 10 14 0 3 (i - 10432) (compactToken t) else dagLookupLinks 0xe00e00e00e00d82d41d01cc1c42bc2b42b40a059c19c09819029008c18038007c17817026826415c25815805415405014c14814413c23423013002c12812412012001c1181141140101082041001000000000000000000000000000000000000 0xc0d118c0c8a0c0b810c0d410c0c4acc0d118c0c0a0c0bca0c0cc10c0c918c0c0a0c0c594c0c08cc0bc26bbc01dae7c08c0b410b8941cc0b434c0b828c0b028c0b510c0688cc0b008b8901cb88c1cbb5834b8881cbbc0a0bbbc28b8801cbb5428b87c10bb5034c0a834bdc8a0b8741cb8701cc0aca0c0aca0b86810b8641cc0a810c0a41cb7d01cb8601cb4981cb85c1cb8581cbdc8a0b85010b2a010c08118c0a028c09c1cc0981c 12 6 10 14 0 3 (i - 10496) (compactToken t)))) else (if i < 10752 then (if i < 10624 then dagLookupLinks 0xa40a40a01a009c19c09c09c09c09c09c09c09c09819809809419409019009008c18c08c08c08c08c08c08818808808418408408408408408408408017c17426c26426015825023472c2281241201182141140101082080080041040001000000 0xc0f410c0f41cbb6834c0e094c0f120c0dca0b8a010bb6434be1c28c0e81cc0ed24be18acc0e8acbe1434bdf4a0c0d090bdf518c0e59cbdecacbde4a0c0dc94c0e594c0e096bc148cc0d826b46412b2a811ae8808bde518c0dca0be10a0b5f4a0bde0acc0d918bdd4a0bdd0a0bdd0a0ae4d98bdcc1cb8981cc0b8a0 12 6 10 14 0 3 (i - 10560) (compactToken t) else (if i < 10688 then dagLookupLinks 0x8808808808418018008008007c17c07036436016006006006005c15c05c05c05815415405405405405405014824414404014004004003c13813413403403403403403403403403013002c1242240201200200200182141101082080080041001 0xbd4810c11c28c11410c11d94c1188cc11408ae5998ae5520be3810be301cba541cba501cba4c1cc1101cc11034c10c10c10c1cbe28a0bb8028c10834c10810b8b01cb8ac1cc0a434c10410c1041cc100a0c0fc10c100acc0f810c0fc34c0f81cb8a81cb8a41c 12 6 10 14 0 2 (i - 10624) (compactToken t) else dagLookupLinks 0x9c0cd066813409614b0250324192048063831818814209f86ec4740b905c80e016e0b605b00d025e2ad09602ac1540a905402a004e0a509202882420a1010808404202100f067413419808b0450226092048824011e08e0468230116089084021430808208082001 0xbf6094bf5894ae5520bf5410bf5034bf4828bf28a0bf24acbf1c94bf1518c07ca0c14024c1481cbf1124c0e4acc14428c14d14c148acc1449cbf0c34bf00a0c038acbef4acbeeca0bee8a0c07918bee4a0c14119c034a1bee0a0bc348cc13c12c13d94b5148cbedc94bfc8acbf7894bf08a0bfc428bed4acbecd18c138a0bec494bebcacc1201cbeb4a0c07518beb0a0c1341cc1281cc13124beacacc12c1cc128acbea834bea4acc12028be9d18c0d8a0be98a0be9494c1241cbe7cacbe7494c030a0be6834be6028be5c28be5828c12410be5428be50acc1201cc11c10be4894be40a0c11810c02c28bd5028 13 6 10 14 0 3 (i - 10688) (compactToken t))) else (if i < 10816 then dagLookupLinks 0xae05702b81581aa0d406a01500a805402983481a405202883401962cb025812c0940c9064032008e0c606283101860c206082e877013609b00d415a42c054869c24a12309102841400a000e86701360980ca864832010f046843010e286042040c10600300084001 0xc19410c19010c18c10bd601cc19828c1881cc19924c19519c19110c18c95c0708cc18808bff4a0c13024bff0acc1781cba6428c18524c18518bfe834c17428c17c1cc18194c048a1bc448cc1701eb46c12b2ac11aea808c0499cc044acc17cacbfe034c1749cc17916c14910ba6496c17491ae708cc04029bd541dbc4008bfd834c17524c170acbfd434c04124c03c34bfd0acc16c34bfccacc16c1cbfccacbfb0a0bfacacc154a8bfa494c15030bfa494bfa118bf9d18c16894c16410bf9d18c168a0c16010bf9918c16428c1601cc134a8bf941cc0ed98c12d20bf9028bf8ca0c14594c15c9ec1589dae548cbf881cbf8494bf8118c154a0bf7ca0bf6918c150a0bf64a0 13 6 10 14 0 4 (i - 10752) (compactToken t) else (if i < 10880 then dagLookupLinks 0xb80b41b01a82a80a029049009008438408407c27c07816c36c06425445015004c14814413c23c03c03c03c03813803413403012c12c02812802412402402012001c11c01c01811801021001000c1081080080041040040040040040040040001 0xafb520c1c890c1c918c1c4acc1c028c1b010c1c110c0888cbcd811bc5808c05910b5188cbcd41ebcd0a0c1bc34c1b890c1b918c1b4acc1ac28c0548cc1a812c1b110c0848cc1ac0dc1a808c024a0c020acc0e8a0c01ca0c1a520c01828c014acc00ca0c008acbcb41cc000a0c1a428c1a028bffca0c1a01cbff8a0c19c10c19c94ae5d98bab028c19810 12 6 10 14 0 3 (i - 10816) (compactToken t) else dagLookupLinks 0xd83b03606c0d81b0340e80d01a0340680d01a0340680c83806e0d81b01602c0580b01506a0540a8150280d00a01402804c198120620c01801001c1380682d0180b00600b05602c0502a01012003044088008210020040002 0xc1dc1cb3e830b2c010b2bc10c1dc10b12410b2b810b2b410c110a0af341cc10ca0b2b010c1d834c1d410c1d81cbb8834c1d41cc028a0c1d028b8c41cc1d034c1cc10b8c514c1d09cc1cc28b8c01cb8c114c1cc9c 11 6 10 14 0 2 (i - 10880) (compactToken t)))))) else (if i < 11712 then (if i < 11328 then (if i < 11136 then (if i < 11008 then dagLookupLinks 0xd8390b00e00c0180300600c0180300600b83606a0d40a81502a050190510600c008010020040080100200400800f05e03c0780f01c0b41602b0540a80500a0120a0128640480100200400608810821000080000000000000 0xc1f914c1f514c1f010c1f01cb2f810b2f410b2f010b2ec10c1ec34c1e810c1ec1cc1e81cb13030b2e810b2e410b2e010b2dc10b5e410b2d010b2cc10bc5c8cb5e012b2c810b5dc10c1e524c1e518c1e010c1e01c 11 6 10 14 0 2 (i - 10944) (compactToken t) else (if i < 11072 then dagLookupLinks 0xb83702c0d8098730240c02782e05c0380700e01c0380700e01c0380700e01c0380700e01c0380700e01c0380700e01c0380682c0580300582a0540280500a0120a01400800e09c0380700c0941202304600c010210400800 0xc2209cc21c9cc2188cc2100dc20c08c21d14c21914c2140cc21114c20d14c1f808c1f408c2089cc20914c2049cc20514c20024c2009cc20114c1fc24c1fd14c1f028c1f824c1f824 11 6 10 14 0 2 (i - 11008) (compactToken t) else dagLookupLinks 0xf83f03c0f41e81d0380ec1d0390720640c8190320640c8190300e00b05506a0540a81502a04c290300a00400800f05e0381682d016128148290120183300504610c0180300600c0180300600c0180300600c018020420801 0xc2349cc22514c22010c24828c21c10c2181cc22410c23518c2448cc24008c244a0c228a0c24094c23d18c23428c2381cc23c8cc23c8cc23828c23914c2349cc23490c23114c23110c22c1ac22808c22c9cc2289cc21418c22514c2141cc2201c 11 6 10 14 0 2 (i - 11072) (compactToken t))) else (if i < 11200 then dagLookupLinks 0xc01706c0d80b01602c0580b01602c0580b01602c0580a8350280cc19813022140180100200382682d0180ac1580b01602c0580b01602c050290520201400800e098130050480882100104200010000000000000000000000 0xc2641cc264a0c24810c26010c2441cc23094c25c1cc22c10c25c94c20c1cc25d14c2581cc25914c23810c23410c2241cc25410c25010c24c1cc24c10c25028c2541cc2509cc24d14 11 6 10 14 0 2 (i - 11136) (compactToken t) else (if i < 11264 then dagLookupLinks 0x80808080808080808080808080808080808080808080414040404040404040404040404040404040404040404040404040404040404040404040404040404001 0xc2349cc26410 8 6 10 14 0 1 (i - 11200) (compactToken t) else dagLookupLinks 0x0 0x0 1 6 10 14 0 1 (i - 11264) (compactToken t)))) else (if i < 11520 then (if i < 11392 then dagLookupLinks 0x8102040810204081020408102040020000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xc26808 7 6 10 14 0 1 (i - 11328) (compactToken t) else (if i < 11456 then dagLookupLinks 0xa0280a0280a0280a0280a0280a028090601802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200705c0605804090030481200802008010401 0xc26808c27494c2740cc27494c270a0c27410c27094c27024c26c90c26d18 10 6 10 14 0 2 (i - 11392) (compactToken t) else dagLookupLinks 0xa05028140a05028140a0502810180402010080402010080402010080402010080402010080402010060b0180c040a010080402010080402010080208040000000000000000000000 0xc28114c27c28c27c18c2781cc278a0 9 6 10 14 0 1 (i - 11456) (compactToken t))) else (if i < 11584 then dagLookupLinks 0x8040201008040201008040182c06030180c0603018081402010080402010080402010080402010080402010080402010080402010080401048040200040000000000000000000000 0xc2841cc28428c27c94c27810 9 6 10 14 0 1 (i - 11520) (compactToken t) else (if i < 11648 then dagLookupLinks 0xa05028140a05028140a05028140a0406010080402010080402010080402010080402010080402010060b0180c0602050080402010080402010080402008201000000000000000000 0xc28c94c28ca0c28c18c28894c288a0 9 6 10 14 0 1 (i - 11584) (compactToken t) else dagLookupLinks 0x8020080200802008020080200802008020080200802008020080200802008020080200801c1701c0701815054050140404c1300c01084000400000000000000000000000000000000000000000000000 0xc2989cc2981cc2989cc2989cc29514c29510c29008c29024 10 6 10 14 0 2 (i - 11648) (compactToken t))))) else (if i < 12096 then (if i < 11904 then (if i < 11776 then dagLookupLinks 0xa05028140a040600c16030180c06030180c06030180c0602050080402008240201008040201008040201008040201008040201008040201008040201008040201008040008000000 0xc2901cc29828c2989cc2989cc2989c 9 6 10 14 0 1 (i - 11712) (compactToken t) else (if i < 11840 then dagLookupLinks 0x0 0x0 1 6 10 14 0 1 (i - 11776) (compactToken t) else dagLookupLinks 0x80808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080804140010000000000000000 0xc29d10c29d10 8 6 10 14 0 1 (i - 11840) (compactToken t))) else (if i < 11968 then dagLookupLinks 0xa05028140a05028140a04058281402010080209008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201000200000000000 0xc2a010c2a094c29410c29810c23810 9 6 10 14 0 1 (i - 11904) (compactToken t) else (if i < 12032 then dagLookupLinks 0x9024090240902409024090240805c16058060180601806018060180601806018060180601806018060180601806018060180601806018060180601806018060180601806018060102400c12040200000 0xc2ac10c2ac28c2ac9cc2a41cc2a810c2a828c2a428c2a890c2a418 10 6 10 14 0 2 (i - 11968) (compactToken t) else dagLookupLinks 0xb02c0a0680a0280a0280a028090640806008020080200802006094150101400c1300c0204801044010040100401004010040100401000100000000000000000000000000000000000000000000000000 0xc2bc08c2b828c28010c2b4a0c2b010c2b518c2b494c2b518c2b094c2b118c2a028 10 6 10 14 0 2 (i - 12032) (compactToken t)))) else (if i < 12288 then (if i < 12160 then dagLookupLinks 0x8040201008040200c140a010041201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040008000000 0xc2c490c2c010c22514c2bc28 9 6 10 14 0 1 (i - 12096) (compactToken t) else (if i < 12224 then dagLookupLinks 0xf03c0f03c0f03c0e0780d0740d0340c0700c02c1b02c0a0641902018020080200705c0701c0701c0701c0701c0701c0701c0701c06058060180601804090040100401004010040100400c13000300000 0xc2dd10c2dd10c2d89cc2cc10c2d410c2d010c2cc1cc2c49cc2cc10c23914c2349cc2c914c2c910c2c41ac21408 10 6 10 14 0 2 (i - 12160) (compactToken t) else dagLookupLinks 0x981302604c0981302604c0981302604c0981302604819012024048090120240441802f05c0b8048a90120240480900e1181300600c0141280404801002004008010020040080100200400801002004006084208000400000 0xc2ed18c2f810c2f81cc2d424c2d09cc2e110c2ec8cc2f41ac2f019c23408c2c914c2ec10c2e824c2e89cc2349cc2e01cc2e490c2e018c2dc24 11 6 10 14 0 3 (i - 12224) (compactToken t))) else (if i < 12416 then (if i < 12352 then dagLookupLinks 0x0 0x0 1 6 10 14 0 1 (i - 12288) (compactToken t) else dagLookupLinks 0xd0301b06c0b02c0b02c0b02c0b02c0b02c0b0281a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0241805c16058060141500c2300c03008120041100400040000000000000000000000 0xc30010c30090c2b81cc2f894c2f894c2f41cc2f028c2e4a0c2e0a0c2fc28c2d41cc2d028c2cc28 10 6 10 14 0 2 (i - 12352) (compactToken t)) else (if i < 12480 then dagLookupLinks 0x8040200c16030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c06030180c040a010080208040000000000000 0xc30890c30418c3040cc30490 9 6 10 14 0 1 (i - 12416) (compactToken t) else dagLookupLinks 0x0 0x0 1 6 10 14 0 1 (i - 12480) (compactToken t)))))))))

def c10Tags := dagTraceTags 0x7fff 56 (dagTagBases c10Stock 0xff0000ff00ff00000000ffff00000000000000ffff00ff0000000000ffffff 0xd8d8d8d8d8d8d862626262626262151515151515150c0c0c0c0c0c0c03030303030303 56) 9 c10Data
def c10States := dagTrace 0x7fff c10Stock 9 c10Data

def c10Check := dagCheckNode 0x7fff 0x6b3 c10Chart (dagKnownCloses 0x6b3 c10Cuts) 12483 c10States noMoves c10Links (0x70281a0a06028160a040280c0a01828040a070241a09060241609040240c090182404090701c1a070601c16070401c0c070181c0407070141a05060141605040140c05018140405070101a04060101604040100c04018100404070041a01060041601040040c01018040401070001a00060001600040000c00018000400, 56) c10Tags

def c10Root (t : Nat) : Bool :=
  let st := rootState c10Stock 9 t
  !dagAllowedRoot [] st.2.1 || dagLocal 0x7fff 0x6b3 c10Chart (dagKnownCloses 0x6b3 c10Cuts) st || (dagRef 12483 c10States noMoves c10Links 0) t st

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10RootB0 : treeBlock 0 32 c10Root = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB0 : treeBlock 0 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB64 : treeBlock 64 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB128 : treeBlock 128 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB192 : treeBlock 192 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB256 : treeBlock 256 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB320 : treeBlock 320 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB384 : treeBlock 384 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB448 : treeBlock 448 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB512 : treeBlock 512 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB576 : treeBlock 576 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB640 : treeBlock 640 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB704 : treeBlock 704 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB768 : treeBlock 768 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB832 : treeBlock 832 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB896 : treeBlock 896 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB960 : treeBlock 960 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB1024 : treeBlock 1024 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB1088 : treeBlock 1088 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB1152 : treeBlock 1152 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB1216 : treeBlock 1216 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB1280 : treeBlock 1280 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB1344 : treeBlock 1344 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB1408 : treeBlock 1408 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB1472 : treeBlock 1472 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB1536 : treeBlock 1536 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB1600 : treeBlock 1600 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB1664 : treeBlock 1664 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB1728 : treeBlock 1728 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB1792 : treeBlock 1792 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB1856 : treeBlock 1856 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB1920 : treeBlock 1920 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB1984 : treeBlock 1984 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB2048 : treeBlock 2048 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB2112 : treeBlock 2112 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB2176 : treeBlock 2176 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB2240 : treeBlock 2240 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB2304 : treeBlock 2304 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB2368 : treeBlock 2368 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB2432 : treeBlock 2432 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB2496 : treeBlock 2496 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB2560 : treeBlock 2560 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB2624 : treeBlock 2624 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB2688 : treeBlock 2688 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB2752 : treeBlock 2752 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB2816 : treeBlock 2816 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB2880 : treeBlock 2880 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB2944 : treeBlock 2944 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB3008 : treeBlock 3008 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB3072 : treeBlock 3072 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB3136 : treeBlock 3136 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB3200 : treeBlock 3200 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB3264 : treeBlock 3264 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB3328 : treeBlock 3328 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB3392 : treeBlock 3392 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB3456 : treeBlock 3456 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB3520 : treeBlock 3520 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB3584 : treeBlock 3584 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB3648 : treeBlock 3648 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB3712 : treeBlock 3712 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB3776 : treeBlock 3776 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB3840 : treeBlock 3840 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB3904 : treeBlock 3904 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB3968 : treeBlock 3968 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB4032 : treeBlock 4032 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB4096 : treeBlock 4096 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB4160 : treeBlock 4160 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB4224 : treeBlock 4224 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB4288 : treeBlock 4288 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB4352 : treeBlock 4352 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB4416 : treeBlock 4416 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB4480 : treeBlock 4480 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB4544 : treeBlock 4544 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB4608 : treeBlock 4608 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB4672 : treeBlock 4672 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB4736 : treeBlock 4736 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB4800 : treeBlock 4800 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB4864 : treeBlock 4864 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB4928 : treeBlock 4928 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB4992 : treeBlock 4992 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB5056 : treeBlock 5056 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB5120 : treeBlock 5120 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB5184 : treeBlock 5184 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB5248 : treeBlock 5248 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB5312 : treeBlock 5312 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB5376 : treeBlock 5376 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB5440 : treeBlock 5440 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB5504 : treeBlock 5504 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB5568 : treeBlock 5568 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB5632 : treeBlock 5632 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB5696 : treeBlock 5696 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB5760 : treeBlock 5760 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB5824 : treeBlock 5824 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB5888 : treeBlock 5888 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB5952 : treeBlock 5952 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB6016 : treeBlock 6016 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB6080 : treeBlock 6080 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB6144 : treeBlock 6144 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB6208 : treeBlock 6208 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB6272 : treeBlock 6272 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB6336 : treeBlock 6336 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB6400 : treeBlock 6400 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB6464 : treeBlock 6464 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB6528 : treeBlock 6528 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB6592 : treeBlock 6592 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB6656 : treeBlock 6656 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB6720 : treeBlock 6720 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB6784 : treeBlock 6784 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB6848 : treeBlock 6848 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB6912 : treeBlock 6912 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB6976 : treeBlock 6976 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB7040 : treeBlock 7040 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB7104 : treeBlock 7104 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB7168 : treeBlock 7168 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB7232 : treeBlock 7232 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB7296 : treeBlock 7296 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB7360 : treeBlock 7360 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB7424 : treeBlock 7424 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB7488 : treeBlock 7488 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB7552 : treeBlock 7552 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB7616 : treeBlock 7616 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB7680 : treeBlock 7680 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB7744 : treeBlock 7744 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB7808 : treeBlock 7808 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB7872 : treeBlock 7872 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB7936 : treeBlock 7936 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB8000 : treeBlock 8000 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB8064 : treeBlock 8064 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB8128 : treeBlock 8128 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB8192 : treeBlock 8192 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB8256 : treeBlock 8256 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB8320 : treeBlock 8320 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB8384 : treeBlock 8384 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB8448 : treeBlock 8448 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB8512 : treeBlock 8512 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB8576 : treeBlock 8576 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB8640 : treeBlock 8640 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB8704 : treeBlock 8704 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB8768 : treeBlock 8768 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB8832 : treeBlock 8832 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB8896 : treeBlock 8896 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB8960 : treeBlock 8960 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB9024 : treeBlock 9024 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB9088 : treeBlock 9088 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB9152 : treeBlock 9152 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB9216 : treeBlock 9216 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB9280 : treeBlock 9280 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB9344 : treeBlock 9344 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB9408 : treeBlock 9408 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB9472 : treeBlock 9472 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB9536 : treeBlock 9536 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB9600 : treeBlock 9600 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB9664 : treeBlock 9664 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB9728 : treeBlock 9728 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB9792 : treeBlock 9792 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB9856 : treeBlock 9856 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB9920 : treeBlock 9920 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB9984 : treeBlock 9984 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB10048 : treeBlock 10048 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB10112 : treeBlock 10112 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB10176 : treeBlock 10176 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB10240 : treeBlock 10240 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB10304 : treeBlock 10304 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB10368 : treeBlock 10368 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB10432 : treeBlock 10432 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB10496 : treeBlock 10496 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB10560 : treeBlock 10560 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB10624 : treeBlock 10624 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB10688 : treeBlock 10688 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB10752 : treeBlock 10752 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB10816 : treeBlock 10816 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB10880 : treeBlock 10880 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB10944 : treeBlock 10944 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB11008 : treeBlock 11008 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB11072 : treeBlock 11072 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB11136 : treeBlock 11136 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB11200 : treeBlock 11200 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB11264 : treeBlock 11264 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB11328 : treeBlock 11328 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB11392 : treeBlock 11392 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB11456 : treeBlock 11456 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB11520 : treeBlock 11520 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB11584 : treeBlock 11584 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB11648 : treeBlock 11648 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB11712 : treeBlock 11712 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB11776 : treeBlock 11776 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB11840 : treeBlock 11840 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB11904 : treeBlock 11904 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB11968 : treeBlock 11968 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB12032 : treeBlock 12032 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB12096 : treeBlock 12096 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB12160 : treeBlock 12160 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB12224 : treeBlock 12224 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB12288 : treeBlock 12288 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB12352 : treeBlock 12352 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB12416 : treeBlock 12416 64 c10Check = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB12480 : treeBlock 12480 3 c10Check = true := by decide +kernel

theorem c10Roots : dagCheckRoots 0x7fff 0x6b3 c10Chart (dagKnownCloses 0x6b3 c10Cuts) [] (dagRef 12483 c10States noMoves c10Links 0) c10Stock 9 = true := c10RootB0
theorem c10All : treeBlock 0 12483 c10Check = true := (@treeBlock_merge 0 6272 6211 c10Check (@treeBlock_merge 0 3136 3136 c10Check (@treeBlock_merge 0 1536 1600 c10Check (@treeBlock_merge 0 768 768 c10Check (@treeBlock_merge 0 384 384 c10Check (@treeBlock_merge 0 192 192 c10Check (@treeBlock_merge 0 64 128 c10Check c10NodeB0 (@treeBlock_merge 64 64 64 c10Check c10NodeB64 c10NodeB128)) (@treeBlock_merge 192 64 128 c10Check c10NodeB192 (@treeBlock_merge 256 64 64 c10Check c10NodeB256 c10NodeB320))) (@treeBlock_merge 384 192 192 c10Check (@treeBlock_merge 384 64 128 c10Check c10NodeB384 (@treeBlock_merge 448 64 64 c10Check c10NodeB448 c10NodeB512)) (@treeBlock_merge 576 64 128 c10Check c10NodeB576 (@treeBlock_merge 640 64 64 c10Check c10NodeB640 c10NodeB704)))) (@treeBlock_merge 768 384 384 c10Check (@treeBlock_merge 768 192 192 c10Check (@treeBlock_merge 768 64 128 c10Check c10NodeB768 (@treeBlock_merge 832 64 64 c10Check c10NodeB832 c10NodeB896)) (@treeBlock_merge 960 64 128 c10Check c10NodeB960 (@treeBlock_merge 1024 64 64 c10Check c10NodeB1024 c10NodeB1088))) (@treeBlock_merge 1152 192 192 c10Check (@treeBlock_merge 1152 64 128 c10Check c10NodeB1152 (@treeBlock_merge 1216 64 64 c10Check c10NodeB1216 c10NodeB1280)) (@treeBlock_merge 1344 64 128 c10Check c10NodeB1344 (@treeBlock_merge 1408 64 64 c10Check c10NodeB1408 c10NodeB1472))))) (@treeBlock_merge 1536 768 832 c10Check (@treeBlock_merge 1536 384 384 c10Check (@treeBlock_merge 1536 192 192 c10Check (@treeBlock_merge 1536 64 128 c10Check c10NodeB1536 (@treeBlock_merge 1600 64 64 c10Check c10NodeB1600 c10NodeB1664)) (@treeBlock_merge 1728 64 128 c10Check c10NodeB1728 (@treeBlock_merge 1792 64 64 c10Check c10NodeB1792 c10NodeB1856))) (@treeBlock_merge 1920 192 192 c10Check (@treeBlock_merge 1920 64 128 c10Check c10NodeB1920 (@treeBlock_merge 1984 64 64 c10Check c10NodeB1984 c10NodeB2048)) (@treeBlock_merge 2112 64 128 c10Check c10NodeB2112 (@treeBlock_merge 2176 64 64 c10Check c10NodeB2176 c10NodeB2240)))) (@treeBlock_merge 2304 384 448 c10Check (@treeBlock_merge 2304 192 192 c10Check (@treeBlock_merge 2304 64 128 c10Check c10NodeB2304 (@treeBlock_merge 2368 64 64 c10Check c10NodeB2368 c10NodeB2432)) (@treeBlock_merge 2496 64 128 c10Check c10NodeB2496 (@treeBlock_merge 2560 64 64 c10Check c10NodeB2560 c10NodeB2624))) (@treeBlock_merge 2688 192 256 c10Check (@treeBlock_merge 2688 64 128 c10Check c10NodeB2688 (@treeBlock_merge 2752 64 64 c10Check c10NodeB2752 c10NodeB2816)) (@treeBlock_merge 2880 128 128 c10Check (@treeBlock_merge 2880 64 64 c10Check c10NodeB2880 c10NodeB2944) (@treeBlock_merge 3008 64 64 c10Check c10NodeB3008 c10NodeB3072)))))) (@treeBlock_merge 3136 1536 1600 c10Check (@treeBlock_merge 3136 768 768 c10Check (@treeBlock_merge 3136 384 384 c10Check (@treeBlock_merge 3136 192 192 c10Check (@treeBlock_merge 3136 64 128 c10Check c10NodeB3136 (@treeBlock_merge 3200 64 64 c10Check c10NodeB3200 c10NodeB3264)) (@treeBlock_merge 3328 64 128 c10Check c10NodeB3328 (@treeBlock_merge 3392 64 64 c10Check c10NodeB3392 c10NodeB3456))) (@treeBlock_merge 3520 192 192 c10Check (@treeBlock_merge 3520 64 128 c10Check c10NodeB3520 (@treeBlock_merge 3584 64 64 c10Check c10NodeB3584 c10NodeB3648)) (@treeBlock_merge 3712 64 128 c10Check c10NodeB3712 (@treeBlock_merge 3776 64 64 c10Check c10NodeB3776 c10NodeB3840)))) (@treeBlock_merge 3904 384 384 c10Check (@treeBlock_merge 3904 192 192 c10Check (@treeBlock_merge 3904 64 128 c10Check c10NodeB3904 (@treeBlock_merge 3968 64 64 c10Check c10NodeB3968 c10NodeB4032)) (@treeBlock_merge 4096 64 128 c10Check c10NodeB4096 (@treeBlock_merge 4160 64 64 c10Check c10NodeB4160 c10NodeB4224))) (@treeBlock_merge 4288 192 192 c10Check (@treeBlock_merge 4288 64 128 c10Check c10NodeB4288 (@treeBlock_merge 4352 64 64 c10Check c10NodeB4352 c10NodeB4416)) (@treeBlock_merge 4480 64 128 c10Check c10NodeB4480 (@treeBlock_merge 4544 64 64 c10Check c10NodeB4544 c10NodeB4608))))) (@treeBlock_merge 4672 768 832 c10Check (@treeBlock_merge 4672 384 384 c10Check (@treeBlock_merge 4672 192 192 c10Check (@treeBlock_merge 4672 64 128 c10Check c10NodeB4672 (@treeBlock_merge 4736 64 64 c10Check c10NodeB4736 c10NodeB4800)) (@treeBlock_merge 4864 64 128 c10Check c10NodeB4864 (@treeBlock_merge 4928 64 64 c10Check c10NodeB4928 c10NodeB4992))) (@treeBlock_merge 5056 192 192 c10Check (@treeBlock_merge 5056 64 128 c10Check c10NodeB5056 (@treeBlock_merge 5120 64 64 c10Check c10NodeB5120 c10NodeB5184)) (@treeBlock_merge 5248 64 128 c10Check c10NodeB5248 (@treeBlock_merge 5312 64 64 c10Check c10NodeB5312 c10NodeB5376)))) (@treeBlock_merge 5440 384 448 c10Check (@treeBlock_merge 5440 192 192 c10Check (@treeBlock_merge 5440 64 128 c10Check c10NodeB5440 (@treeBlock_merge 5504 64 64 c10Check c10NodeB5504 c10NodeB5568)) (@treeBlock_merge 5632 64 128 c10Check c10NodeB5632 (@treeBlock_merge 5696 64 64 c10Check c10NodeB5696 c10NodeB5760))) (@treeBlock_merge 5824 192 256 c10Check (@treeBlock_merge 5824 64 128 c10Check c10NodeB5824 (@treeBlock_merge 5888 64 64 c10Check c10NodeB5888 c10NodeB5952)) (@treeBlock_merge 6016 128 128 c10Check (@treeBlock_merge 6016 64 64 c10Check c10NodeB6016 c10NodeB6080) (@treeBlock_merge 6144 64 64 c10Check c10NodeB6144 c10NodeB6208))))))) (@treeBlock_merge 6272 3136 3075 c10Check (@treeBlock_merge 6272 1536 1600 c10Check (@treeBlock_merge 6272 768 768 c10Check (@treeBlock_merge 6272 384 384 c10Check (@treeBlock_merge 6272 192 192 c10Check (@treeBlock_merge 6272 64 128 c10Check c10NodeB6272 (@treeBlock_merge 6336 64 64 c10Check c10NodeB6336 c10NodeB6400)) (@treeBlock_merge 6464 64 128 c10Check c10NodeB6464 (@treeBlock_merge 6528 64 64 c10Check c10NodeB6528 c10NodeB6592))) (@treeBlock_merge 6656 192 192 c10Check (@treeBlock_merge 6656 64 128 c10Check c10NodeB6656 (@treeBlock_merge 6720 64 64 c10Check c10NodeB6720 c10NodeB6784)) (@treeBlock_merge 6848 64 128 c10Check c10NodeB6848 (@treeBlock_merge 6912 64 64 c10Check c10NodeB6912 c10NodeB6976)))) (@treeBlock_merge 7040 384 384 c10Check (@treeBlock_merge 7040 192 192 c10Check (@treeBlock_merge 7040 64 128 c10Check c10NodeB7040 (@treeBlock_merge 7104 64 64 c10Check c10NodeB7104 c10NodeB7168)) (@treeBlock_merge 7232 64 128 c10Check c10NodeB7232 (@treeBlock_merge 7296 64 64 c10Check c10NodeB7296 c10NodeB7360))) (@treeBlock_merge 7424 192 192 c10Check (@treeBlock_merge 7424 64 128 c10Check c10NodeB7424 (@treeBlock_merge 7488 64 64 c10Check c10NodeB7488 c10NodeB7552)) (@treeBlock_merge 7616 64 128 c10Check c10NodeB7616 (@treeBlock_merge 7680 64 64 c10Check c10NodeB7680 c10NodeB7744))))) (@treeBlock_merge 7808 768 832 c10Check (@treeBlock_merge 7808 384 384 c10Check (@treeBlock_merge 7808 192 192 c10Check (@treeBlock_merge 7808 64 128 c10Check c10NodeB7808 (@treeBlock_merge 7872 64 64 c10Check c10NodeB7872 c10NodeB7936)) (@treeBlock_merge 8000 64 128 c10Check c10NodeB8000 (@treeBlock_merge 8064 64 64 c10Check c10NodeB8064 c10NodeB8128))) (@treeBlock_merge 8192 192 192 c10Check (@treeBlock_merge 8192 64 128 c10Check c10NodeB8192 (@treeBlock_merge 8256 64 64 c10Check c10NodeB8256 c10NodeB8320)) (@treeBlock_merge 8384 64 128 c10Check c10NodeB8384 (@treeBlock_merge 8448 64 64 c10Check c10NodeB8448 c10NodeB8512)))) (@treeBlock_merge 8576 384 448 c10Check (@treeBlock_merge 8576 192 192 c10Check (@treeBlock_merge 8576 64 128 c10Check c10NodeB8576 (@treeBlock_merge 8640 64 64 c10Check c10NodeB8640 c10NodeB8704)) (@treeBlock_merge 8768 64 128 c10Check c10NodeB8768 (@treeBlock_merge 8832 64 64 c10Check c10NodeB8832 c10NodeB8896))) (@treeBlock_merge 8960 192 256 c10Check (@treeBlock_merge 8960 64 128 c10Check c10NodeB8960 (@treeBlock_merge 9024 64 64 c10Check c10NodeB9024 c10NodeB9088)) (@treeBlock_merge 9152 128 128 c10Check (@treeBlock_merge 9152 64 64 c10Check c10NodeB9152 c10NodeB9216) (@treeBlock_merge 9280 64 64 c10Check c10NodeB9280 c10NodeB9344)))))) (@treeBlock_merge 9408 1536 1539 c10Check (@treeBlock_merge 9408 768 768 c10Check (@treeBlock_merge 9408 384 384 c10Check (@treeBlock_merge 9408 192 192 c10Check (@treeBlock_merge 9408 64 128 c10Check c10NodeB9408 (@treeBlock_merge 9472 64 64 c10Check c10NodeB9472 c10NodeB9536)) (@treeBlock_merge 9600 64 128 c10Check c10NodeB9600 (@treeBlock_merge 9664 64 64 c10Check c10NodeB9664 c10NodeB9728))) (@treeBlock_merge 9792 192 192 c10Check (@treeBlock_merge 9792 64 128 c10Check c10NodeB9792 (@treeBlock_merge 9856 64 64 c10Check c10NodeB9856 c10NodeB9920)) (@treeBlock_merge 9984 64 128 c10Check c10NodeB9984 (@treeBlock_merge 10048 64 64 c10Check c10NodeB10048 c10NodeB10112)))) (@treeBlock_merge 10176 384 384 c10Check (@treeBlock_merge 10176 192 192 c10Check (@treeBlock_merge 10176 64 128 c10Check c10NodeB10176 (@treeBlock_merge 10240 64 64 c10Check c10NodeB10240 c10NodeB10304)) (@treeBlock_merge 10368 64 128 c10Check c10NodeB10368 (@treeBlock_merge 10432 64 64 c10Check c10NodeB10432 c10NodeB10496))) (@treeBlock_merge 10560 192 192 c10Check (@treeBlock_merge 10560 64 128 c10Check c10NodeB10560 (@treeBlock_merge 10624 64 64 c10Check c10NodeB10624 c10NodeB10688)) (@treeBlock_merge 10752 64 128 c10Check c10NodeB10752 (@treeBlock_merge 10816 64 64 c10Check c10NodeB10816 c10NodeB10880))))) (@treeBlock_merge 10944 768 771 c10Check (@treeBlock_merge 10944 384 384 c10Check (@treeBlock_merge 10944 192 192 c10Check (@treeBlock_merge 10944 64 128 c10Check c10NodeB10944 (@treeBlock_merge 11008 64 64 c10Check c10NodeB11008 c10NodeB11072)) (@treeBlock_merge 11136 64 128 c10Check c10NodeB11136 (@treeBlock_merge 11200 64 64 c10Check c10NodeB11200 c10NodeB11264))) (@treeBlock_merge 11328 192 192 c10Check (@treeBlock_merge 11328 64 128 c10Check c10NodeB11328 (@treeBlock_merge 11392 64 64 c10Check c10NodeB11392 c10NodeB11456)) (@treeBlock_merge 11520 64 128 c10Check c10NodeB11520 (@treeBlock_merge 11584 64 64 c10Check c10NodeB11584 c10NodeB11648)))) (@treeBlock_merge 11712 384 387 c10Check (@treeBlock_merge 11712 192 192 c10Check (@treeBlock_merge 11712 64 128 c10Check c10NodeB11712 (@treeBlock_merge 11776 64 64 c10Check c10NodeB11776 c10NodeB11840)) (@treeBlock_merge 11904 64 128 c10Check c10NodeB11904 (@treeBlock_merge 11968 64 64 c10Check c10NodeB11968 c10NodeB12032))) (@treeBlock_merge 12096 192 195 c10Check (@treeBlock_merge 12096 64 128 c10Check c10NodeB12096 (@treeBlock_merge 12160 64 64 c10Check c10NodeB12160 c10NodeB12224)) (@treeBlock_merge 12288 128 67 c10Check (@treeBlock_merge 12288 64 64 c10Check c10NodeB12288 c10NodeB12352) (@treeBlock_merge 12416 64 3 c10Check c10NodeB12416 c10NodeB12480))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10Lower : Lower 0x7fff c10Stock 0x6b3 10 := by
  apply lowerDag _ _ _ _ (noAutos 0x7fff 0x6b3 15) _ _ _ c10Known _ c10Roots c10All
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [c10Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem checkedResult : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 9 ∧ ∀ i j : Fin 5, C.eval (List.ofFn fun k : Fin 5 => decide (k = i ∨ k = j)) = (12627 : ℕ).testBit (5 * min i.val j.val + max i.val j.val))) := by
  rintro ⟨C,fan,size,table⟩
  let pair (j : Fin 15) : Fin 5 × Fin 5 := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 1), (1, 2), (1, 3), (1, 4), (2, 2), (2, 3), (2, 4), (3, 3), (3, 4), (4, 4)].getD j.val (0,0)
  let raw : List (BitVec 15) := [31, 482, 3652, 13448, 26896]
  let goal : BitVec 15 := 0x6b3
  have lb : Lower (fullMask 15) (raw.map BitVec.toNat) goal.toNat 10 := by
    exact promiseLowerStock (stock := c10Stock) (by decide +kernel) c10Lower
  exact twolitLower pair raw goal 12627 (by decide +kernel) (by decide +kernel) lb C fan size table
end PEqualNP.Outside.L_meta_100302.Minor.Checked60769
namespace PEqualNP.Outside.L_meta_100302
theorem Minor : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 9 ∧ ∀ i j : Fin 5, C.eval (List.ofFn fun k : Fin 5 => decide (k = i ∨ k = j)) = (12627 : ℕ).testBit (5 * min i.val j.val + max i.val j.val))) := PEqualNP.Outside.L_meta_100302.Minor.Checked60769.checkedResult

end PEqualNP.Outside.L_meta_100302

namespace PEqualNP.Outside.L_meta_100302
namespace BooleanPin
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

inductive Ref where
  | low | high | wire (i : Nat)
  deriving DecidableEq
open Ref

def rd (x : List Bool) : Ref → Bool
  | low => false
  | high => true
  | wire i => x.getD i false

def args (a : List Ref) (g : Gate) : List Ref := g.inputs.map (fun i => a.getD i low)

def legal (g : Gate) := g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
  g.inputs.length ≤ 2 ∧ (g.op=.not → g.inputs.length ≤ 1)

def drop : GateOp → List Ref → Option Ref
  | .and, [] => some high
  | .or, [] => some low
  | .not, [] => some high
  | .and, [a] | .or, [a] => some a
  | .and, [low,_] | .and, [_,low] => some low
  | .and, [high,a] | .and, [a,high] => some a
  | .or, [high,_] | .or, [_,high] => some high
  | .or, [low,a] | .or, [a,low] => some a
  | .not, [low] => some high
  | .not, [high] => some low
  | _, _ => none

def index (lim : Nat) : Ref → Nat
  | wire i => i
  | _ => lim

def wired (g : Gate) (as : List Ref) (lim : Nat) : Gate :=
  ⟨g.op, as.map (index lim)⟩

def plan (lim : Nat) (a : List Ref) : List Gate → List Gate × List Ref
  | [] => ([], a)
  | g :: gs =>
    let as := args a g
    match drop g.op as with
    | some z => plan lim (a ++ [z]) gs
    | none =>
      let res := plan (lim + 1) (a ++ [wire lim]) gs
      (wired g as lim :: res.1, res.2)

def step (x : List Bool) (g : Gate) : List Bool :=
  x ++ [g.op.eval (g.inputs.map (fun i => x.getD i false))]

def valid (a : List Ref) (lim : Nat) := ∀ i, wire i ∈ a → i < lim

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
    (h : drop op as = some (wire i)) : wire i ∈ as := by
  revert h
  fun_cases drop op as <;> simp_all

private theorem getRef_mem {a : List Ref} {j i : Nat} (h : a.getD j low=wire i) : wire i ∈ a := by
  by_cases hj : j<a.length
  · have hz : a[j]=wire i := by simpa [List.getD_eq_getElem?_getD,hj] using h
    exact hz ▸ List.getElem_mem hj
  · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : a.length ≤ j)] at h

private theorem args_valid (a : List Ref) (g : Gate) (lim : Nat)
    (h : valid a lim) : valid (args a g) lim := by
  intro i hi
  obtain ⟨j,_,he⟩ := List.mem_map.mp hi
  exact h i (getRef_mem he)

private theorem wired_sem (x : List Bool) (op : GateOp) (as : List Ref)
    (h : drop op as=none) (ho : op=.and ∨ op=.or ∨ op=.not) (len : as.length≤2)
    (unary : op=.not → as.length≤1) :
    op.eval ((as.map (index x.length)).map (fun i => x.getD i false))=op.eval (as.map (rd x)) := by
  rcases as with _|⟨a,as⟩
  · rcases ho with rfl|rfl|rfl <;> rfl
  rcases as with _|⟨b,as⟩
  · cases a <;> rcases ho with rfl|rfl|rfl <;> simp_all [drop,index,rd,GateOp.eval]
  rcases as with _|⟨c,as⟩
  · cases a <;> cases b <;> rcases ho with rfl|rfl|rfl <;> simp_all [drop,index,rd,GateOp.eval]
  · simp at len

private theorem prefix_rd (x : List Bool) (a : List Ref) (v : Bool) (h : valid a x.length) :
    a.map (rd (x++[v])) = a.map (rd x) := by
  apply List.map_congr_left
  intro k hk
  cases k with
  | low | high => rfl
  | wire i => exact List.getD_append _ _ _ _ (h i hk)

theorem plan_sound (gs : List Gate) (a : List Ref) (x : List Bool) (validity : valid a x.length) (ok : ∀ g∈gs,legal g) :
    gs.foldl step (a.map (rd x)) =
      (plan x.length a gs).2.map (rd ((plan x.length a gs).1.foldl step x)) := by
  induction gs generalizing a x with
  | nil => rfl
  | cons g gs ih =>
    have tail : ∀ q∈gs,legal q := fun q h => ok q (List.mem_cons_of_mem _ h)
    obtain ⟨opok,sz,one⟩ := ok g (by simp)
    let v := g.op.eval ((args a g).map (rd x))
    have eq : step (a.map (rd x)) g = a.map (rd x) ++ [v] := by simp only [step,v,arg_sem]
    cases hd : drop g.op (args a g) with
    | some z =>
      have vz := drop_sem x _ _ _ hd
      have va : valid (a++[z]) x.length := by
        intro i hi
        rcases List.mem_append.mp hi with ha | hz
        · exact validity _ ha
        · have he : wire i = z := by simpa using hz
          subst z
          exact args_valid a g _ validity _ (drop_mem _ _ _ hd)
      simpa only [List.foldl_cons,eq,plan,hd,List.map_append,List.map_cons,List.map_nil,← vz] using ih (a++[z]) x va tail
    | none =>
      let y := x ++ [v]
      have hy : y.length = x.length+1 := by simp [y]
      have gate : step x (wired g (args a g) x.length) = y := by
        unfold step wired
        rw [wired_sem x _ _ hd (by simpa using opok) (by simpa [args] using sz) (fun h => by simpa [args] using one h)]
      have mapped : (a++[wire x.length]).map (rd y) = a.map (rd x)++[v] := by
        simp [y,prefix_rd x a v validity,rd,List.getD_eq_getElem?_getD]
      have va : valid (a++[wire x.length]) y.length := by
        intro i hi
        rcases List.mem_append.mp hi with ha | haz
        · have hi := validity _ ha
          omega
        · have hi : i=x.length := by simpa using haz
          omega
      have next := ih (a++[wire x.length]) y va tail
      rw [mapped,hy] at next
      simpa only [List.foldl_cons,eq,plan,hd,gate] using next


theorem plan_size (gs : List Gate) (a : List Ref) (lim : Nat) :
    (plan lim a gs).1.length ≤ gs.length := by
  induction gs generalizing a lim with
  | nil => exact Nat.le_refl _
  | cons g gs ih =>
    cases hd : drop g.op (args a g) with
    | some z => simpa only [plan,hd,List.length_cons] using (ih (a++[z]) lim).trans (Nat.le_succ _)
    | none => simpa only [plan,hd,List.length_cons] using Nat.succ_le_succ (ih (a++[wire lim]) (lim+1))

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

private theorem must_drop {op : GateOp} {as : List Ref} (hop : op=.and ∨ op=.or ∨ op=.not)
    (sz : as.length≤2) (unary : op=.not → as.length≤1) (hz : low ∈ as) : ∃z, drop op as=some z := by
  rcases as with _|⟨a,as⟩
  · simp at hz
  rcases as with _|⟨b,as⟩
  · cases a <;> rcases hop with rfl|rfl|rfl <;> simp_all [drop]
  rcases as with _|⟨c,as⟩
  · cases a <;> cases b <;> rcases hop with rfl|rfl|rfl <;> simp_all [drop]
  · simp at sz

theorem plan_strict (gs : List Gate) (a : List Ref) (lim p : Nat)
    (validp : p < a.length) (pinned : a.getD p low=low)
    (ok : ∀ g∈gs, legal g) (used : ∃ g∈gs, p∈g.inputs) :
    (plan lim a gs).1.length < gs.length := by
  induction gs generalizing lim a with
  | nil => simp at used
  | cons g gs ih =>
    have tail : ∀ k∈gs, legal k := fun k hk => ok k (List.mem_cons_of_mem _ hk)
    by_cases hp : p∈g.inputs
    · have hz : low ∈ args a g := List.mem_map.mpr ⟨p,hp,pinned⟩
      obtain ⟨hop,sz,one⟩ := ok g (by simp)
      obtain ⟨z, hd⟩ := must_drop (by simpa using hop) (by simpa [args] using sz) (fun h => by simpa [args] using one h) hz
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
    (a.map (rd x)).getD i false = rd x (a.getD i low) := by
  simpa [args] using arg_sem x a ⟨.or,[i]⟩

private theorem wire_count (gs : List Gate) (x : List Bool) :
    (gs.foldl step x).length = x.length+gs.length := by
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih => simp [ih,step]; omega



noncomputable def cleanGate (g : Gate) : Gate := by
  classical
  exact ⟨g.op,if g.op=.not then g.inputs.take 1 else g.inputs⟩
noncomputable def clean (C : Circuit) : Circuit := ⟨C.gates.map cleanGate,C.output⟩

theorem clean_eval (C : Circuit) (x : List Bool) : (clean C).eval x=C.eval x := by
  have go (gs : List Gate) (y : List Bool) : (gs.map cleanGate).foldl step y=gs.foldl step y := by
    induction gs generalizing y with
    | nil => rfl
    | cons g gs ih =>
      simp only [List.map_cons,List.foldl_cons,ih]
      have eq : step y (cleanGate g)=step y g := by
        by_cases h : g.op=.not
        · rcases g with ⟨op,ins⟩
          dsimp at h;subst op
          cases ins <;> simp [step,cleanGate,GateOp.eval]
        · simp [step,cleanGate,h]
      rw [eq]
  exact congrArg (fun z : List Bool => z.getD C.output false) (go C.gates x)

theorem clean_legal (C : Circuit) (h : FanInTwo C) : ∀g∈(clean C).gates,legal g := by
  intro g hg
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hg
  obtain ⟨hop,sz⟩:=h q hq
  by_cases hn : q.op=.not <;> simp [legal,cleanGate,hn,hop,sz]

def specialize (n : Nat) (a : List Ref) (C : Circuit) : Circuit :=
  let w:=plan n a C.gates
  ⟨w.1,index (n+w.1.length) (w.2.getD C.output low)⟩

theorem output_value (C : Circuit) (a : List Ref) (x : List Bool) (va : valid a x.length)
    (hg : ∀g∈C.gates,legal g) :
    C.eval (a.map (rd x)) =
      rd ((plan x.length a C.gates).1.foldl step x) ((plan x.length a C.gates).2.getD C.output low) := by
  change (C.gates.foldl step (a.map (rd x))).getD C.output false=_
  rw [plan_sound _ _ _ va hg,lookup_map]

theorem specialized_eval (C : Circuit) (a : List Ref) (x : List Bool) (va : valid a x.length)
    (hg : ∀g∈C.gates,legal g)
    (hn : (plan x.length a C.gates).2.getD C.output low ≠ high) :
    (specialize x.length a C).eval x=C.eval (a.map (rd x)) := by
  rw [output_value C a x va hg]
  let b:=plan x.length a C.gates
  let y:=b.1.foldl step x
  have hy : y.length=x.length+b.1.length := wire_count _ _
  change y.getD (index (x.length+b.1.length) (b.2.getD C.output low)) false=rd y (b.2.getD C.output low)
  cases e : b.2.getD C.output low with
  | wire j => rfl
  | high => exact (hn e).elim
  | low => simp [index,rd,←hy,List.getD_eq_getElem?_getD]

def agreeOff (p : Nat) (x y : List Bool) := x.length=y.length ∧ ∀i,i≠p → x.getD i false=y.getD i false

private theorem step_agree {p} (g : Gate) (x y : List Bool) (h : agreeOff p x y) (skip : p∉g.inputs) :
    agreeOff p (step x g) (step y g) := by
  have same : g.inputs.map (fun i => x.getD i false)=g.inputs.map (fun i => y.getD i false) :=
    List.map_congr_left (fun i hi => h.2 i (fun e => skip (e ▸ hi)))
  refine ⟨by simp [step,h.1],?_⟩
  intro i hi
  by_cases hh : i<x.length
  · rw [step,step,List.getD_append _ _ _ _ hh,List.getD_append _ _ _ _ (h.1 ▸ hh)]
    exact h.2 i hi
  · simp only [step,same]
    simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_of_not_gt hh),
      List.getElem?_append_right (show y.length ≤ i by have := h.1;omega),h.1]

private theorem hold_raw (gs : List Gate) (x : List Bool) (p : Nat) (hp : p<x.length) :
    (gs.foldl step x).getD p false=x.getD p false := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons,ih _ (by simp [step];omega)]
    exact List.getD_append _ _ _ _ hp

theorem uses_pin (C : Circuit) (p : Nat) (x y z : List Bool)
    (h : agreeOff p x y) (ne : C.eval x≠C.eval y)
    (hz : p<z.length) (raw : C.eval z≠z.getD p false) : ∃g∈C.gates,p∈g.inputs := by
  by_contra! no
  have run (gs : List Gate) (a b : List Bool) (same : agreeOff p a b) (skip : ∀g∈gs,p∉g.inputs) :
      agreeOff p (gs.foldl step a) (gs.foldl step b) := by
    induction gs generalizing a b with
    | nil => exact same
    | cons g gs ih =>
      exact ih _ _ (step_agree _ _ _ same (skip g (by simp))) (fun q hq => skip q (by simp [hq]))
  by_cases hraw : C.output=p
  · apply raw
    change (C.gates.foldl step z).getD C.output false=_
    rw [hraw,hold_raw _ _ _ hz]
  · exact ne ((run C.gates x y h no).2 C.output hraw)

theorem shrink (C : Circuit) (hc : FanInTwo C) (n p : Nat) (a : List Ref)
    (va : valid a n) (hp : p<a.length) (pin : a.getD p low=low)
    (sensitive : ∃x y,agreeOff p x y ∧ C.eval x≠C.eval y)
    (other : ∃z,p<z.length ∧ C.eval z≠z.getD p false)
    (not_true : ∃x : List Bool,x.length=n ∧ C.eval (a.map (rd x))=false) :
    ∃D : Circuit,FanInTwo D ∧ D.size<C.size ∧ ∀x : List Bool,x.length=n → D.eval x=C.eval (a.map (rd x)) := by
  let E:=clean C
  have he : ∀z,E.eval z=C.eval z := clean_eval C
  have ge := clean_legal C hc
  obtain ⟨x,y,h,ne⟩:=sensitive
  obtain ⟨z,hz,raw⟩:=other
  have use:=uses_pin E p x y z h (by simpa only [he] using ne) hz (by simpa only [he] using raw)
  let D:=specialize n a E
  refine ⟨D,?_,?_,?_⟩
  · intro g hg
    have ok:=plan_legal E.gates a n ge g hg
    exact ⟨ok.1,ok.2.1⟩
  · have small := plan_strict E.gates a n p hp pin ge use
    simpa [D,specialize,E,clean,Circuit.size] using small
  · obtain ⟨w,hw,hv⟩:=not_true
    have entry := output_value E a w (hw ▸ va) ge
    rw [hw,he,hv] at entry
    have no : (plan n a E.gates).2.getD E.output low≠high := by
      intro eq;rw [eq] at entry;contradiction
    intro w hw
    have ans:=specialized_eval E a w (hw ▸ va) ge (by simpa only [hw] using no)
    simpa only [hw,he,D] using ans
end BooleanPin

namespace VertexFive
open BooleanPin BooleanPin.Ref PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def sample {n} (i j : Fin n) := List.ofFn (fun k : Fin n => decide (k=i ∨ k=j))
def G {n} (m : Nat) (i j : Fin n) := m.testBit (n*min i.val j.val+max i.val j.val)
def embed (i : Fin 5) : Fin 6 := [ (1 : Fin 6), (2 : Fin 6), (3 : Fin 6), (4 : Fin 6), (5 : Fin 6) ].getD i.val 0
def wires : List Ref := [low,wire 0,wire 1,wire 2,wire 3,wire 4]
theorem project :
    ∀i j : Fin 5,wires.map (rd (sample i j))=sample (embed i) (embed j) ∧
      G 6375847 (embed i) (embed j)=G 12627 i j := by decide +kernel
theorem sensitive : agreeOff 0 (sample (3:Fin 6) 3) (sample (3:Fin 6) 0) := by
  refine ⟨rfl,?_⟩
  intro i diff
  by_cases small : i<6
  · have he : ∀k : Fin 6,k.val≠0 → (sample (3:Fin 6) 3).getD k.val false=(sample (3:Fin 6) 0).getD k.val false := by decide +kernel
    exact he ⟨i,small⟩ diff
  · have l : (sample (3:Fin 6) 3).length ≤ i := by simp [sample];omega
    have r : (sample (3:Fin 6) 0).length ≤ i := by simp [sample];omega
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none l,List.getElem?_eq_none r]
theorem transfer (C : Circuit) (hc : FanInTwo C)
    (he : ∀i j : Fin 6,C.eval (sample i j)=G 6375847 i j) :
    ∃D : Circuit, FanInTwo D ∧ D.size<C.size ∧ ∀i j : Fin 5,D.eval (sample i j)=G 12627 i j := by
  have good : valid wires 5 := by intro i hi;simp [wires] at hi;omega
  obtain ⟨D,hg,less,sim⟩:=shrink C hc 5 0 wires good (by decide) (by decide)
    ⟨sample (3:Fin 6) 3,sample (3:Fin 6) 0,sensitive,by rw [he,he];decide⟩
    ⟨sample (0:Fin 6) 3,by decide,by rw [he];decide⟩
    ⟨sample (0:Fin 5) 2,by decide,by rw [(project 0 2).1,he];decide⟩
  refine ⟨D,hg,less,?_⟩
  intro i j
  rw [sim _ (by simp [sample]),(project i j).1,he,(project i j).2]
end VertexFive
end PEqualNP.Outside.L_meta_100302

theorem PEqualNP.Outside.L_meta_100302 : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6375847 : ℕ).testBit (6 * min i.val j.val + max i.val j.val))) := by
  rintro ⟨C, hc, hs, he⟩
  obtain ⟨D, hd, hsize, table⟩ := PEqualNP.Outside.L_meta_100302.VertexFive.transfer C hc he
  exact PEqualNP.Outside.L_meta_100302.Minor ⟨D, hd, by omega, table⟩
