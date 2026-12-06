import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26284

theorem uniqueThird : ∀ a b c d : Fin 3,
    a ≠ b → c ≠ a → c ≠ b → d ≠ a → d ≠ b → c = d := by decide

end PEqualNP.Outside.L_lib_26284

open PEqualNP.Outside.L_lib_26284

theorem PEqualNP.Outside.L_lib_26284 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 4), (0, 5), (0, 7), (0, 8), (1, 2), (1, 3), (1, 4), (1, 8), (2, 4), (2, 9), (3, 6), (3, 8), (4, 6), (5, 7), (5, 9), (6, 7), (8, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro E rfl ⟨col, proper⟩
  have h01 : col 0 ≠ col 1 := proper (0, 1) (by decide)
  have h04 : col 0 ≠ col 4 := proper (0, 4) (by decide)
  have h05 : col 0 ≠ col 5 := proper (0, 5) (by decide)
  have h07 : col 0 ≠ col 7 := proper (0, 7) (by decide)
  have h08 : col 0 ≠ col 8 := proper (0, 8) (by decide)
  have h12 : col 1 ≠ col 2 := proper (1, 2) (by decide)
  have h13 : col 1 ≠ col 3 := proper (1, 3) (by decide)
  have h14 : col 1 ≠ col 4 := proper (1, 4) (by decide)
  have h18 : col 1 ≠ col 8 := proper (1, 8) (by decide)
  have h24 : col 2 ≠ col 4 := proper (2, 4) (by decide)
  have h29 : col 2 ≠ col 9 := proper (2, 9) (by decide)
  have h36 : col 3 ≠ col 6 := proper (3, 6) (by decide)
  have h38 : col 3 ≠ col 8 := proper (3, 8) (by decide)
  have h46 : col 4 ≠ col 6 := proper (4, 6) (by decide)
  have h57 : col 5 ≠ col 7 := proper (5, 7) (by decide)
  have h59 : col 5 ≠ col 9 := proper (5, 9) (by decide)
  have h67 : col 6 ≠ col 7 := proper (6, 7) (by decide)
  have h89 : col 8 ≠ col 9 := proper (8, 9) (by decide)
  have c20 : col 2 = col 0 := uniqueThird _ _ _ _ h14 h12.symm h24 h01 h04
  have c30 : col 3 = col 0 := uniqueThird _ _ _ _ h18 h13.symm h38 h01 h08
  rw [c20] at h29
  rw [c30] at h36
  have c91 : col 9 = col 1 := uniqueThird _ _ _ _ h08 h29.symm h89.symm h01.symm h18
  have c61 : col 6 = col 1 := uniqueThird _ _ _ _ h04 h36.symm h46.symm h01.symm h14
  rw [c91] at h59
  rw [c61] at h67
  exact h57 (uniqueThird _ _ _ _ h01 h05.symm h59 h07.symm h67.symm)
