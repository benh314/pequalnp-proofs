import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54930

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [1, 5]⟩, ⟨GateOp.not, [2]⟩, ⟨GateOp.and, [0, 6]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.not, [14]⟩, ⟨GateOp.or, [13, 15]⟩], 16⟩

theorem wit_ok : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp

set_option maxRecDepth 100000 in
theorem main_aux : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (50750 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨wit, wit_ok, by decide, ?_⟩
  decide +kernel

end PEqualNP.Outside.L_meta_54930

theorem PEqualNP.Outside.L_meta_54930 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (50750 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :=
  PEqualNP.Outside.L_meta_54930.main_aux
