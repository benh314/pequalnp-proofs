import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58190

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [0, 2]⟩, ⟨GateOp.and, [0, 1]⟩, ⟨GateOp.or, [1, 4]⟩, ⟨GateOp.or, [1, 3]⟩, ⟨GateOp.and, [3, 5]⟩, ⟨GateOp.or, [6, 9]⟩, ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.or, [0, 9]⟩, ⟨GateOp.not, [0]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.or, [10, 15]⟩, ⟨GateOp.not, [16]⟩, ⟨GateOp.and, [11, 17]⟩], 18⟩

theorem wit_ok : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp

set_option maxRecDepth 100000 in
theorem main_aux : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6508217 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨wit, wit_ok, by decide, ?_⟩
  decide +kernel

end PEqualNP.Outside.L_meta_58190

theorem PEqualNP.Outside.L_meta_58190 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6508217 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :=
  PEqualNP.Outside.L_meta_58190.main_aux
