import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160739

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [5, 6]⟩, ⟨GateOp.and, [3, 2]⟩, ⟨GateOp.or, [8, 7]⟩,
    ⟨GateOp.and, [9, 0]⟩, ⟨GateOp.not, [10]⟩], 11⟩

theorem witness_fanInTwo : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_size : witness.size ≤ 7 := by
  decide +kernel

theorem witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) =
    (6148915421559873535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_160739

theorem PEqualNP.Outside.L_meta_160739 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148915421559873535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_160739.witness, PEqualNP.Outside.L_meta_160739.witness_fanInTwo,
    PEqualNP.Outside.L_meta_160739.witness_size, PEqualNP.Outside.L_meta_160739.witness_eval⟩
