import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_162425

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [5, 1]⟩, ⟨GateOp.and, [5, 2]⟩, ⟨GateOp.and, [7, 6]⟩, ⟨GateOp.not, [8]⟩,
    ⟨GateOp.or, [4, 0]⟩, ⟨GateOp.and, [10, 9]⟩], 11⟩

theorem witness_fanInTwo : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_size : witness.size ≤ 6 := by
  decide +kernel

theorem witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) =
    (4557407712094169770 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_162425

theorem PEqualNP.Outside.L_meta_162425 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557407712094169770 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_162425.witness, PEqualNP.Outside.L_meta_162425.witness_fanInTwo,
    PEqualNP.Outside.L_meta_162425.witness_size, PEqualNP.Outside.L_meta_162425.witness_eval⟩
