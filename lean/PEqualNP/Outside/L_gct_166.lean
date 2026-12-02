import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_gct_166 : (∀ (d q : ℕ) (g : Fin q → MvPolynomial (Fin d) ℂ), 1 ≤ q → (∀ j, MvPolynomial.constantCoeff (g j) = 1) → ∑ j, g j = MvPolynomial.C (q : ℂ) → ∃ s : Finset (MvPolynomial (Fin d) ℂ), Ideal.span (s : Set (MvPolynomial (Fin d) ℂ)) = Ideal.span (Set.range fun j => g j - 1) ∧ s.card + 1 ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range g))) := by
  intro d q g hq hc hsum
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  -- 1 lies in the span of g
  have h1V : (1 : MvPolynomial (Fin d) ℂ) ∈ Submodule.span ℂ (Set.range g) := by
    have e : (1 : MvPolynomial (Fin d) ℂ) = (q : ℂ)⁻¹ • ∑ j, g j := by
      rw [hsum, MvPolynomial.smul_eq_C_mul, ← map_mul, inv_mul_cancel₀ hq0, map_one]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨j, rfl⟩)
  -- the span W of the g_j - 1
  have hWV : Submodule.span ℂ (Set.range fun j => g j - 1) ≤ Submodule.span ℂ (Set.range g) := by
    refine Submodule.span_le.mpr ?_
    rintro x ⟨j, rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨j, rfl⟩) h1V
  -- every element of W has constant coefficient 0
  have hW0 : ∀ x ∈ Submodule.span ℂ (Set.range fun j => g j - 1),
      MvPolynomial.constantCoeff x = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      simp [hc j]
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul a x _ hx => simp [MvPolynomial.smul_eq_C_mul, hx]
  have h1W : (1 : MvPolynomial (Fin d) ℂ) ∉ Submodule.span ℂ (Set.range fun j => g j - 1) := by
    intro h
    have := hW0 1 h
    simp at this
  -- finite dimensionality
  have hfW : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun j => g j - 1)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hfV : FiniteDimensional ℂ (Submodule.span ℂ (Set.range g)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hf1 : FiniteDimensional ℂ (Submodule.span ℂ ({1} : Set (MvPolynomial (Fin d) ℂ))) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
  -- dimension count
  have hdim : Module.finrank ℂ (Submodule.span ℂ (Set.range fun j => g j - 1)) + 1 ≤
      Module.finrank ℂ (Submodule.span ℂ (Set.range g)) := by
    have hdisj : Submodule.span ℂ (Set.range fun j => g j - 1) ⊓
        Submodule.span ℂ ({1} : Set (MvPolynomial (Fin d) ℂ)) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      obtain ⟨hxW, hx1⟩ := hx
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx1
      by_cases ha : a = 0
      · simp [ha]
      · exfalso
        apply h1W
        have key : a⁻¹ • (a • (1 : MvPolynomial (Fin d) ℂ)) ∈
            Submodule.span ℂ (Set.range fun j => g j - 1) := Submodule.smul_mem _ _ hxW
        rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at key
    have hsup : Submodule.span ℂ (Set.range fun j => g j - 1) ⊔
        Submodule.span ℂ ({1} : Set (MvPolynomial (Fin d) ℂ)) ≤ Submodule.span ℂ (Set.range g) := by
      refine sup_le hWV ?_
      refine Submodule.span_le.mpr ?_
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact h1V
    have h := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span ℂ (Set.range fun j => g j - 1))
      (Submodule.span ℂ ({1} : Set (MvPolynomial (Fin d) ℂ)))
    rw [hdisj, finrank_bot, finrank_span_singleton one_ne_zero] at h
    have hmono := Submodule.finrank_mono hsup
    omega
  -- a basis of W generates the same ideal
  let b := Module.finBasis ℂ (Submodule.span ℂ (Set.range fun j => g j - 1))
  refine ⟨Finset.univ.image fun i => ((b i : Submodule.span ℂ (Set.range fun j => g j - 1)) :
    MvPolynomial (Fin d) ℂ), ?_, ?_⟩
  · apply le_antisymm
    · rw [Ideal.span_le]
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      have hmem := (b i).2
      have hle : Submodule.span ℂ (Set.range fun j => g j - 1) ≤
          (Ideal.span (Set.range fun j => g j - 1)).restrictScalars ℂ := by
        refine Submodule.span_le.mpr ?_
        rintro y ⟨j, rfl⟩
        exact Ideal.subset_span ⟨j, rfl⟩
      exact hle hmem
    · rw [Ideal.span_le]
      rintro x ⟨j, rfl⟩
      have hmem : g j - 1 ∈ Submodule.span ℂ (Set.range fun j => g j - 1) :=
        Submodule.subset_span ⟨j, rfl⟩
      have hrep := b.sum_repr (⟨g j - 1, hmem⟩ : Submodule.span ℂ (Set.range fun j => g j - 1))
      have hval : g j - 1 = ∑ i, (b.repr ⟨g j - 1, hmem⟩ i) •
          ((b i : Submodule.span ℂ (Set.range fun j => g j - 1)) : MvPolynomial (Fin d) ℂ) := by
        have h2 := congrArg (fun y : Submodule.span ℂ (Set.range fun j => g j - 1) =>
          (y : MvPolynomial (Fin d) ℂ)) hrep
        simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
        exact h2.symm
      have hsumI : (∑ i, (b.repr ⟨g j - 1, hmem⟩ i) •
          ((b i : Submodule.span ℂ (Set.range fun j => g j - 1)) : MvPolynomial (Fin d) ℂ)) ∈
          Ideal.span ((Finset.univ.image fun i => ((b i :
            Submodule.span ℂ (Set.range fun j => g j - 1)) : MvPolynomial (Fin d) ℂ)) :
            Set (MvPolynomial (Fin d) ℂ)) := by
        refine Ideal.sum_mem _ fun i _ => ?_
        rw [MvPolynomial.smul_eq_C_mul]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by
          rw [Finset.mem_coe]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      rw [← hval] at hsumI
      exact hsumI
  · calc (Finset.univ.image fun i => ((b i : Submodule.span ℂ (Set.range fun j => g j - 1)) :
          MvPolynomial (Fin d) ℂ)).card + 1
        ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range fun j => g j - 1)) + 1 := by
          have := Finset.card_image_le (s := (Finset.univ : Finset (Fin (Module.finrank ℂ
            (Submodule.span ℂ (Set.range fun j => g j - 1)))))) (f := fun i => ((b i :
            Submodule.span ℂ (Set.range fun j => g j - 1)) : MvPolynomial (Fin d) ℂ))
          simp at this ⊢
          omega
      _ ≤ _ := hdim
