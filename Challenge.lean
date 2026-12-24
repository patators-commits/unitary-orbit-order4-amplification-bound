module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Matrix.Block
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# Sharpened `545849 / 500000` Unitary-Orbit Amplification Bound for Normal Matrices of Order Four

Standalone statement surface sharpening the order-four normal matrix unitary-orbit amplification
bound in `FormalConjectures/Paper/UnitaryOrbitAmplification.lean` (Marcoux and Zhang, Question 5.4;
`PALOMAR-2026-12-03-000067`) from `Real.sqrt 2 ≈ 1.41421356` down to the rational constant
`545849 / 500000 = 1.091698` across every positive block-amplification multiplicity `k > 0`.
-/

namespace UnitaryOrbitAmplification

open scoped Matrix.Norms.L2Operator

noncomputable def orbitDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) : ℝ :=
  ⨅ U : Matrix.unitaryGroup ι ℂ, ‖A - star (U : Matrix ι ι ℂ) * B * (U : Matrix ι ι ℂ)‖

def amplify {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ) :
    Matrix ι ι ℂ →⋆ₐ[ℂ] Matrix (ι × Fin k) (ι × Fin k) ℂ where
  toRingHom :=
    (Matrix.blockDiagonalRingHom ι (Fin k) ℂ).comp (Pi.constRingHom (Fin k) (Matrix ι ι ℂ))
  commutes' z := by
    change Matrix.blockDiagonal (fun _ : Fin k ↦ algebraMap ℂ (Matrix ι ι ℂ) z) = _
    simp only [Algebra.algebraMap_eq_smul_one]
    exact (Matrix.blockDiagonal_smul z (1 : Fin k → Matrix ι ι ℂ)).trans
      (by rw [Matrix.blockDiagonal_one])
  map_star' A := (Matrix.blockDiagonal_conjTranspose (fun _ : Fin k ↦ A)).symm

/-- For every positive block repetition `k > 0` and all `4 × 4` complex normal matrices `A, B`,
the unitary-orbit distance `orbitDist A B` is at most `(545849 / 500000)` times the amplified
unitary-orbit distance `orbitDist (amplify k A) (amplify k B)`. -/
theorem order_four_bound_545849_500000 (k : ℕ) (hk : 0 < k)
    (A B : Matrix (Fin 4) (Fin 4) ℂ) (hA : IsStarNormal A) (hB : IsStarNormal B) :
    orbitDist A B ≤ (545849 / 500000 : ℝ) * orbitDist (amplify k A) (amplify k B) := by
  sorry

/-- Rational witness formulation of the order-four unitary-orbit amplification bound with constant
`1 ≤ c_rec ≤ 545849 / 500000`. -/
theorem order_four_improved_bound :
    ∃ c_rec : ℚ, 1 ≤ c_rec ∧ c_rec ≤ 545849 / 500000 ∧
      ∀ (k : ℕ) [NeZero k] (A B : Matrix (Fin 4) (Fin 4) ℂ),
        IsStarNormal A → IsStarNormal B →
        orbitDist A B ≤ (c_rec : ℝ) * orbitDist (amplify k A) (amplify k B) := by
  sorry

/-- The rational amplification constant `545849 / 500000 = 1.091698` strictly improves upon the
previous `Real.sqrt 2` bound (`PALOMAR-2026-12-03-000067`). -/
theorem constant_lt_sqrt_two : (545849 / 500000 : ℝ) < Real.sqrt 2 := by
  sorry

end UnitaryOrbitAmplification
