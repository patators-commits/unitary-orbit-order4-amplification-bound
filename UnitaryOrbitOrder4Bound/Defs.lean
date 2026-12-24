module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Matrix.Block
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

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

end UnitaryOrbitAmplification
