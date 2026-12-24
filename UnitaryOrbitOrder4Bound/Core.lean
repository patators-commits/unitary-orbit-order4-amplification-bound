module

public import UnitaryOrbitOrder4Bound.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Matrix.Block
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Abel

@[expose] public section

namespace UnitaryOrbitAmplification

open scoped Matrix.Norms.L2Operator

section OrderFour

noncomputable section

open scoped Matrix BigOperators
open Matrix (diagonal)

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

abbrev Mat (ι : Type) := Matrix ι ι ℂ
abbrev I4 := Fin 4
abbrev Ix (k : ℕ) := Fin 4 × Fin k

def C : ℝ := 545849 / 500000

lemma C_pos : 0 < C := by
  norm_num [C]

lemma sq_mono_real {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    x ^ 2 ≤ y ^ 2 := by
  simpa only [pow_two] using mul_self_le_mul_self hx h


lemma polynomial (t : ℝ) (ht : 0 ≤ t) :
    (1 + t ^ 2) ^ 2 ≤ C ^ 2 * (1 + 2 * t ^ 3 + t ^ 4) := by
  let u : ℝ := 5293 / 10000
  let b : ℝ := -2 + 2 * (C ^ 2 - 1) * u ^ 2 + 4 * C ^ 2 * u
  let e : ℝ := C ^ 2 * u ^ 2
  let d : ℝ := (C ^ 2 - 1) * (1 - u ^ 4)
  have hb : 0 < b := by
    norm_num [b, u, C]
  have hd : 0 ≤ b * d - e ^ 2 := by
    norm_num [b, d, e, u, C]
  have hq : 0 ≤ b * t ^ 2 - 2 * e * t + d := by
    apply le_of_mul_le_mul_left _ hb
    rw [mul_zero]
    calc
      0 ≤ (b * t - e) ^ 2 + (b * d - e ^ 2) :=
        add_nonneg (sq_nonneg _) hd
      _ = b * (b * t ^ 2 - 2 * e * t + d) := by ring
  have hc : 0 ≤ C ^ 2 - 1 := by
    norm_num [C]
  have h₁ : 0 ≤ (C ^ 2 - 1) * (t ^ 2 - u ^ 2) ^ 2 :=
    mul_nonneg hc (sq_nonneg _)
  have h₂ : 0 ≤ 2 * C ^ 2 * t * (t - u) ^ 2 := by
    positivity
  apply sub_nonneg.mp
  calc
    0 ≤ (C ^ 2 - 1) * (t ^ 2 - u ^ 2) ^ 2
          + 2 * C ^ 2 * t * (t - u) ^ 2
          + (b * t ^ 2 - 2 * e * t + d) :=
      add_nonneg (add_nonneg h₁ h₂) hq
    _ = C ^ 2 * (1 + 2 * t ^ 3 + t ^ 4) - (1 + t ^ 2) ^ 2 := by
      dsimp only [b, d, e]
      ring

lemma scale_bound (m r t : ℝ)
    (ht : 0 ≤ t)
    (he : t ^ 2 * (m + r) = m - r) :
    2 * m ^ 2 ≤
      C ^ 2 * ((1 - t) * r ^ 2 + (1 + t) * (m ^ 2 - r ^ 2)
        + (1 + t) * r ^ 2) := by
  have hr : (1 + t ^ 2) * r = (1 - t ^ 2) * m := by
    apply sub_eq_zero.mp
    calc
      (1 + t ^ 2) * r - (1 - t ^ 2) * m =
          t ^ 2 * (m + r) - (m - r) := by ring
      _ = 0 := sub_eq_zero.mpr he
  apply le_of_mul_le_mul_left _
    (show 0 < (1 + t ^ 2) ^ 2 by positivity)
  calc
    (1 + t ^ 2) ^ 2 * (2 * m ^ 2) ≤
        (C ^ 2 * (1 + 2 * t ^ 3 + t ^ 4)) * (2 * m ^ 2) :=
      mul_le_mul_of_nonneg_right (polynomial t ht) (by positivity)
    _ = C ^ 2 *
        ((1 - t) * ((1 - t ^ 2) * m) ^ 2
          + (1 + t) * ((1 + t ^ 2) * m) ^ 2) := by ring
    _ = (1 + t ^ 2) ^ 2 *
        (C ^ 2 * ((1 - t) * r ^ 2 + (1 + t) * (m ^ 2 - r ^ 2)
          + (1 + t) * r ^ 2)) := by
      rw [← hr]
      ring


def rd (x y : ℂ) : ℝ := x.re * y.re + x.im * y.im

lemma rd_symm (x y : ℂ) : rd x y = rd y x := by
  unfold rd
  ring

lemma rd_zero_left (y : ℂ) : rd 0 y = 0 := by
  simp [rd]

lemma n2 (x : ℂ) :
    ‖x‖ ^ 2 = x.re * x.re + x.im * x.im := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

lemma rd_sq (x y : ℂ) :
    rd x y ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  apply sub_nonneg.mp
  calc
    0 ≤ (x.re * y.im - x.im * y.re) ^ 2 := sq_nonneg _
    _ = ‖x‖ ^ 2 * ‖y‖ ^ 2 - rd x y ^ 2 := by
      rw [n2, n2]
      unfold rd
      ring

def cost (x h u v : ℂ) : ℝ :=
  (1 / 2 : ℝ) * ‖x * u - h * v‖ ^ 2 +
  (1 / 2 : ℝ) * ‖star x * u - star h * v‖ ^ 2

lemma cost_eq (x h u v : ℂ) :
    cost x h u v =
      ‖x‖ ^ 2 * ‖u‖ ^ 2 + ‖h‖ ^ 2 * ‖v‖ ^ 2 -
      2 * rd x h * rd u v := by
  simp only [cost, n2, rd, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im]
  ring

lemma separation (x h : ℂ) (m : ℝ)
    (hm : 0 ≤ m) (h₁ : m ≤ ‖x - h‖) (h₂ : m ≤ ‖x + h‖) :
    0 ≤ ‖x‖ ^ 2 - (m ^ 2 - ‖h‖ ^ 2) ∧
    4 * rd x h ^ 2 ≤ (‖x‖ ^ 2 - (m ^ 2 - ‖h‖ ^ 2)) ^ 2 := by
  let L := ‖x‖ ^ 2 - (m ^ 2 - ‖h‖ ^ 2)
  have ha := sq_mono_real hm h₁
  have hb := sq_mono_real hm h₂
  have hp : 0 ≤ L - 2 * rd x h := by
    calc
      0 ≤ ‖x - h‖ ^ 2 - m ^ 2 := sub_nonneg.mpr ha
      _ = L - 2 * rd x h := by
        dsimp only [L]
        simp only [n2, Complex.sub_re, Complex.sub_im, rd]
        ring
  have hn : 0 ≤ L + 2 * rd x h := by
    calc
      0 ≤ ‖x + h‖ ^ 2 - m ^ 2 := sub_nonneg.mpr hb
      _ = L + 2 * rd x h := by
        dsimp only [L]
        simp only [n2, Complex.add_re, Complex.add_im, rd]
        ring
  constructor
  · change 0 ≤ L
    calc
      0 ≤ ((L - 2 * rd x h) + (L + 2 * rd x h)) / 2 :=
        div_nonneg (add_nonneg hp hn) (by norm_num)
      _ = L := by ring
  · change 4 * rd x h ^ 2 ≤ L ^ 2
    apply sub_nonneg.mp
    calc
      0 ≤ (L - 2 * rd x h) * (L + 2 * rd x h) :=
        mul_nonneg hp hn
      _ = L ^ 2 - 4 * rd x h ^ 2 := by ring

lemma quadratic_form (u v : ℂ) (a b p : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 4 * p ^ 2 ≤ a * b) :
    4 * p * rd u v ≤ a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by
  have hc :
      4 * p ^ 2 * rd u v ^ 2 ≤
        a * b * (‖u‖ ^ 2 * ‖v‖ ^ 2) :=
    mul_le_mul hp (rd_sq u v) (sq_nonneg _) (mul_nonneg ha hb)
  apply le_of_sq_le_sq _
    (add_nonneg (mul_nonneg ha (sq_nonneg _))
      (mul_nonneg hb (sq_nonneg _)))
  apply sub_nonneg.mp
  calc
    0 ≤ (a * ‖u‖ ^ 2 - b * ‖v‖ ^ 2) ^ 2 +
        4 * (a * b * (‖u‖ ^ 2 * ‖v‖ ^ 2)
          - 4 * p ^ 2 * rd u v ^ 2) :=
      add_nonneg (sq_nonneg _)
        (mul_nonneg (by norm_num) (sub_nonneg.mpr hc))
    _ = (a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2) ^ 2 -
        (4 * p * rd u v) ^ 2 := by ring

lemma determinant_bound (s r m t p : ℝ)
    (hs : 0 ≤ s)
    (ht : 0 ≤ t) (ht₁ : t ≤ 1)
    (he : t ^ 2 * (m + r) = m - r)
    (hq : 0 ≤ s - (m ^ 2 - r ^ 2))
    (hp : 4 * p ^ 2 ≤ (s - (m ^ 2 - r ^ 2)) ^ 2)
    (hc : p ^ 2 ≤ s * r ^ 2) :
    4 * p ^ 2 ≤
      ((1 + t) * (s - (m ^ 2 - r ^ 2))) * ((1 - t) * s) := by
  by_cases h : s ≤ (m + r) ^ 2
  · have h₁ : t ^ 2 * s ≤ m ^ 2 - r ^ 2 := by
      calc
        t ^ 2 * s ≤ t ^ 2 * (m + r) ^ 2 :=
          mul_le_mul_of_nonneg_left h (sq_nonneg _)
        _ = (t ^ 2 * (m + r)) * (m + r) := by ring
        _ = m ^ 2 - r ^ 2 := by
          rw [he]
          ring
    have hu :
        s - (m ^ 2 - r ^ 2) ≤ (1 - t ^ 2) * s := by
      calc
        s - (m ^ 2 - r ^ 2) ≤ s - t ^ 2 * s :=
          sub_le_sub le_rfl h₁
        _ = (1 - t ^ 2) * s := by ring
    calc
      4 * p ^ 2 ≤ (s - (m ^ 2 - r ^ 2)) ^ 2 := hp
      _ = (s - (m ^ 2 - r ^ 2)) * (s - (m ^ 2 - r ^ 2)) := by ring
      _ ≤ (s - (m ^ 2 - r ^ 2)) * ((1 - t ^ 2) * s) :=
        mul_le_mul_of_nonneg_left hu hq
      _ = _ := by ring
  · have ht₂ : 0 ≤ 1 - t ^ 2 := by
      apply sub_nonneg.mpr
      simpa only [one_pow] using sq_mono_real ht ht₁
    have he' : (1 - t ^ 2) * (m + r) = 2 * r := by
      rw [sub_mul, one_mul, he]
      ring
    have hu : 4 * r ^ 2 ≤ (1 - t ^ 2) * (s - (m ^ 2 - r ^ 2)) := by
      calc
        4 * r ^ 2 = (2 * r) * (2 * r) := by ring
        _ = ((1 - t ^ 2) * (m + r)) * (2 * r) :=
          congrArg (fun z : ℝ => z * (2 * r)) he'.symm
        _ = (1 - t ^ 2) * ((m + r) ^ 2 - (m ^ 2 - r ^ 2)) := by
          ring
        _ ≤ (1 - t ^ 2) * (s - (m ^ 2 - r ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (sub_le_sub (le_of_not_ge h) le_rfl) ht₂
    calc
      4 * p ^ 2 ≤ 4 * (s * r ^ 2) :=
        mul_le_mul_of_nonneg_left hc (by norm_num)
      _ = 4 * r ^ 2 * s := by ring
      _ ≤ (1 - t ^ 2) * (s - (m ^ 2 - r ^ 2)) * s :=
        mul_le_mul_of_nonneg_right hu hs
      _ = _ := by ring

lemma scalar_weights (h : ℂ) (m : ℝ) (hm : 0 < m) :
    ∃ a b P Q : ℝ,
      0 ≤ a ∧ 0 ≤ b ∧ a + b = 2 ∧
      2 * m ^ 2 ≤ C ^ 2 * (P + Q) ∧
      ∀ x u v : ℂ,
        (u = 0 ∨ (m ≤ ‖x - h‖ ∧ m ≤ ‖x + h‖)) →
        P * ‖u‖ ^ 2 + Q * ‖v‖ ^ 2 ≤
          a * cost x h u v + b * cost x h v u := by
  by_cases hr : m ≤ ‖h‖
  · refine ⟨1, 1, m ^ 2, m ^ 2, by norm_num, by norm_num,
      by norm_num, ?_, ?_⟩
    · have hc : 1 ≤ C ^ 2 := by norm_num [C]
      calc
        2 * m ^ 2 = 1 * (m ^ 2 + m ^ 2) := by ring
        _ ≤ C ^ 2 * (m ^ 2 + m ^ 2) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
    · intro x u v huv
      rw [cost_eq, cost_eq, rd_symm v u]
      rcases huv with hu | ⟨hx₁, hx₂⟩
      · subst u
        have hh := sq_mono_real hm.le hr
        apply sub_nonneg.mp
        calc
          0 ≤ (‖x‖ ^ 2 + (‖h‖ ^ 2 - m ^ 2)) * ‖v‖ ^ 2 :=
            mul_nonneg (add_nonneg (sq_nonneg _) (sub_nonneg.mpr hh))
              (sq_nonneg _)
          _ = _ := by
            simp only [norm_zero, rd_zero_left]
            ring
      · obtain ⟨hq, hp⟩ := separation x h m hm.le hx₁ hx₂
        have hc := quadratic_form u v
          (‖x‖ ^ 2 - (m ^ 2 - ‖h‖ ^ 2))
          (‖x‖ ^ 2 - (m ^ 2 - ‖h‖ ^ 2))
          (rd x h) hq hq (by simpa only [pow_two] using hp)
        apply sub_nonneg.mp
        calc
          0 ≤ (‖x‖ ^ 2 - (m ^ 2 - ‖h‖ ^ 2)) * ‖u‖ ^ 2
              + (‖x‖ ^ 2 - (m ^ 2 - ‖h‖ ^ 2)) * ‖v‖ ^ 2
              - 4 * rd x h * rd u v :=
            sub_nonneg.mpr hc
          _ = _ := by ring
  · have hr' : ‖h‖ < m := lt_of_not_ge hr
    have hd : 0 < m + ‖h‖ := by positivity
    let t := Real.sqrt ((m - ‖h‖) / (m + ‖h‖))
    have ht : 0 ≤ t := Real.sqrt_nonneg _
    have he : t ^ 2 * (m + ‖h‖) = m - ‖h‖ := by
      dsimp only [t]
      rw [Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hr'.le) hd.le),
        div_mul_cancel₀ _ hd.ne']
    have ht₁ : t ≤ 1 := by
      apply le_of_sq_le_sq _ zero_le_one
      apply le_of_mul_le_mul_right _ hd
      rw [he, one_pow, one_mul]
      exact (sub_le_self m (norm_nonneg h)).trans
        (le_add_of_nonneg_right (norm_nonneg h))
    refine ⟨1 + t, 1 - t,
      (1 - t) * ‖h‖ ^ 2 + (1 + t) * (m ^ 2 - ‖h‖ ^ 2),
      (1 + t) * ‖h‖ ^ 2,
      by positivity, sub_nonneg.mpr ht₁, by ring,
      scale_bound m ‖h‖ t ht he, ?_⟩
    intro x u v huv
    rw [cost_eq, cost_eq, rd_symm v u]
    rcases huv with hu | ⟨hx₁, hx₂⟩
    · subst u
      apply sub_nonneg.mp
      calc
        0 ≤ (1 - t) * ‖x‖ ^ 2 * ‖v‖ ^ 2 :=
          mul_nonneg
            (mul_nonneg (sub_nonneg.mpr ht₁) (sq_nonneg _))
            (sq_nonneg _)
        _ = _ := by
          simp only [norm_zero, rd_zero_left]
          ring
    · obtain ⟨hq, hp⟩ := separation x h m hm.le hx₁ hx₂
      have hdet := determinant_bound (‖x‖ ^ 2) ‖h‖ m t (rd x h)
        (sq_nonneg _) ht ht₁ he hq hp (rd_sq x h)
      have hc := quadratic_form u v
        ((1 + t) * (‖x‖ ^ 2 - (m ^ 2 - ‖h‖ ^ 2)))
        ((1 - t) * ‖x‖ ^ 2) (rd x h)
        (mul_nonneg (by positivity) hq)
        (mul_nonneg (sub_nonneg.mpr ht₁) (sq_nonneg _))
        hdet
      apply sub_nonneg.mp
      calc
        0 ≤ ((1 + t) * (‖x‖ ^ 2 - (m ^ 2 - ‖h‖ ^ 2))) * ‖u‖ ^ 2
            + ((1 - t) * ‖x‖ ^ 2) * ‖v‖ ^ 2
            - 4 * rd x h * rd u v :=
          sub_nonneg.mpr hc
        _ = _ := by ring


section Unitary

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Good (U : Mat ι) : Prop :=
  star U * U = 1 ∧ U * star U = 1

lemma Good.adj {U : Mat ι} (hu : Good U) : Good (star U) := by
  unfold Good
  rw [star_star]
  exact ⟨hu.2, hu.1⟩

lemma Good.mul {U V : Mat ι} (hu : Good U) (hv : Good V) :
    Good (U * V) := by
  constructor
  · rw [star_mul, mul_assoc, ← mul_assoc (star U) U V,
      hu.1, one_mul, hv.1]
  · rw [star_mul, mul_assoc, ← mul_assoc V (star V) (star U),
      hv.2, one_mul, hu.2]

lemma Good.amp {U : Mat ι} (hu : Good U) (k : ℕ) :
    Good (amplify k U) := by
  constructor
  · rw [← map_star, ← map_mul, hu.1, map_one]
  · rw [← map_star, ← map_mul, hu.2, map_one]

lemma Good.cancel {U X Y : Mat ι} (hu : Good U)
    (h : U * X = U * Y) : X = Y := by
  have hh := congrArg (fun Z : Mat ι => star U * Z) h
  change star U * (U * X) = star U * (U * Y) at hh
  rw [← mul_assoc, hu.1, one_mul, ← mul_assoc, hu.1, one_mul] at hh
  exact hh

lemma adjoint_intertwine {U A D : Mat ι} (hu : Good U)
    (h : A * U = U * D) :
    star U * A = D * star U := by
  calc
    star U * A = star U * (A * (U * star U)) := by
      rw [hu.2, mul_one]
    _ = star U * (A * U) * star U := by
      simp only [mul_assoc]
    _ = D * star U := by
      rw [h, ← mul_assoc (star U) U, hu.1, one_mul]

omit [Fintype ι] in
lemma star_diag (d : ι → ℂ) :
    star (diagonal d) = diagonal (fun i => star (d i)) := by
  apply Matrix.ext
  intro i j
  change star (diagonal d j i) = _
  by_cases h : i = j
  · subst j
    simp
  · simp [Matrix.diagonal_apply, h, Ne.symm h]

lemma amp_diag (d : ι → ℂ) (k : ℕ) :
    amplify k (diagonal d) =
      diagonal (fun i : ι × Fin k => d i.1) := by
  change Matrix.blockDiagonal (fun _ : Fin k => diagonal d) = _
  apply Matrix.ext
  rintro ⟨i, p⟩ ⟨j, q⟩
  by_cases hij : i = j
  · subst j
    by_cases hpq : p = q
    · subst q
      simp [Matrix.blockDiagonal_apply]
    · simp [Matrix.blockDiagonal_apply, Matrix.diagonal_apply,
        hpq, Ne.symm hpq]
  · by_cases hpq : p = q
    · subst q
      simp [Matrix.blockDiagonal_apply, Matrix.diagonal_apply,
        hij, Ne.symm hij]
    · simp [Matrix.blockDiagonal_apply, Matrix.diagonal_apply,
        hij, Ne.symm hij, hpq, Ne.symm hpq]

variable [Nonempty ι]

lemma Good.nle {U : Mat ι} (hu : Good U) : ‖U‖ ≤ 1 := by
  have h := CStarRing.norm_star_mul_self (x := U)
  rw [hu.1, norm_one] at h
  apply le_of_sq_le_sq _ zero_le_one
  simpa only [pow_two, mul_one] using h.symm.le

lemma Good.left_le {U : Mat ι} (hu : Good U) (X : Mat ι) :
    ‖U * X‖ ≤ ‖X‖ := by
  simpa only [one_mul] using
    (norm_mul_le U X).trans
      (mul_le_mul_of_nonneg_right hu.nle (norm_nonneg X))

lemma Good.normL {U : Mat ι} (hu : Good U) (X : Mat ι) :
    ‖U * X‖ = ‖X‖ := by
  apply le_antisymm (hu.left_le X)
  have h := hu.adj.left_le (U * X)
  rw [← mul_assoc, hu.1, one_mul] at h
  exact h

lemma Good.normR {U : Mat ι} (hu : Good U) (X : Mat ι) :
    ‖X * U‖ = ‖X‖ := by
  have h := hu.adj.normL (star X)
  rw [← star_mul, norm_star, norm_star] at h
  exact h

lemma defect {U : Mat ι} (hu : Good U) (A B : Mat ι) :
    ‖A - star U * B * U‖ = ‖B * U - U * A‖ := by
  rw [← hu.normL (A - star U * B * U), mul_sub,
    ← mul_assoc U (star U * B) U,
    ← mul_assoc U (star U) B, hu.2, one_mul, norm_sub_rev]

lemma defect_star {U : Mat ι} (hu : Good U) (A B : Mat ι) :
    ‖star B * U - U * star A‖ = ‖B * U - U * A‖ := by
  rw [← defect hu (star A) (star B), ← defect hu A B,
    ← norm_star (A - star U * B * U)]
  simp only [star_sub, star_mul, star_star, mul_assoc]

lemma defect_flip {U : Mat ι} (hu : Good U) (A B : Mat ι) :
    ‖A * star U - star U * B‖ = ‖B * U - U * A‖ := by
  rw [← hu.normR (A * star U - star U * B),
    sub_mul, mul_assoc A, hu.1, mul_one]
  exact defect hu A B

lemma transport {P Q A B X Y : Mat ι}
    (hp : Good P) (hq : Good Q)
    (ha : A * P = P * X) (hb : B * Q = Q * Y)
    (U : Mat ι) :
    ‖Y * (star Q * U * P) - (star Q * U * P) * X‖ =
      ‖B * U - U * A‖ := by
  calc
    _ = ‖star Q * (B * U - U * A) * P‖ := by
      rw [← mul_assoc Y (star Q * U) P,
        ← mul_assoc Y (star Q) U,
        ← adjoint_intertwine hq hb]
      simp only [mul_sub, sub_mul, mul_assoc, ha]
    _ = _ := by rw [hp.normR, hq.adj.normL]

end Unitary


section Spectrum

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def DiagFor (A P : Mat ι) : Prop :=
  ∃ d : ι → ℂ, A * P = P * diagonal d

lemma diag_sub {A B P : Mat ι} (ha : DiagFor A P)
    (hb : DiagFor B P) : DiagFor (A - B) P := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  refine ⟨fun i => a i - b i, ?_⟩
  rw [sub_mul, ha, hb]
  apply Matrix.ext
  intro i j
  simp only [Matrix.sub_apply, Matrix.mul_diagonal, mul_sub]

lemma diag_smul (c : ℂ) {A P : Mat ι}
    (ha : DiagFor A P) : DiagFor (c • A) P := by
  obtain ⟨a, ha⟩ := ha
  refine ⟨fun i => c * a i, ?_⟩
  rw [smul_mul_assoc, ha]
  apply Matrix.ext
  intro i j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal]
  ring

lemma hermitian_basis {A : Mat ι} (h : star A = A) :
    ∃ P : Mat ι, Good P ∧ DiagFor A P := by
  have hh : Matrix.IsHermitian A := h
  let P : Mat ι := hh.eigenvectorUnitary
  let d : ι → ℂ := fun i => (hh.eigenvalues i : ℂ)
  have hp : Good P := hh.eigenvectorUnitary.property
  have he : A = P * diagonal d * star P := hh.spectral_theorem
  refine ⟨P, hp, d, ?_⟩
  rw [he, mul_assoc (P * diagonal d), hp.1, mul_one]

lemma separating_real (d e : ι → ℂ) :
    ∃ t : ℝ, ∀ i l j k : ι,
      e j + (t : ℂ) * d i = e k + (t : ℂ) * d l →
      d i = d l := by
  let bad : ι × ι × ι × ι → ℝ :=
    fun x =>
      ((e x.2.2.2 - e x.2.2.1) / (d x.1 - d x.2.1)).re
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t ∉ Set.range bad := by
    by_contra! h
    apply (Set.infinite_univ : (Set.univ : Set ℝ).Infinite)
    exact (Set.finite_range bad).subset (fun x _ => h x)
  refine ⟨t, ?_⟩
  intro i l j k h
  by_contra hn
  apply ht
  refine ⟨(i, l, j, k), ?_⟩
  have he : (e k - e j) / (d i - d l) = (t : ℂ) := by
    apply (div_eq_iff (sub_ne_zero.mpr hn)).2
    calc
      e k - e j =
          (e k + (t : ℂ) * d l) - (e j + (t : ℂ) * d i)
            + (t : ℂ) * (d i - d l) := by ring
      _ = _ := by rw [h, sub_self, zero_add]
  change ((e k - e j) / (d i - d l)).re = t
  rw [he, Complex.ofReal_re]

lemma coordinate_spectrum
    (d e f : ι → ℂ) (Y Q R : Mat ι) (t : ℝ)
    (hq : Good Q)
    (hey : Y * Q = Q * diagonal e)
    (hc : diagonal d * Y = Y * diagonal d)
    (hef : (Y + (t : ℂ) • diagonal d) * R = R * diagonal f)
    (i l : ι) (hr : R i l ≠ 0) :
    ∃ j, e j + (t : ℂ) * d i = f l := by
  classical
  let z : ι → ℂ := fun a => if d a = d i then 1 else 0
  let Z := diagonal z
  have hz : Z * Y = Y * Z := by
    apply Matrix.ext
    intro a b
    have he := congrArg (fun X : Mat ι => X a b) hc
    change (diagonal d * Y) a b = (Y * diagonal d) a b at he
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at he
    dsimp only [Z]
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h : d a = d b
    · simp [z, h, mul_comm]
    · have hzero : Y a b = 0 := by
        have hh : (d a - d b) * Y a b = 0 := by
          rw [sub_mul, he, mul_comm (Y a b), sub_self]
        exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr h)
      simp [hzero]
  have hzd : Z * diagonal d = d i • Z := by
    apply Matrix.ext
    intro a b
    dsimp only [Z]
    rw [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst b
      by_cases h : d a = d i <;> simp [z, h]
    · simp [Matrix.diagonal_apply, hab]
  have h₁ :
      Z * ((Y + (t : ℂ) • diagonal d) * R) =
        Y * (Z * R) + ((t : ℂ) * d i) • (Z * R) := by
    rw [add_mul, mul_add, ← mul_assoc Z Y R, hz,
      mul_assoc Y Z R, smul_mul_assoc, mul_smul_comm,
      ← mul_assoc Z (diagonal d) R, hzd, smul_mul_assoc,
      smul_smul]
  rw [hef, ← mul_assoc Z R (diagonal f)] at h₁
  let K := star Q * (Z * R)
  have hrel :
      diagonal e * K + ((t : ℂ) * d i) • K = K * diagonal f := by
    calc
      _ = star Q * (Y * (Z * R) + ((t : ℂ) * d i) • (Z * R)) := by
        dsimp only [K]
        rw [mul_add, mul_smul_comm, ← mul_assoc (star Q) Y,
          adjoint_intertwine hq hey, mul_assoc]
      _ = K * diagonal f := by
        rw [← h₁, ← mul_assoc]
  by_contra hn
  have hk : ∀ j, K j l = 0 := by
    intro j
    have hj : e j + (t : ℂ) * d i ≠ f l :=
      fun h => hn ⟨j, h⟩
    have he := congrArg (fun X : Mat ι => X j l) hrel
    change (diagonal e * K + ((t : ℂ) * d i) • K) j l =
      (K * diagonal f) j l at he
    simp only [Matrix.add_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul] at he
    have hp : (e j + (t : ℂ) * d i - f l) * K j l = 0 := by
      rw [sub_mul, add_mul, he, mul_comm (K j l), sub_self]
    exact (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hj)
  have hqr : Q * K = Z * R := by
    dsimp only [K]
    rw [← mul_assoc, hq.2, one_mul]
  have hzero : (Z * R) i l = 0 := by
    rw [← hqr, Matrix.mul_apply]
    simp [hk]
  apply hr
  simpa [Z, z, Matrix.diagonal_mul] using hzero

lemma simultaneous {S T : Mat ι}
    (hs : star S = S) (ht : star T = T)
    (hc : S * T = T * S) :
    ∃ P : Mat ι, Good P ∧ DiagFor S P ∧ DiagFor T P := by
  classical
  obtain ⟨P, hp, d, ep⟩ := hermitian_basis hs
  let Y := star P * T * P
  have hy : star Y = Y := by
    simp only [Y, star_mul, star_star, ht, mul_assoc]
  have ey : T * P = P * Y := by
    dsimp only [Y]
    rw [← mul_assoc P, ← mul_assoc P, hp.2, one_mul]
  have hd : star (diagonal d) = diagonal d := by
    have h : diagonal d = star P * S * P := by
      rw [mul_assoc, ep, ← mul_assoc (star P) P, hp.1, one_mul]
    rw [h]
    simp only [star_mul, star_star, hs, mul_assoc]
  have hcy : diagonal d * Y = Y * diagonal d := by
    apply hp.cancel
    calc
      P * (diagonal d * Y) = S * (T * P) := by
        rw [← mul_assoc, ← ep, mul_assoc, ← ey]
      _ = T * (S * P) := by rw [← mul_assoc, hc, mul_assoc]
      _ = P * (Y * diagonal d) := by
        rw [ep, ← mul_assoc T P, ey, mul_assoc]
  obtain ⟨Q, hq, e, eq⟩ := hermitian_basis hy
  obtain ⟨t, hsep⟩ := separating_real d e
  have hf : star (Y + (t : ℂ) • diagonal d) =
      Y + (t : ℂ) • diagonal d := by
    have hreal : star (t : ℂ) = (t : ℂ) := by simp
    rw [star_add, hy, star_smul, hd, hreal]
  obtain ⟨R, hr, f, ef⟩ := hermitian_basis hf
  have each : ∀ l, ∃ c : ℂ, ∀ i, R i l ≠ 0 → d i = c := by
    intro l
    by_cases h : ∃ i, R i l ≠ 0
    · obtain ⟨i, hi⟩ := h
      obtain ⟨j, hj⟩ :=
        coordinate_spectrum d e f Y Q R t hq eq hcy ef i l hi
      refine ⟨d i, ?_⟩
      intro a ha
      obtain ⟨b, hb⟩ :=
        coordinate_spectrum d e f Y Q R t hq eq hcy ef a l ha
      exact hsep a i b j (hb.trans hj.symm)
    · refine ⟨0, ?_⟩
      intro i hi
      exact (h ⟨i, hi⟩).elim
  let c : ι → ℂ := fun l => (each l).choose
  have ed : diagonal d * R = R * diagonal c := by
    apply Matrix.ext
    intro i l
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h : R i l = 0
    · simp [h]
    · have hdi : d i = c l := (each l).choose_spec i h
      rw [hdi, mul_comm]
  have hdy : DiagFor Y R := by
    have h₁ : DiagFor (Y + (t : ℂ) • diagonal d) R := ⟨f, ef⟩
    have h₂ : DiagFor (diagonal d) R := ⟨c, ed⟩
    have h₃ := diag_sub h₁ (diag_smul (t : ℂ) h₂)
    rw [add_sub_cancel_right] at h₃
    exact h₃
  obtain ⟨g, eg⟩ := hdy
  refine ⟨P * R, hp.mul hr, ⟨c, ?_⟩, ⟨g, ?_⟩⟩
  · rw [← mul_assoc, ep, mul_assoc, ed, ← mul_assoc]
  · rw [← mul_assoc, ey, mul_assoc, eg, ← mul_assoc]

lemma normal_basis {A : Mat ι} (ha : IsStarNormal A) :
    ∃ P : Mat ι, Good P ∧ DiagFor A P := by
  rcases ha with ⟨hc⟩
  change star A * A = A * star A at hc
  let S := A + star A
  let T := Complex.I • (A - star A)
  have hs : star S = S := by
    dsimp only [S]
    rw [star_add, star_star, add_comm]
  have ht : star T = T := by
    have hi : star Complex.I = -Complex.I := by simp
    dsimp only [T]
    rw [star_smul, hi, star_sub, star_star,
      neg_smul, ← smul_neg, neg_sub]
  have hst : S * T = T * S := by
    dsimp only [S, T]
    rw [mul_smul_comm, smul_mul_assoc]
    apply congrArg (fun X : Mat ι => Complex.I • X)
    simp only [add_mul, mul_add, sub_mul, mul_sub, hc] <;> abel
  obtain ⟨P, hp, h₁, h₂⟩ := simultaneous hs ht hst
  have he : (2 : ℂ) • A = S - Complex.I • T := by
    dsimp only [S, T]
    rw [smul_smul, Complex.I_mul_I, neg_one_smul,
      sub_neg_eq_add, two_smul]
    abel
  have hh := diag_smul ((2 : ℂ)⁻¹)
    (diag_sub h₁ (diag_smul Complex.I h₂))
  rw [← he, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0),
    one_smul] at hh
  exact ⟨P, hp, hh⟩

end Spectrum


section Energy

variable {ι : Type} [Fintype ι]

def mass (w : ι → ℂ) : ℝ := ∑ i, ‖w i‖ ^ 2

lemma mass_pos {w : ι → ℂ} (hw : w ≠ 0) : 0 < mass w := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  unfold mass
  exact Finset.sum_pos' (fun j _ => sq_nonneg _)
    ⟨i, Finset.mem_univ i, pow_pos (norm_pos_iff.mpr hi) 2⟩

lemma euclidean_sq (x : EuclideanSpace ℂ ι) :
    ‖x‖ ^ 2 = mass (fun i => x i) := by
  unfold mass
  rw [EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg ‖x i‖))]

variable [DecidableEq ι]

def asOp (D : Mat ι) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  (Matrix.toEuclideanLin D).toContinuousLinearMap

lemma asOp_norm (D : Mat ι) : ‖D‖ = ‖asOp D‖ := by
  rfl

lemma asOp_sq (D : Mat ι) (x : EuclideanSpace ℂ ι) :
    ‖asOp D x‖ ^ 2 = mass (D *ᵥ (fun i => x i)) := by
  exact euclidean_sq (asOp D x)

lemma operator_bound (D : Mat ι) (w : ι → ℂ)
    {d : ℝ} (hd : ‖D‖ ≤ d) :
    mass (D *ᵥ w) ≤ d ^ 2 * mass w := by
  let x : EuclideanSpace ℂ ι := WithLp.toLp 2 w
  rw [asOp_norm] at hd
  have h : ‖asOp D x‖ ≤ d * ‖x‖ :=
    ((asOp D).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hd (norm_nonneg x))
  have hsq := sq_mono_real (norm_nonneg (asOp D x)) h
  rw [asOp_sq, mul_pow, euclidean_sq] at hsq
  exact hsq

lemma diagonal_vec (a w : ι → ℂ) (i : ι) :
    (diagonal a *ᵥ w) i = a i * w i := by
  change (∑ j, diagonal a i j * w j) = a i * w i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Matrix.diagonal_apply, Ne.symm hj]
  · simp

lemma diagonal_bound (a : ι → ℂ) {m : ℝ}
    (hm : 0 ≤ m) (ha : ∀ i, ‖a i‖ ≤ m) :
    ‖diagonal a‖ ≤ m := by
  rw [asOp_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ hm
  intro x
  apply le_of_sq_le_sq _ (mul_nonneg hm (norm_nonneg x))
  rw [asOp_sq, mul_pow, euclidean_sq]
  unfold mass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [diagonal_vec, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (sq_mono_real (norm_nonneg _) (ha i)) (sq_nonneg _)

lemma mass_unitary [Nonempty ι] {U : Mat ι}
    (hu : Good U) (w : ι → ℂ) :
    mass (U *ᵥ w) = mass w := by
  have h₁ := operator_bound U w hu.nle
  have h₂ := operator_bound (star U) (U *ᵥ w) hu.adj.nle
  rw [Matrix.mulVec_mulVec, hu.1, Matrix.one_mulVec] at h₂
  simp only [one_pow, one_mul] at h₁ h₂
  exact le_antisymm h₁ h₂

lemma raw_bound (a b : ι → ℂ) (U : Mat ι)
    (w z : ι → ℂ) (μ h : ℂ) (d : ℝ)
    (hd : ‖diagonal b * U - U * diagonal a‖ ≤ d)
    (hw : ∀ j, a j * w j = μ * w j + h * z j) :
    (∑ i, ‖(b i - μ) * (U *ᵥ w) i - h * (U *ᵥ z) i‖ ^ 2)
      ≤ d ^ 2 * mass w := by
  have he (i : ι) :
      (U *ᵥ (diagonal a *ᵥ w)) i =
        μ * (U *ᵥ w) i + h * (U *ᵥ z) i := by
    change (∑ j, U i j * (diagonal a *ᵥ w) j) =
      μ * (∑ j, U i j * w j) + h * (∑ j, U i j * z j)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [diagonal_vec, hw]
    ring
  have eq (i : ι) :
      ((diagonal b * U - U * diagonal a) *ᵥ w) i =
        (b i - μ) * (U *ᵥ w) i - h * (U *ᵥ z) i := by
    rw [Matrix.sub_mulVec, Pi.sub_apply,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      diagonal_vec, he]
    ring
  have hh := operator_bound (diagonal b * U - U * diagonal a) w hd
  simpa only [mass, eq] using hh

lemma averaged_bound [Nonempty ι] (a b : ι → ℂ) (U : Mat ι)
    (hu : Good U) (w z : ι → ℂ) (μ h : ℂ) (d : ℝ)
    (hd : ‖diagonal b * U - U * diagonal a‖ ≤ d)
    (hw : ∀ j, a j * w j = μ * w j + h * z j)
    (hw' : ∀ j, star (a j) * w j = star μ * w j + star h * z j) :
    (∑ i, cost (b i - μ) h ((U *ᵥ w) i) ((U *ᵥ z) i))
      ≤ d ^ 2 * mass w := by
  have h₁ := raw_bound a b U w z μ h d hd hw
  have hs := (defect_star hu (diagonal a) (diagonal b)).le.trans hd
  rw [star_diag, star_diag] at hs
  have h₂ := raw_bound (fun i => star (a i)) (fun i => star (b i))
    U w z (star μ) (star h) d hs hw'
  simp only [cost, star_sub, Finset.sum_add_distrib, ← Finset.mul_sum]
  calc
    _ ≤ (1 / 2 : ℝ) * (d ^ 2 * mass w) +
        (1 / 2 : ℝ) * (d ^ 2 * mass w) :=
      add_le_add
        (mul_le_mul_of_nonneg_left h₁ (by norm_num))
        (mul_le_mul_of_nonneg_left h₂ (by norm_num))
    _ = d ^ 2 * mass w := by ring

end Energy


lemma intersection {k : ℕ} [NeZero k]
    (S T : Finset I4) (U : Mat (Ix k))
    (hst : 4 < S.card + T.card) :
    ∃ w : Ix k → ℂ, w ≠ 0 ∧
      (∀ i, i.1 ∉ S → w i = 0) ∧
      (∀ i, i.1 ∉ T → (U *ᵥ w) i = 0) := by
  classical
  let T' : Finset I4 := Tᶜ
  let E : ((↥S × Fin k) → ℂ) →ₗ[ℂ] (Ix k → ℂ) :=
    { toFun := fun w i =>
        if hi : i.1 ∈ S then w (⟨i.1, hi⟩, i.2) else 0
      map_add' := by
        intro x y
        funext i
        by_cases h : i.1 ∈ S <;> simp [h]
      map_smul' := by
        intro c x
        funext i
        by_cases h : i.1 ∈ S <;> simp [h] }
  let J : (Ix k → ℂ) →ₗ[ℂ] ((↥T' × Fin k) → ℂ) :=
    { toFun := fun w i => w (i.1.val, i.2)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let L := J.comp ((Matrix.toLin' U).comp E)
  have ht : T'.card = 4 - T.card := by
    simp [T', Finset.card_compl, I4]
  have ht₄ : T.card ≤ 4 := by
    simpa [I4] using Finset.card_le_univ T
  have hs : T'.card < S.card := by omega
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hn : ¬ Function.Injective L := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    change Module.finrank ℂ ((↥S × Fin k) → ℂ) ≤
      Module.finrank ℂ ((↥T' × Fin k) → ℂ) at hle
    simp only [Module.finrank_pi, Fintype.card_prod,
      Fintype.card_coe, Fintype.card_fin] at hle
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right hs hk)) hle
  obtain ⟨x, y, hxy, hne⟩ :
      ∃ x y, L x = L y ∧ x ≠ y := by
    by_contra! h
    apply hn
    intro x y he
    exact h x y he
  have hl : L (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  refine ⟨E (x - y), ?_, ?_, ?_⟩
  · intro he
    apply hne
    apply sub_eq_zero.mp
    funext i
    have hh := congrFun he (i.1.val, i.2)
    simpa [E, i.1.property] using hh
  · intro i hi
    simp [E, hi]
  · intro i hi
    have hi' : i.1 ∈ T' := Finset.mem_compl.mpr hi
    exact congrFun hl (⟨i.1, hi'⟩, i.2)

def lift4 (k : ℕ) (a : I4 → ℂ) : Ix k → ℂ :=
  fun i => a i.1


lemma thin_rectangle {k : ℕ} [NeZero k]
    (a b : I4 → ℂ) (U : Mat (Ix k))
    (hu : Good U) (m d : ℝ)
    (hm : 0 < m) (hd₀ : 0 ≤ d) (hgap : C * d < m)
    (hd : ‖diagonal (lift4 k b) * U - U * diagonal (lift4 k a)‖ ≤ d)
    (S T : Finset I4)
    (ht : 3 ≤ T.card) (hst : 4 < S.card + T.card)
    (hfar : ∀ i ∈ S, ∀ j ∈ T, m ≤ ‖a i - b j‖) :
    False := by
  classical
  have ht₄ : T.card ≤ 4 := by
    simpa [I4] using Finset.card_le_univ T
  have hs₀ : 0 < S.card := by omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hs₀
  obtain ⟨l, hl, hp⟩ :
      ∃ l ∈ S, 4 < ({i, l} : Finset I4).card + T.card := by
    by_cases ht' : 4 ≤ T.card
    · refine ⟨i, hi, ?_⟩
      have hc : ({i, i} : Finset I4).card = 1 := by simp
      omega
    · have hs₂ : 1 < S.card := by omega
      have he : 0 < (S.erase i).card := by
        rw [Finset.card_erase_of_mem hi]
        omega
      obtain ⟨l, hl⟩ := Finset.card_pos.mp he
      obtain ⟨hne, hl'⟩ := Finset.mem_erase.mp hl
      refine ⟨l, hl', ?_⟩
      have hcard : ({i, l} : Finset I4).card = 2 := by
        simp [Ne.symm hne]
      omega
  obtain ⟨w, hw, hws, hwt⟩ :=
    intersection ({i, l} : Finset I4) T U hp
  let z : Ix k → ℂ := fun j => if j.1 = i then w j else -w j
  let μ := (a i + a l) / 2
  let h := (a i - a l) / 2
  have ei : a i = μ + h := by
    dsimp only [μ, h]
    ring
  have el : a l = μ - h := by
    dsimp only [μ, h]
    ring
  have rel (F : ℂ → ℂ)
      (hi' : F (a i) = F μ + F h)
      (hl' : F (a l) = F μ - F h) :
      (∀ j : Ix k, F (lift4 k a j) * w j = F μ * w j + F h * z j) ∧
      (∀ j : Ix k, F (lift4 k a j) * z j = F μ * z j + F h * w j) := by
    constructor
    · intro j
      by_cases hji : j.1 = i
      · have hz : z j = w j := by simp [z, hji]
        rw [hz]
        change F (a j.1) * w j = _
        rw [hji, hi']
        ring
      · by_cases hjl : j.1 = l
        · have hz : z j = -w j := by simp [z, hji]
          rw [hz]
          change F (a j.1) * w j = _
          rw [hjl, hl']
          ring
        · have hzero := hws j (by simp [hji, hjl])
          simp [z, hji, hzero]
    · intro j
      by_cases hji : j.1 = i
      · have hz : z j = w j := by simp [z, hji]
        rw [hz]
        change F (a j.1) * w j = _
        rw [hji, hi']
        ring
      · by_cases hjl : j.1 = l
        · have hz : z j = -w j := by simp [z, hji]
          rw [hz]
          change F (a j.1) * -w j = _
          rw [hjl, hl']
          ring
        · have hzero := hws j (by simp [hji, hjl])
          simp [z, hji, hzero]
  have r₁ := rel id ei el
  have r₂ := rel star
    (by rw [ei, star_add])
    (by rw [el, star_sub])
  have hmw : 0 < mass w := mass_pos hw
  have hmz : mass z = mass w := by
    unfold mass
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j.1 = i <;> simp [z, hj]
  let v := U *ᵥ w
  let y := U *ᵥ z
  have hv : mass v = mass w := mass_unitary hu w
  have hy : mass y = mass w := (mass_unitary hu z).trans hmz
  have e₁ :
      (∑ j, cost (lift4 k b j - μ) h (v j) (y j)) ≤
        d ^ 2 * mass w :=
    averaged_bound (lift4 k a) (lift4 k b) U hu w z μ h d hd r₁.1 r₂.1
  have e₂ :
      (∑ j, cost (lift4 k b j - μ) h (y j) (v j)) ≤
        d ^ 2 * mass w := by
    have hh := averaged_bound (lift4 k a) (lift4 k b)
      U hu z w μ h d hd r₁.2 r₂.2
    rw [hmz] at hh
    exact hh
  obtain ⟨α, β, P, Q, hα, hβ, hab, hscale, hlocal⟩ :=
    scalar_weights h m hm
  have hsum :
      (∑ j : Ix k, (P * ‖v j‖ ^ 2 + Q * ‖y j‖ ^ 2)) ≤
      (∑ j : Ix k,
        (α * cost (lift4 k b j - μ) h (v j) (y j) +
         β * cost (lift4 k b j - μ) h (y j) (v j))) := by
    apply Finset.sum_le_sum
    intro j _
    apply hlocal
    by_cases hj : j.1 ∈ T
    · right
      have hx : lift4 k b j - μ - h = -(a i - b j.1) := by
        dsimp only [lift4]
        rw [ei]
        ring
      have hy' : lift4 k b j - μ + h = -(a l - b j.1) := by
        dsimp only [lift4]
        rw [el]
        ring
      rw [hx, hy', norm_neg, norm_neg]
      exact ⟨hfar i hi j.1 hj, hfar l hl j.1 hj⟩
    · left
      exact hwt j hj
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  change P * mass v + Q * mass y ≤
    α * (∑ j, cost (lift4 k b j - μ) h (v j) (y j)) +
    β * (∑ j, cost (lift4 k b j - μ) h (y j) (v j)) at hsum
  rw [hv, hy, ← add_mul] at hsum
  have htotal : (P + Q) * mass w ≤ 2 * d ^ 2 * mass w := by
    calc
      _ ≤ α * (∑ j, cost (lift4 k b j - μ) h (v j) (y j)) +
          β * (∑ j, cost (lift4 k b j - μ) h (y j) (v j)) := hsum
      _ ≤ α * (d ^ 2 * mass w) + β * (d ^ 2 * mass w) :=
        add_le_add (mul_le_mul_of_nonneg_left e₁ hα)
          (mul_le_mul_of_nonneg_left e₂ hβ)
      _ = 2 * d ^ 2 * mass w := by
        rw [← add_mul, hab, mul_assoc]
  have hpq : P + Q ≤ 2 * d ^ 2 :=
    le_of_mul_le_mul_right htotal hmw
  have hfinal : 2 * m ^ 2 ≤ C ^ 2 * (2 * d ^ 2) :=
    hscale.trans (mul_le_mul_of_nonneg_left hpq (sq_nonneg C))
  have hcd : 0 ≤ C * d := mul_nonneg C_pos.le hd₀
  have hmd : m ^ 2 ≤ (C * d) ^ 2 := by
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 by norm_num)
    calc
      2 * m ^ 2 ≤ C ^ 2 * (2 * d ^ 2) := hfinal
      _ = 2 * (C * d) ^ 2 := by ring
  exact (not_le_of_gt hgap) (le_of_sq_le_sq hmd hcd)


lemma matching {k : ℕ} [NeZero k]
    (a b : I4 → ℂ) (U : Mat (Ix k))
    (hu : Good U) (m d : ℝ)
    (hm : 0 < m) (hd₀ : 0 ≤ d) (hgap : C * d < m)
    (hd : ‖diagonal (lift4 k b) * U - U * diagonal (lift4 k a)‖ ≤ d) :
    ∃ e : Equiv.Perm I4, ∀ i, ‖a i - b (e i)‖ < m := by
  classical
  let t : I4 → Finset I4 :=
    fun i => Finset.univ.filter (fun j => ‖a i - b j‖ < m)
  have hall : ∀ S : Finset I4, S.card ≤ (S.biUnion t).card := by
    intro S
    by_contra! h
    let T : Finset I4 := (S.biUnion t)ᶜ
    have hT : T.card = 4 - (S.biUnion t).card := by
      simp [T, Finset.card_compl, I4]
    have hst : 4 < S.card + T.card := by omega
    have hfar : ∀ i ∈ S, ∀ j ∈ T, m ≤ ‖a i - b j‖ := by
      intro i hi j hj
      apply le_of_not_gt
      intro hlt
      have hmem : j ∈ t i := by
        simp [t, hlt]
      have hnot : j ∉ S.biUnion t := Finset.mem_compl.mp hj
      exact hnot (Finset.mem_biUnion.mpr ⟨i, hi, hmem⟩)
    by_cases ht : 3 ≤ T.card
    · exact thin_rectangle a b U hu m d hm hd₀ hgap hd S T ht hst hfar
    · have hs : 3 ≤ S.card := by omega
      have hd' :
          ‖diagonal (lift4 k a) * star U -
            star U * diagonal (lift4 k b)‖ ≤ d :=
        (defect_flip hu (diagonal (lift4 k a))
          (diagonal (lift4 k b))).le.trans hd
      apply thin_rectangle b a (star U) hu.adj m d hm hd₀ hgap hd'
        T S hs (by omega)
      intro j hj i hi
      rw [norm_sub_rev]
      exact hfar i hi j hj
  obtain ⟨f, h₁, h₂⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  have hf : Function.Injective f := by assumption
  have hft : ∀ i, f i ∈ t i := by assumption
  let e : Equiv.Perm I4 :=
    Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩
  refine ⟨e, ?_⟩
  intro i
  change ‖a i - b (f i)‖ < m
  exact (Finset.mem_filter.mp (hft i)).2


section Permutation

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def perm (e : Equiv.Perm ι) : Mat ι :=
  Matrix.of fun i j => if i = e j then 1 else 0

lemma perm_star_mul (e : Equiv.Perm ι) :
    star (perm e) * perm e = 1 := by
  classical
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  change (∑ l, star (if l = e i then (1 : ℂ) else 0) *
    (if l = e j then (1 : ℂ) else 0)) = _
  rw [Finset.sum_eq_single (e i)]
  · simp [Matrix.one_apply]
  · intro l _ hl
    simp [hl]
  · simp

omit [Fintype ι] in
lemma perm_star (e : Equiv.Perm ι) :
    star (perm e) = perm e.symm := by
  apply Matrix.ext
  intro i j
  change star (if j = e i then (1 : ℂ) else 0) =
    (if i = e.symm j then (1 : ℂ) else 0)
  by_cases h : j = e i
  · subst j
    simp
  · have hn : i ≠ e.symm j := by
      intro hh
      apply h
      rw [hh, Equiv.apply_symm_apply]
    simp [h, hn]

lemma perm_good (e : Equiv.Perm ι) : Good (perm e) := by
  refine ⟨perm_star_mul e, ?_⟩
  have h := perm_star_mul e.symm
  rw [← perm_star e, star_star] at h
  exact h

lemma perm_intertwine (b : ι → ℂ) (e : Equiv.Perm ι) :
    diagonal b * perm e = perm e * diagonal (fun i => b (e i)) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : i = e j
  · subst i
    simp [perm]
  · simp [perm, h]

variable [Nonempty ι]

lemma matched_defect (a b : ι → ℂ) (e : Equiv.Perm ι)
    {m : ℝ} (hm : 0 ≤ m)
    (he : ∀ i, ‖a i - b (e i)‖ < m) :
    ‖diagonal b * perm e - perm e * diagonal a‖ ≤ m := by
  have hdiag :
      diagonal (fun i => b (e i)) - diagonal a =
        diagonal (fun i => b (e i) - a i) := by
    apply Matrix.ext
    intro i j
    by_cases h : i = j
    · subst j
      simp
    · simp [h]
  rw [perm_intertwine, ← mul_sub, (perm_good e).normL, hdiag]
  apply diagonal_bound _ hm
  intro i
  rw [norm_sub_rev]
  exact (he i).le

lemma orbit_test (A B U : Mat ι) (hu : Good U) :
    orbitDist A B ≤ ‖B * U - U * A‖ := by
  let V : Matrix.unitaryGroup ι ℂ := ⟨U, hu⟩
  rw [← defect hu A B]
  unfold orbitDist
  apply ciInf_le _ V
  refine ⟨0, ?_⟩
  rintro _ ⟨W, rfl⟩
  exact norm_nonneg _

lemma orbit_matching {A B P Q : Mat ι} {a b : ι → ℂ}
    (hp : Good P) (hq : Good Q)
    (ha : A * P = P * diagonal a)
    (hb : B * Q = Q * diagonal b)
    {m : ℝ} (hm : 0 ≤ m)
    (e : Equiv.Perm ι)
    (he : ∀ i, ‖a i - b (e i)‖ < m) :
    orbitDist A B ≤ m := by
  let U := Q * perm e * star P
  have hu : Good U := (hq.mul (perm_good e)).mul hp.adj
  have hred : star Q * U * P = perm e := by
    dsimp only [U]
    rw [← mul_assoc (star Q) (Q * perm e) (star P),
      ← mul_assoc (star Q) Q (perm e), hq.1, one_mul,
      mul_assoc, hp.1, mul_one]
  apply (orbit_test A B U hu).trans
  rw [← transport hp hq ha hb U, hred]
  exact matched_defect a b e hm he

end Permutation


lemma pointwise_bound (k : ℕ) [NeZero k]
    (A B : Mat I4)
    (ha : IsStarNormal A) (hb : IsStarNormal B)
    (W : Matrix.unitaryGroup (Ix k) ℂ) :
    orbitDist A B ≤ C *
      ‖amplify k A - star (W : Mat (Ix k)) *
        amplify k B * (W : Mat (Ix k))‖ := by
  classical
  obtain ⟨P, hp, a, ea⟩ := normal_basis ha
  obtain ⟨Q, hq, b, eb⟩ := normal_basis hb
  let P' := amplify k P
  let Q' := amplify k Q
  let W' : Mat (Ix k) := W
  have hw : Good W' := W.property
  have hp' : Good P' := hp.amp k
  have hq' : Good Q' := hq.amp k
  have ea' :
      amplify k A * P' = P' * diagonal (lift4 k a) := by
    have h := congrArg (amplify k) ea
    rw [map_mul, map_mul, amp_diag] at h
    exact h
  have eb' :
      amplify k B * Q' = Q' * diagonal (lift4 k b) := by
    have h := congrArg (amplify k) eb
    rw [map_mul, map_mul, amp_diag] at h
    exact h
  let U := star Q' * W' * P'
  have hu : Good U := (hq'.adj.mul hw).mul hp'
  let d := ‖amplify k A - star W' * amplify k B * W'‖
  have hd₀ : 0 ≤ d := norm_nonneg _
  have hd :
      ‖diagonal (lift4 k b) * U - U * diagonal (lift4 k a)‖ ≤ d := by
    exact ((transport hp' hq' ea' eb' W').trans
      (defect hw (amplify k A) (amplify k B)).symm).le
  change orbitDist A B ≤ C * d
  by_contra! h
  obtain ⟨m, hgap, horb⟩ := exists_between h
  have hm : 0 < m :=
    lt_of_le_of_lt (mul_nonneg C_pos.le hd₀) hgap
  obtain ⟨e, he⟩ := matching a b U hu m d hm hd₀ hgap hd
  exact (not_le_of_gt horb) (orbit_matching hp hq ea eb hm.le e he)

end

end OrderFour

theorem order_four_improved_bound :
    ∃ c_rec : ℚ, 1 ≤ c_rec ∧ c_rec ≤ 545849 / 500000 ∧
      ∀ (k : ℕ) [NeZero k] (A B : Matrix (Fin 4) (Fin 4) ℂ),
        IsStarNormal A → IsStarNormal B →
        orbitDist A B ≤ (c_rec : ℝ) * orbitDist (amplify k A) (amplify k B) := by
  refine ⟨545849 / 500000, by norm_num, le_rfl, ?_⟩
  intro k _ A B ha hb
  have hc : ((545849 / 500000 : ℚ) : ℝ) = C := by
    norm_num [C]
  rw [hc, mul_comm, ← div_le_iff₀ C_pos]
  unfold orbitDist
  apply le_ciInf
  intro W
  rw [div_le_iff₀ C_pos, mul_comm]
  exact pointwise_bound k A B ha hb W

theorem order_four_bound_545849_500000 (k : ℕ) (hk : 0 < k)
    (A B : Matrix (Fin 4) (Fin 4) ℂ) (hA : IsStarNormal A) (hB : IsStarNormal B) :
    orbitDist A B ≤ (545849 / 500000 : ℝ) * orbitDist (amplify k A) (amplify k B) := by
  haveI : NeZero k := ⟨Nat.ne_of_gt hk⟩
  have hc : (545849 / 500000 : ℝ) = C := by norm_num [C]
  rw [hc, mul_comm, ← div_le_iff₀ C_pos]
  unfold orbitDist
  apply le_ciInf
  intro W
  rw [div_le_iff₀ C_pos, mul_comm]
  exact pointwise_bound k A B hA hB W

theorem constant_lt_sqrt_two : (545849 / 500000 : ℝ) < Real.sqrt 2 := by
  rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 545849 / 500000 by norm_num)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

end UnitaryOrbitAmplification
