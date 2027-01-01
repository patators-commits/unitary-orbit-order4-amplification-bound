# Sharpened `545849 / 500000` Unitary-Orbit Amplification Bound for Normal Matrices of Order Four

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25634321.svg)](https://doi.org/10.5281/zenodo.25634321)
[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional **Lean 4.37.1 + Mathlib v4.37.1** formalization lowering the unitary-orbit amplification constant for $4 \times 4$ complex normal matrices (`FormalConjectures/Paper/UnitaryOrbitAmplification.lean`, Marcoux & Zhang Question 5.4) from $\sqrt{2} \approx 1.414214$ (`PALOMAR-2026-12-03-000067`) to **`545849 / 500000 = 1.091698`** for all positive block multiplicities $k > 0$.

- **Author:** Aleksei Voskresenskii ([ORCID `0009-0001-8385-9704`](https://orcid.org/0009-0001-8385-9704))
- **Toolchain:** `leanprover/lean4:v4.37.1` + `mathlib4` `v4.37.1`
- **Verification Kernels:** `Lean` (`v4.37.1`), `con-ron`, and `NanoDa` via `lake comparator`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` (`0` `sorry`, `0` `native_decide`)
- **License:** Apache-2.0

---

## Advertised Theorems (`Challenge.lean` / `Solution.lean`)

1. **`UnitaryOrbitAmplification.order_four_bound_545849_500000`** — `orbitDist A B ≤ (545849 / 500000 : ℝ) * orbitDist (amplify k A) (amplify k B)` for all `k > 0` and all `4 × 4` normal matrices `A, B`.
2. **`UnitaryOrbitAmplification.order_four_improved_bound`** — rational witness packaging `1 ≤ c_rec ≤ 545849 / 500000` for all `k` with `[NeZero k]`.
3. **`UnitaryOrbitAmplification.constant_lt_sqrt_two`** — `(545849 / 500000 : ℝ) < Real.sqrt 2`.

---

## Repository Structure

- `Challenge.lean` — standalone human-auditable statement surface importing only `Mathlib`.
- `Solution.lean` — exports all proved theorems matching `Challenge.lean` and `comparator.json`.
- `UnitaryOrbitOrder4Bound/Defs.lean` — shared definitions (`orbitDist`, `amplify`) matching `FormalConjectures/Paper/UnitaryOrbitAmplification.lean`.
- `UnitaryOrbitOrder4Bound/Core.lean` — complete machine-checked proof (`0 sorry`, `0 native_decide`).
- `UnitaryOrbitOrder4Bound.lean` — top-level library module.
- `comparator.json` — `lake comparator` verification contract.
- `formalization.yaml` — Palomar `v0.4` formalization metadata.

---

## Building and Verifying

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

Submissions to Palomar use [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
