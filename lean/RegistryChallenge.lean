/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

/-!
# Definitions for Free-Fermion Entanglement Lower Bounds

All mathematical definitions referenced by the headline theorem statements for
"Two Balls Minimize Free-Fermion Entanglement Across Every Region and Fermi Sea,
up to a Constant Factor" (Theorem numbers as in version 1 of the paper).
-/

@[expose] public section

namespace FreeFermionEntanglement

open MeasureTheory Set
open scoped RealInnerProductSpace ENNReal Pointwise

/-! ### 1. Continuum `ℝ^d` objects -/

/-- Euclidean space `ℝ^d`. -/
abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Volume `ω_d` of the Euclidean unit ball in `ℝ^d`. -/
noncomputable def omega_d (d : ℕ) : ℝ :=
  volume.real (Metric.ball (0 : Rd d) 1)

/-- Mean particle number `X = (2π)^{-d} |A| |B|` for measurable `A, B ⊂ ℝ^d`. -/
noncomputable def X_cont {d : ℕ} (A B : Set (Rd d)) : ℝ :=
  (volume.real A * volume.real B) / (2 * Real.pi) ^ d

/-- Almost-period function `φ_E(h) = |E \ (E + h)|` in `ℝ^d`. -/
noncomputable def phi_cont {d : ℕ} (E : Set (Rd d)) (h : Rd d) : ℝ :=
  volume.real (E \ (h +ᵥ E))

/-- Sublevel set of almost-periods `S_E(ε) = {h : φ_E(h) ≤ ε}` in `ℝ^d`. -/
def S_cont {d : ℕ} (E : Set (Rd d)) (ε : ℝ) : Set (Rd d) :=
  {h : Rd d | phi_cont E h ≤ ε}

/-- Physics-convention Fourier transform `f̂(h) = ∫ f(p) e^{-i ⟨p, h⟩} dp` on `ℝ^d`. -/
noncomputable def hatFn_cont {d : ℕ} (f : Rd d → ℝ) (h : Rd d) : ℂ :=
  ∫ p : Rd d, (f p : ℂ) * Complex.exp (-(Complex.I * (inner ℝ p h : ℂ)))

/-- Physics-convention Fourier transform of the indicator `𝟏_B`:
`𝟏̂_B(h) = ∫_B e^{-i ⟨p, h⟩} dp`. -/
noncomputable def hatInd_cont {d : ℕ} (B : Set (Rd d)) (h : Rd d) : ℂ :=
  ∫ p in B, Complex.exp (-(Complex.I * (inner ℝ p h : ℂ)))

/-- Continuum Fourier concentration variance
`𝒱(A, B) = Tr(T - T²) = ‖(1 - P_A) Q_B P_A‖_HS² = (2π)^{-2d} ∫_A ∫_{Aᶜ} |𝟏̂_B(y - x)|² dx dy`. -/
noncomputable def V_cont {d : ℕ} (A B : Set (Rd d)) : ℝ :=
  ((2 * Real.pi) ^ (2 * d))⁻¹ *
    ∫ y in A, ∫ x in Aᶜ, ‖hatInd_cont B (y - x)‖ ^ 2

/-- Mean particle number `X = (2π)^{-d} |A| ∫ b(p) dp` for a translation-invariant
determinantal point process with symbol `0 ≤ b ≤ 1`. -/
noncomputable def X_dpp {d : ℕ} (A : Set (Rd d)) (b : Rd d → ℝ) : ℝ :=
  (volume.real A * ∫ p : Rd d, b p) / (2 * Real.pi) ^ d

/-- Hilbert–Schmidt norm squared `Tr(T²) = (2π)^{-2d} ∫_A ∫_A |b̂(y - x)|² dx dy`
for `T = P_A b(-i∇) P_A`. -/
noncomputable def TrT2_dpp {d : ℕ} (A : Set (Rd d)) (b : Rd d → ℝ) : ℝ :=
  ((2 * Real.pi) ^ (2 * d))⁻¹ *
    ∫ y in A, ∫ x in A, ‖hatFn_cont b (y - x)‖ ^ 2

/-- Particle number variance `Tr(T - T²)` for `T = P_A b(-i∇) P_A`. -/
noncomputable def V_dpp {d : ℕ} (A : Set (Rd d)) (b : Rd d → ℝ) : ℝ :=
  X_dpp A b - TrT2_dpp A b

/-! ### 4. Lattice `ℤ^d` and torus `𝕋^d ≅ UnitAddTorus (Fin d)` objects -/

/-- Integer lattice `ℤ^d`. -/
abbrev Zd (d : ℕ) := Fin d → ℤ

/-- Normalized `d`-torus `𝕋^d = (ℝ / ℤ)^d` with Haar probability measure `volume`
(corresponding to `(ℝ / 2πℤ)^d` rescaled by `(2π)^{-1}`, so `volume.real B = (2π)^{-d} |B|`). -/
abbrev Td (d : ℕ) := UnitAddTorus (Fin d)

/-- Lattice almost-period count `φ_A(h) = |A \ (A + h)|` for finite `A ⊂ ℤ^d`. -/
def phi_lat {d : ℕ} (A : Finset (Zd d)) (h : Zd d) : ℕ :=
  (A \ A.image (fun x => x + h)).card

/-- Sublevel set of lattice almost-periods `S_A(ε) = {h ∈ ℤ^d : φ_A(h) ≤ ε}`. -/
def S_lat {d : ℕ} (A : Finset (Zd d)) (ε : ℝ) : Set (Zd d) :=
  {h : Zd d | (phi_lat A h : ℝ) ≤ ε}

/-- Torus almost-period function `φ_B(p) = volume.real (B \ (B + p))`
(normalized by `(2π)^{-d}` so `φ_B(p) ∈ [0, 1]`). -/
noncomputable def phi_torus {d : ℕ} (B : Set (Td d)) (p : Td d) : ℝ :=
  volume.real (B \ (p +ᵥ B))

/-- Sublevel set of torus almost-periods `S_B(ε) = {p ∈ 𝕋^d : φ_B(p) ≤ ε}`. -/
def S_torus {d : ℕ} (B : Set (Td d)) (ε : ℝ) : Set (Td d) :=
  {p : Td d | phi_torus B p ≤ ε}

/-- Translation stabilizer group `G = {p ∈ 𝕋^d : φ_B(p) = 0}` leaving `B` invariant up to null sets. -/
def stabilizer_torus {d : ℕ} (B : Set (Td d)) : Set (Td d) :=
  {p : Td d | phi_torus B p = 0}

/-- Normalized Fourier coefficient `(2π)^{-d} 𝟏̂_B(h) = ∫_B e^{-2πi ⟨p, h⟩} dp` on `𝕋^d`. -/
noncomputable def hatInd_torus {d : ℕ} (B : Set (Td d)) (h : Zd d) : ℂ :=
  ∫ p in B, UnitAddTorus.mFourier (-h) p

/-- Finite-dimensional Fourier concentration matrix `T_{A, B} = P_A Q_B P_A` on `ℓ²(A)`,
with entries `(T_{A, B})_{x, y} = (2π)^{-d} 𝟏̂_B(y - x)`. -/
noncomputable def T_lat {d : ℕ} (A : Finset (Zd d)) (B : Set (Td d)) : Matrix A A ℂ :=
  Matrix.of fun x y => hatInd_torus B (y.1 - x.1)

/-- Lattice particle-number variance `𝒱(A, B) = Tr(T_{A, B} - T_{A, B}²)`. -/
noncomputable def V_lat {d : ℕ} (A : Finset (Zd d)) (B : Set (Td d)) : ℝ :=
  ((T_lat A B - T_lat A B * T_lat A B).trace).re

/-- Particle-hole symmetric lattice mean parameter
`X = (2π)^{-d} |A| min(|B|, (2π)^d - |B|) = |A| min(vol(B), 1 - vol(B))`. -/
noncomputable def X_lat {d : ℕ} (A : Finset (Zd d)) (B : Set (Td d)) : ℝ :=
  (A.card : ℝ) * min (volume.real B) (1 - volume.real B)

/-- The `2d` nearest-neighbor lattice steps `± e_i` in `ℤ^d`. -/
def unitSteps (d : ℕ) : Finset (Zd d) :=
  (Finset.univ : Finset (Fin d)).image (fun i => Pi.single i (1 : ℤ)) ∪
  (Finset.univ : Finset (Fin d)).image (fun i => Pi.single i (-1 : ℤ))

/-- The set `∂A` of nearest-neighbor bonds `(x, y)` leaving `A` (`x ∈ A`, `y ∉ A`, `y - x = ±e_i`). -/
def boundaryEdges {d : ℕ} (A : Finset (Zd d)) : Finset (Zd d × Zd d) :=
  ((A ×ˢ unitSteps d).image (fun p => (p.1, p.1 + p.2))).filter (fun e => e.2 ∉ A)

/-! ### Theorem 1.1 (`ad:thm:main`) — Universal continuum lower bound (UNCONDITIONAL) -/

/-- **Theorem 1.1** (`ad:thm:main`, unconditional from Lean's three standard axioms).
For every dimension `d ≥ 1`, there exists `c_d > 0` such that for all measurable sets
`A, B ⊂ ℝ^d` with finite positive volumes `0 < volume A < ∞` and `0 < volume B < ∞`,
writing `X = X_cont A B = (2π)^{-d} |A| |B|`:
1. if `X ≥ 1`, then `V_cont A B ≥ c_d * X^(1 - 1/d) * log(2 + X)`;
2. if `X ≤ 1`, then `V_cont A B ≥ (1/32) * X`;
3. if `X ≥ 16`, then `V_cont A B ≥ 2^{-3(d+1)} (512 d · 48^{1/d})^{-1} X^(1 - 1/d) log_2 X`. -/
theorem theorem_1_1 (d : ℕ) (hd : 1 ≤ d) :
    ∃ c_d : ℝ, 0 < c_d ∧
      ∀ (A B : Set (Rd d)),
        MeasurableSet A → 0 < volume A → volume A ≠ ⊤ →
        MeasurableSet B → 0 < volume B → volume B ≠ ⊤ →
        (1 ≤ X_cont A B →
          c_d * (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) * Real.log (2 + X_cont A B) ≤
            V_cont A B) ∧
        (X_cont A B ≤ 1 →
          (1 / 32 : ℝ) * X_cont A B ≤ V_cont A B) ∧
        (16 ≤ X_cont A B →
          (2 : ℝ) ^ (-(3 * ((d + 1 : ℕ) : ℤ))) *
            (512 * (d : ℝ) * (48 : ℝ) ^ ((1 : ℝ) / (d : ℝ)))⁻¹ *
            (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) * Real.logb 2 (X_cont A B) ≤
            V_cont A B) := by
  sorry

/-! ### Corollary 1.4 (`ad:cor:dpp`) — Determinantal point processes (UNCONDITIONAL) -/

/-- **Corollary 1.4** (`ad:cor:dpp`, unconditional from Lean's three standard axioms).
For every dimension `d ≥ 1`, there exists `c_d' > 0` such that for every measurable `A ⊂ ℝ^d`
with `0 < volume A < ∞` and every measurable `b : ℝ^d → ℝ` satisfying `0 ≤ b p ≤ 1` for all `p`,
`Integrable b`, `0 < ∫ b`, and `X_dpp A b ≥ 1`,
`V_dpp A b ≥ c_d' * (X_dpp A b)^(1 - 1/d) * log(2 + X_dpp A b)`. -/
theorem corollary_1_4 (d : ℕ) (hd : 1 ≤ d) :
    ∃ c_d' : ℝ, 0 < c_d' ∧
      ∀ (A : Set (Rd d)) (b : Rd d → ℝ),
        MeasurableSet A → 0 < volume A → volume A ≠ ⊤ →
        Measurable b → (∀ p : Rd d, b p ∈ Set.Icc (0 : ℝ) 1) →
        Integrable b → 0 < ∫ p : Rd d, b p →
        1 ≤ X_dpp A b →
        c_d' * (X_dpp A b) ^ (1 - (1 : ℝ) / (d : ℝ)) * Real.log (2 + X_dpp A b) ≤
          V_dpp A b := by
  sorry

/-! ### Theorem 1.5 (`ad:thm:lattice`) — Lattice `ℤ^d` bounds (UNCONDITIONAL) -/

/-- **Theorem 1.5(a)** (`ad:thm:lattice`, unconditional from Lean's three standard axioms).
There exists a universal constant `c > 0`, independent of the dimension `d ≥ 1`, such that for
every finite nonempty `A ⊂ ℤ^d` and every measurable `B ⊂ 𝕋^d` with `0 < volume.real B < 1`:
1. if `X_lat A B ≥ 1`, then `V_lat A B ≥ c * log(2 + X_lat A B)`;
2. if `X_lat A B ≤ 1`, then `V_lat A B ≥ (1/32) * X_lat A B`. -/
theorem theorem_1_5_a :
    ∃ c : ℝ, 0 < c ∧
      ∀ (d : ℕ) (_hd : 1 ≤ d) (A : Finset (Zd d)) (B : Set (Td d)),
        A.Nonempty →
        MeasurableSet B → 0 < volume.real B → volume.real B < 1 →
        (1 ≤ X_lat A B → c * Real.log (2 + X_lat A B) ≤ V_lat A B) ∧
        (X_lat A B ≤ 1 → (1 / 32 : ℝ) * X_lat A B ≤ V_lat A B) := by
  sorry

/-- **Theorem 1.5(b)** (`ad:thm:lattice`, unconditional from Lean's three standard axioms).
For `d ≥ 1` and any measurable `B ⊂ 𝕋^d` with `0 < volume.real B < 1` whose translation
stabilizer `stabilizer_torus B` is finite, there exists `c_B > 0` such that for every finite
nonempty `A ⊂ ℤ^d`,
`V_lat A B ≥ c_B * |A|^{1 - 1/d} * log(2 + |A|)`. -/
theorem theorem_1_5_b (d : ℕ) (hd : 1 ≤ d) (B : Set (Td d))
    (hBm : MeasurableSet B) (hB0 : 0 < volume.real B) (hB1 : volume.real B < 1)
    (hG : (stabilizer_torus B).Finite) :
    ∃ c_B : ℝ, 0 < c_B ∧
      ∀ (A : Finset (Zd d)), A.Nonempty →
        c_B * (A.card : ℝ) ^ (1 - (1 : ℝ) / (d : ℝ)) * Real.log (2 + (A.card : ℝ)) ≤
          V_lat A B := by
  sorry

/-- **Theorem 1.5(c)** (`ad:thm:lattice`, unconditional from Lean's three standard axioms).
For `d ≥ 1` and any measurable `B ⊂ 𝕋^d` with `0 < volume.real B < 1` whose translation
stabilizer is trivial (`stabilizer_torus B = {0}`), there exists `c_B > 0` such that for every
finite nonempty `A ⊂ ℤ^d`,
`V_lat A B ≥ c_B * |(boundaryEdges A)|`. -/
theorem theorem_1_5_c (d : ℕ) (hd : 1 ≤ d) (B : Set (Td d))
    (hBm : MeasurableSet B) (hB0 : 0 < volume.real B) (hB1 : volume.real B < 1)
    (hG : stabilizer_torus B = {0}) :
    ∃ c_B : ℝ, 0 < c_B ∧
      ∀ (A : Finset (Zd d)), A.Nonempty →
        c_B * ((boundaryEdges A).card : ℝ) ≤ V_lat A B := by
  sorry

end FreeFermionEntanglement
