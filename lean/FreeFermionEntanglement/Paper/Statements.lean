/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import FreeFermionEntanglement.Defs.Basic
import FreeFermionEntanglement.Proofs.Theorem11
import FreeFermionEntanglement.Proofs.EntropyAndCLT
import FreeFermionEntanglement.Proofs.DPP
import FreeFermionEntanglement.Proofs.LatticeCore
import FreeFermionEntanglement.Proofs.LatticeFixedSea
import FreeFermionEntanglement.Proofs.SharpConstant
import FreeFermionEntanglement.Proofs.BallsUpper

/-!
# Headline Statements

Theorem numbers match version 1 of "Two Balls Minimize Free-Fermion Entanglement Across
Every Region and Fermi Sea, up to a Constant Factor". Every comment above a compared
theorem states all of its hypotheses.
-/

@[expose] public section

namespace FreeFermionEntanglement

open MeasureTheory Set
open scoped RealInnerProductSpace ENNReal Pointwise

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
            V_cont A B) :=
  Proofs.Theorem11.theorem_1_1_proof d hd

/-! ### Corollary 1.2 (`ad:cor:fermions`) — Free-fermion variance and Rényi entropies -/

/-- **Equation (1.2) — Pointwise entropy inequalities** (unconditional from Lean's three axioms).
For all `t ∈ [0, 1]` and `0 < α < ∞`, `h_α(t) ≥ h_∞(t) ≥ t(1 - t)` and
`h_1(t) ≥ 4 log 2 · t(1 - t)`, and `h_α(t)` is antitone in `α > 0`. -/
theorem entropy_pointwise_bounds {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (∀ α : ℝ, 0 < α → renyiHInf t ≤ renyiH α t) ∧
    (∀ α : ℝ, 0 < α → t * (1 - t) ≤ renyiH α t) ∧
    (t * (1 - t) ≤ renyiHInf t) ∧
    (4 * Real.log 2 * (t * (1 - t)) ≤ renyiH 1 t) ∧
    (∀ α₁ α₂ : ℝ, 0 < α₁ → α₁ ≤ α₂ → renyiH α₂ t ≤ renyiH α₁ t) :=
  Proofs.EntropyAndCLT.entropy_pointwise_bounds_proof ht

/-- **Corollary 1.2** (`ad:cor:fermions`, given classical trace-class spectral data for `T_{A,B}`).
For every dimension `d ≥ 1`, there exists `c_d > 0` such that for all measurable `A, B ⊂ ℝ^d`
with finite positive volumes and `X_cont A B ≥ 1`, and any spectral decomposition `sd` of `T_{A,B}`:
1. `V_cont A B ≥ c_d X^{1 - 1/d} log(2 + X)`;
2. for every `0 < α < ∞`, `S_α ≥ V_cont A B ≥ c_d X^{1 - 1/d} log(2 + X)` in `[0, ∞]`;
3. `S_∞ ≥ V_cont A B ≥ c_d X^{1 - 1/d} log(2 + X)` in `[0, ∞]`;
4. `S_1 ≥ 4 log 2 · V_cont A B` in `[0, ∞]`. -/
theorem corollary_1_2 (d : ℕ) (hd : 1 ≤ d) :
    ∃ c_d : ℝ, 0 < c_d ∧
      ∀ (A B : Set (Rd d)),
        MeasurableSet A → 0 < volume A → volume A ≠ ⊤ →
        MeasurableSet B → 0 < volume B → volume B ≠ ⊤ →
        1 ≤ X_cont A B →
        ∀ (sd : ContinuumSpectralData A B),
          c_d * (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) * Real.log (2 + X_cont A B) ≤
            V_cont A B ∧
          (∀ α : ℝ, 0 < α →
            ENNReal.ofReal (V_cont A B) ≤ S_alpha_ennreal sd.lam α ∧
            ENNReal.ofReal
              (c_d * (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) * Real.log (2 + X_cont A B)) ≤
              S_alpha_ennreal sd.lam α) ∧
          (ENNReal.ofReal (V_cont A B) ≤ S_inf_ennreal sd.lam ∧
            ENNReal.ofReal
              (c_d * (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) * Real.log (2 + X_cont A B)) ≤
              S_inf_ennreal sd.lam) ∧
          ENNReal.ofReal (4 * Real.log 2 * V_cont A B) ≤ S_alpha_ennreal sd.lam 1 :=
  Proofs.EntropyAndCLT.corollary_1_2_proof d hd

/-! ### Corollary 1.3 (`ad:cor:clt`) — Central limit theorem for every region -/

/-- **Corollary 1.3** (`ad:cor:clt`, given published Feller §XVI.5 Berry–Esseen `C ≤ 6`,
HKPV Theorem 7 Bernoulli-sum law, and spectral data for `T_{A,B}`).
For every dimension `d ≥ 1`, there exists `C_d > 0` such that for all measurable `A, B ⊂ ℝ^d`
with finite positive volumes and `X_cont A B ≥ 1`, spectral data `sd`, and particle-count
distribution function `F_N` satisfying `HKPVParticleLaw sd.lam F_N`, the normalized CDF satisfies
`sup_{x ∈ ℝ} |F_N(X + x √V) - Φ(x)| ≤ 6 / √V ≤ C_d / √(X^{1 - 1/d} log(2 + X))`. -/
theorem corollary_1_3 (d : ℕ) (hd : 1 ≤ d) (hBE : BerryEsseenBound6) :
    ∃ C_d : ℝ, 0 < C_d ∧
      ∀ (A B : Set (Rd d)),
        MeasurableSet A → 0 < volume A → volume A ≠ ⊤ →
        MeasurableSet B → 0 < volume B → volume B ≠ ⊤ →
        1 ≤ X_cont A B →
        ∀ (sd : ContinuumSpectralData A B) (F_N : ℝ → ℝ),
          HKPVParticleLaw sd.lam F_N →
          0 < V_cont A B ∧
          (∀ x : ℝ,
            |F_N (X_cont A B + x * Real.sqrt (V_cont A B)) - stdNormalCDF x| ≤
              6 / Real.sqrt (V_cont A B)) ∧
          sSup (Set.range fun x : ℝ =>
            |F_N (X_cont A B + x * Real.sqrt (V_cont A B)) - stdNormalCDF x|) ≤
            6 / Real.sqrt (V_cont A B) ∧
          6 / Real.sqrt (V_cont A B) ≤
            C_d / Real.sqrt
              ((X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) * Real.log (2 + X_cont A B)) :=
  Proofs.EntropyAndCLT.corollary_1_3_proof d hd hBE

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
          V_dpp A b :=
  Proofs.DPP.corollary_1_4_proof d hd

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
        (X_lat A B ≤ 1 → (1 / 32 : ℝ) * X_lat A B ≤ V_lat A B) :=
  Proofs.LatticeCore.theorem_1_5_a_proof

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
          V_lat A B :=
  Proofs.LatticeFixedSea.theorem_1_5_b_proof d hd B hBm hB0 hB1 hG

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
        c_B * ((boundaryEdges A).card : ℝ) ≤ V_lat A B :=
  Proofs.LatticeFixedSea.theorem_1_5_c_proof d hd B hBm hB0 hB1 hG

/-! ### Theorem 1.6 (`ad:thm:sharp`) — Sharp constant for fixed sets -/

/-- **Theorem 1.6(a) — Sharp geometric bound (1.5)** (given published Minkowski existence,
Wulff inequality, Minkowski mixed-volume inequality, and Petty projection inequality).
For `d ≥ 2`, measurable sets `A, B ⊂ ℝ^d` with finite positive volumes, and geometric data
`domA`, `domB` satisfying `MinkowskiMixedVolumeBound domA domB` and `PettyProjectionBound domB`,
`J_measures domA.μ domB.μ ≥ 2 d ω_{d-1} ω_d^{2/d - 1} (|A| |B|)^{1 - 1/d}`. -/
theorem theorem_1_6_J_bound (d : ℕ) (hd : 2 ≤ d)
    (A B : Set (Rd d))
    (_hAm : MeasurableSet A) (hA0 : 0 < volume.real A)
    (_hBm : MeasurableSet B) (hB0 : 0 < volume.real B)
    (domA : SharpDomainData d A) (domB : SharpDomainData d B)
    (hMink : MinkowskiMixedVolumeBound domA domB)
    (hPetty : PettyProjectionBound domB) :
    2 * (d : ℝ) * omega_d (d - 1) * (omega_d d) ^ ((2 : ℝ) / (d : ℝ) - 1) *
      (volume.real A * volume.real B) ^ (1 - (1 : ℝ) / (d : ℝ)) ≤
      J_measures domA.μ domB.μ :=
  Proofs.SharpConstant.theorem_1_6_J_bound_proof d hd A B hA0 hB0 domA domB hMink hPetty

/-- **Theorem 1.6(b) — Equality for two balls** (unconditional from Lean's three axioms
given the unit-sphere surface measure `σ` with `σ(S^{d-1}) = d ω_d` and
`∫ |⟨u, v⟩| dσ(v) = 2 ω_{d-1}` for all `u ∈ S^{d-1}`).
For `d ≥ 2` and radii `R_A, R_B > 0`, the scaled sphere measures `μ_A = R_A^{d-1} σ`,
`μ_B = R_B^{d-1} σ` achieve exact equality in (1.5) for `A = B(0, R_A)` and `B = B(0, R_B)`. -/
theorem theorem_1_6_ball_equality (d : ℕ) (hd : 2 ≤ d)
    (R_A R_B : ℝ) (hRA : 0 < R_A) (hRB : 0 < R_B)
    (σ : Measure (Metric.sphere (0 : Rd d) 1)) [IsFiniteMeasure σ]
    (hσ_mass : σ.real Set.univ = (d : ℝ) * omega_d d)
    (hσ_proj : ∀ u : Metric.sphere (0 : Rd d) 1,
      ∫ v : Metric.sphere (0 : Rd d) 1, |inner ℝ (u : Rd d) (v : Rd d)| ∂σ =
        2 * omega_d (d - 1)) :
    J_measures (ENNReal.ofReal (R_A ^ (d - 1)) • σ) (ENNReal.ofReal (R_B ^ (d - 1)) • σ) =
      2 * (d : ℝ) * omega_d (d - 1) * (omega_d d) ^ ((2 : ℝ) / (d : ℝ) - 1) *
        (volume.real (Metric.ball (0 : Rd d) R_A) *
          volume.real (Metric.ball (0 : Rd d) R_B)) ^ (1 - (1 : ℝ) / (d : ℝ)) :=
  Proofs.SharpConstant.theorem_1_6_ball_equality_proof d hd R_A R_B hRA hRB σ hσ_mass hσ_proj

/-- **Theorem 1.6(c) — Sharp Widom asymptotics** (given Widom–Sobolev–LSS eq. (1.4) and
the bound (1.5) from Theorem 1.6(a)).
For `d ≥ 2`, measurable `A, B ⊂ ℝ^d` with finite positive volumes, `domA`, `domB`,
`MinkowskiMixedVolumeBound domA domB`, `PettyProjectionBound domB`, and `WidomAsymptoticData`:
1. for every `ε > 0`, eventually for `(t : ℝ) → ∞`,
   `𝒱(tA, B) ≥ (ω_{d-1} ω_d^{2/d - 1} / (2π²) - ε) X(tA, B)^{1 - 1/d} log X(tA, B)`;
2. for every `α > 0` and `ε > 0`, eventually for `(t : ℝ) → ∞`,
   `S_α(tA, B) ≥ ((1 + α) π² / (6α)) (ω_{d-1} ω_d^{2/d - 1} / (2π²) - ε) X(tA, B)^{1 - 1/d} log X(tA, B)`. -/
theorem theorem_1_6_widom (d : ℕ) (hd : 2 ≤ d)
    (A B : Set (Rd d))
    (_hAm : MeasurableSet A) (hA0 : 0 < volume.real A)
    (_hBm : MeasurableSet B) (hB0 : 0 < volume.real B)
    (domA : SharpDomainData d A) (domB : SharpDomainData d B)
    (hMink : MinkowskiMixedVolumeBound domA domB)
    (hPetty : PettyProjectionBound domB)
    (S_alpha_t : ℝ → ℝ → ℝ)
    (hWidom : WidomAsymptoticData A B domA.μ domB.μ S_alpha_t) :
    (∀ ε : ℝ, 0 < ε →
      ∀ᶠ (t : ℝ) in Filter.atTop,
        (omega_d (d - 1) * (omega_d d) ^ ((2 : ℝ) / (d : ℝ) - 1) / (2 * Real.pi ^ 2) - ε) *
          (X_cont ((fun x => t • x) '' A) B) ^ (1 - (1 : ℝ) / (d : ℝ)) *
          Real.log (X_cont ((fun x => t • x) '' A) B) ≤
          V_cont ((fun x => t • x) '' A) B) ∧
    (∀ α : ℝ, 0 < α → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ (t : ℝ) in Filter.atTop,
        ((1 + α) * Real.pi ^ 2 / (6 * α)) *
          (omega_d (d - 1) * (omega_d d) ^ ((2 : ℝ) / (d : ℝ) - 1) / (2 * Real.pi ^ 2) - ε) *
          (X_cont ((fun x => t • x) '' A) B) ^ (1 - (1 : ℝ) / (d : ℝ)) *
          Real.log (X_cont ((fun x => t • x) '' A) B) ≤
          S_alpha_t α t) :=
  Proofs.SharpConstant.theorem_1_6_widom_proof d hd A B hA0 hB0 domA domB hMink hPetty S_alpha_t hWidom

/-! ### Section 7 (`ad:sec:balls`) — Affine invariance and optimal upper bound for two balls -/

/-- **Affine invariance of `𝒱(A, B)`** (Section 1.1, unconditional from Lean's three axioms).
For every invertible linear map `M : ℝ^d ≃ₗ[ℝ] ℝ^d` and measurable `A, B ⊂ ℝ^d` with finite
volumes, `𝒱(M A, M^{-T} B) = 𝒱(A, B)`. -/
theorem affine_invariance_V {d : ℕ} (hd : 1 ≤ d) (M : Rd d ≃ₗ[ℝ] Rd d)
    (A B : Set (Rd d))
    (hAm : MeasurableSet A) (hAtop : volume A ≠ ⊤)
    (hBm : MeasurableSet B) (hBtop : volume B ≠ ⊤) :
    V_cont (M '' A) ((LinearMap.adjoint M.symm.toLinearMap) '' B) = V_cont A B :=
  Proofs.BallsUpper.affine_invariance_V_proof hd M A B hAm hAtop hBm hBtop

/-- **Section 7 — Upper bound for two balls** (`ad:sec:balls`, given classical Bessel decay
`UnitBallFourierDecay d`, which is proved unconditionally for `d = 1`).
For `d ≥ 1` and `UnitBallFourierDecay d`, there exists `C_d > 0` such that for all centers
`x_A, x_B ∈ ℝ^d` and radii `R_A, R_B > 0` with `X_cont (ball x_A R_A) (ball x_B R_B) ≥ 1`,
`V_cont (ball x_A R_A) (ball x_B R_B) ≤ C_d * X^{1 - 1/d} * log(2 + X)`. -/
theorem balls_upper_bound (d : ℕ) (hd : 1 ≤ d) (hDecay : UnitBallFourierDecay d) :
    ∃ C_d : ℝ, 0 < C_d ∧
      ∀ (xA xB : Rd d) (RA RB : ℝ), 0 < RA → 0 < RB →
        1 ≤ X_cont (Metric.ball xA RA) (Metric.ball xB RB) →
        V_cont (Metric.ball xA RA) (Metric.ball xB RB) ≤
          C_d * (X_cont (Metric.ball xA RA) (Metric.ball xB RB)) ^ (1 - (1 : ℝ) / (d : ℝ)) *
            Real.log (2 + X_cont (Metric.ball xA RA) (Metric.ball xB RB)) :=
  Proofs.BallsUpper.balls_upper_bound_proof d hd hDecay

/-- **Unconditional Bessel decay in `d = 1`** (from Lean's three axioms):
for `B = (-1, 1) ⊂ ℝ^1`, `|𝟏̂_B(h)|² ≤ 4 (max(1, ‖h‖))^{-2}`, yielding `UnitBallFourierDecay 1`. -/
theorem unitBallFourierDecay_one :
    (∀ h : Rd 1,
      ‖hatInd_cont (Metric.ball (0 : Rd 1) 1) h‖ ^ 2 ≤
        4 * (max (1 : ℝ) ‖h‖) ^ (-((1 + 1 : ℕ) : ℝ))) ∧
    UnitBallFourierDecay 1 :=
  Proofs.BallsUpper.unitBallFourierDecay_one_proof

end FreeFermionEntanglement
