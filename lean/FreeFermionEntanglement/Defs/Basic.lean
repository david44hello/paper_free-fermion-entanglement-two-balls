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

/-! ### 2. Free-fermion Rényi and von Neumann entropies -/

/-- Scalar Rényi entropy function `h_α(t)` for `0 < α < ∞` and `t ∈ [0, 1]`,
with `h_1(t) = -t log t - (1 - t) log(1 - t)` and `h_α(0) = h_α(1) = 0`. -/
noncomputable def renyiH (α t : ℝ) : ℝ :=
  if t ≤ 0 ∨ 1 ≤ t then 0
  else if α = 1 then -(t * Real.log t) - (1 - t) * Real.log (1 - t)
  else Real.log (t ^ α + (1 - t) ^ α) / (1 - α)

/-- Min-entropy function `h_∞(t) = -log max(t, 1 - t)` for `t ∈ [0, 1]`,
with `h_∞(0) = h_∞(1) = 0`. -/
noncomputable def renyiHInf (t : ℝ) : ℝ :=
  if t ≤ 0 ∨ 1 ≤ t then 0
  else -Real.log (max t (1 - t))

/-- `[0, ∞]`-valued Rényi entropy `S_α = ∑_k h_α(λ_k)` (equal to `⊤` if not trace-class). -/
noncomputable def S_alpha_ennreal (lam : ℕ → ℝ) (α : ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (renyiH α (lam k))

/-- `[0, ∞]`-valued min-entropy `S_∞ = ∑_k h_∞(λ_k)`. -/
noncomputable def S_inf_ennreal (lam : ℕ → ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (renyiHInf (lam k))

/-- Classical spectral decomposition data of the trace-class self-adjoint contraction
`T_{A,B} = P_A Q_B P_A` on `L²(ℝ^d)`: eigenvalues `λ_k ∈ [0, 1]` with `∑ λ_k = X(A, B)`
and `∑ λ_k (1 - λ_k) = 𝒱(A, B)`. -/
structure ContinuumSpectralData {d : ℕ} (A B : Set (Rd d)) where
  lam : ℕ → ℝ
  mem_Icc : ∀ k : ℕ, lam k ∈ Set.Icc (0 : ℝ) 1
  summable_lam : Summable lam
  tsum_lam : ∑' k : ℕ, lam k = X_cont A B
  tsum_var : ∑' k : ℕ, lam k * (1 - lam k) = V_cont A B

/-! ### 3. Standard normal CDF and Berry–Esseen / HKPV inputs for Corollary 1.3 -/

/-- Distribution function `Φ(x)` of the standard normal distribution `N(0, 1)`. -/
noncomputable def stdNormalCDF (x : ℝ) : ℝ :=
  (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic x)

/-- Published Berry–Esseen inequality for finite sums of independent centered
real random variables (Feller, Vol. II, Section XVI.5) with explicit constant `6`. -/
def BerryEsseenBound6 : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (Y : Fin n → Ω → ℝ),
    (∀ i : Fin n, Measurable (Y i)) →
    ProbabilityTheory.iIndepFun Y P →
    (∀ i : Fin n, ∫ ω, Y i ω ∂P = 0) →
    (∀ i : Fin n, Integrable (fun ω => |Y i ω| ^ 3) P) →
    ∀ (V : ℝ), V = ∑ i : Fin n, ∫ ω, (Y i ω) ^ 2 ∂P → 0 < V →
    ∀ x : ℝ,
      |P.real {ω | (∑ i : Fin n, Y i ω) / Real.sqrt V ≤ x} - stdNormalCDF x| ≤
        6 * (∑ i : Fin n, ∫ ω, |Y i ω| ^ 3 ∂P) / V ^ ((3 : ℝ) / 2)

/-- Product Bernoulli measure on `Fin n → Bool` with parameters `p_i ∈ [0, 1]`. -/
noncomputable def bernoulliBoolMeasure (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

/-- Product probability measure for `n` independent Bernoulli random variables. -/
noncomputable def indepBernoulliMeasure (n : ℕ) (lam : ℕ → ℝ) : Measure (Fin n → Bool) :=
  Measure.pi (fun i : Fin n => bernoulliBoolMeasure (lam i.1))

/-- The `i`-th Bernoulli indicator random variable `ξ_i ∈ {0, 1}` on `Fin n → Bool`. -/
def bernoulliRV {n : ℕ} (i : Fin n) (ω : Fin n → Bool) : ℝ :=
  if ω i then 1 else 0

/-- Published HKPV Theorem 7 (Hough–Krishnapur–Peres–Virág 2006) representation:
the distribution function `F_N(t) = Prob(𝒩_A ≤ t)` of the particle count `𝒩_A`
is the monotone limit of the finite-sum Bernoulli distribution functions
`Prob(∑_{k < n} ξ_k ≤ t)` as `n → ∞`. -/
def HKPVParticleLaw (lam : ℕ → ℝ) (F_N : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, Filter.Tendsto
    (fun n : ℕ =>
      (indepBernoulliMeasure n lam).real {ω | ∑ i : Fin n, bernoulliRV i ω ≤ t})
    Filter.atTop (nhds (F_N t))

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

/-! ### 5. Sharp constant objects and published geometric/asymptotic inputs (Theorem 1.6) -/

/-- Support function `h_K(u) = sup_{x ∈ K} ⟨x, u⟩` of a set `K ⊂ ℝ^d`. -/
noncomputable def supportFun {d : ℕ} (K : Set (Rd d)) (u : Rd d) : ℝ :=
  sSup ((fun x : Rd d => inner ℝ x u) '' K)

/-- Boundary interaction integral `J(μ_A, μ_B) = ∬_{S^{d-1} × S^{d-1}} |⟨u, v⟩| dμ_B(v) dμ_A(u)`. -/
noncomputable def J_measures {d : ℕ} (μA μB : Measure (Metric.sphere (0 : Rd d) 1)) : ℝ :=
  ∫ u : Metric.sphere (0 : Rd d) 1,
    (∫ v : Metric.sphere (0 : Rd d) 1, |inner ℝ (u : Rd d) (v : Rd d)| ∂μB) ∂μA

/-- Support function of the projection body `Π K` associated with surface-area measure `μ_K`:
`h_{Π K}(u) = (1/2) ∫_{S^{d-1}} |⟨u, v⟩| dμ_K(v)`. -/
noncomputable def projSupportFun {d : ℕ} (μK : Measure (Metric.sphere (0 : Rd d) 1))
    (u : Rd d) : ℝ :=
  (1 / 2 : ℝ) * ∫ v : Metric.sphere (0 : Rd d) 1, |inner ℝ u (v : Rd d)| ∂μK

/-- Projection body `Π K = {x ∈ ℝ^d : ∀ u ∈ S^{d-1}, ⟨x, u⟩ ≤ h_{Π K}(u)}`. -/
def projBody {d : ℕ} (μK : Measure (Metric.sphere (0 : Rd d) 1)) : Set (Rd d) :=
  {x : Rd d | ∀ u : Metric.sphere (0 : Rd d) 1, inner ℝ x (u : Rd d) ≤ projSupportFun μK u.1}

/-- Classical geometric data for a bounded Lipschitz piecewise-smooth domain `A ⊂ ℝ^d` (`d ≥ 2`):
its outward unit normal pushforward surface-area measure `μ_A` on `S^{d-1}`, together with
the Minkowski existence body `K_A` (Schneider §8.2) satisfying `d |K_A| = ∫ h_{K_A} dμ_A`
and Wulff's isoperimetric inequality (Maggi Ch. 20). -/
structure SharpDomainData (d : ℕ) (A : Set (Rd d)) where
  μ : Measure (Metric.sphere (0 : Rd d) 1)
  finite_μ : IsFiniteMeasure μ
  K : Set (Rd d)
  compact_K : IsCompact K
  convex_K : Convex ℝ K
  vol_K_pos : 0 < volume.real K
  vol_formula : (d : ℝ) * volume.real K = ∫ u : Metric.sphere (0 : Rd d) 1, supportFun K u.1 ∂μ
  wulff_ineq : (d : ℝ) * (volume.real K) ^ ((1 : ℝ) / (d : ℝ)) *
      (volume.real A) ^ (1 - (1 : ℝ) / (d : ℝ)) ≤
      ∫ u : Metric.sphere (0 : Rd d) 1, supportFun K u.1 ∂μ

/-- Published Minkowski inequality for mixed volumes (Schneider §7.2) applied to
`K_A` (surface area measure `μ_A`) and `Π K_B` (support function `h_{Π K_B}`):
`∫ h_{Π K_B} dμ_A ≥ d |K_A|^{1 - 1/d} |Π K_B|^{1/d}`. -/
def MinkowskiMixedVolumeBound {d : ℕ} {A B : Set (Rd d)} (domA : SharpDomainData d A)
    (domB : SharpDomainData d B) : Prop :=
  (d : ℝ) * (volume.real domA.K) ^ (1 - (1 : ℝ) / (d : ℝ)) *
    (volume.real (projBody domB.μ)) ^ ((1 : ℝ) / (d : ℝ)) ≤
    ∫ u : Metric.sphere (0 : Rd d) 1, projSupportFun domB.μ u.1 ∂domA.μ

/-- Published Petty projection-volume inequality (classical Brunn–Minkowski for `d = 2`;
Chen–Feng–Li–Xi–Xu 2026 for `d = 3`; the 2026 proof for `d ≥ 4`):
`|Π K| ≥ ω_{d-1}^d ω_d^{2-d} |K|^{d-1}`. -/
def PettyProjectionBound {d : ℕ} {B : Set (Rd d)} (dom : SharpDomainData d B) : Prop :=
  (omega_d (d - 1)) ^ d * (omega_d d) ^ ((2 : ℝ) - (d : ℝ)) * (volume.real dom.K) ^ (d - 1) ≤
    volume.real (projBody dom.μ)

/-- Published Widom–Sobolev–Leschke–Spitzer asymptotic formula (eq. (1.4)) as `t → ∞`
for `𝒱(t A, B)` and `S_α(t A, B)` (`0 < α < ∞`). -/
structure WidomAsymptoticData {d : ℕ} (A B : Set (Rd d))
    (μA μB : Measure (Metric.sphere (0 : Rd d) 1))
    (S_alpha_t : ℝ → ℝ → ℝ) where
  tendsto_V : Filter.Tendsto
    (fun t : ℝ => V_cont ((fun x => t • x) '' A) B / (t ^ (d - 1) * Real.log t))
    Filter.atTop (nhds (J_measures μA μB / (2 * Real.pi) ^ (d + 1)))
  tendsto_S : ∀ α : ℝ, 0 < α → Filter.Tendsto
    (fun t : ℝ => S_alpha_t α t / (t ^ (d - 1) * Real.log t))
    Filter.atTop
    (nhds (((1 + α) / (24 * α * (2 * Real.pi) ^ (d - 1))) * J_measures μA μB))

/-- Classical Bessel-function decay bound for the Fourier transform of the unit ball indicator
in `ℝ^d` (`|𝟏̂_{B(0,1)}(h)|² ≤ C (max(1, ‖h‖))^{-(d+1)}`), used in Section 7 for `d ≥ 2`. -/
def UnitBallFourierDecay (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ h : Rd d,
    ‖hatInd_cont (Metric.ball (0 : Rd d) 1) h‖ ^ 2 ≤
      C * (max (1 : ℝ) ‖h‖) ^ (-((d + 1 : ℕ) : ℝ))

end FreeFermionEntanglement
