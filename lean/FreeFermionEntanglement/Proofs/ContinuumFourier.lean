/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import FreeFermionEntanglement.Defs.Basic
public import FreeFermionEntanglement.External.BrunnMinkowski
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Pointwise
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.ContinuousPreimage
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Continuum Core: Sections 2 & 3 on `ℝ^d`

Proves:
- Brunn–Minkowski for compact nonempty sets in `Rd d = EuclideanSpace ℝ (Fin d)`
- Properties of `phi_cont E` (nonnegativity, evenness, subadditivity, continuity,
  compactness of `S_cont E ε`, integral identity `∫ (|E| - φ_E(h)) dh = |E|²`)
- Lemma 2.1 (`ℝ^d`): `|S_E(2^{-(j+1)} |E|)| ≤ 2^{1 - d j} |E|`
- Physics-convention Plancherel identity on `ℝ^d`
- Lemma 3.1 (`ℝ^d`): equations (3.1) and (3.2)
- Proposition 3.2 (`ℝ^d`) and equation (3.3)
-/

@[expose] public section

namespace FreeFermionEntanglement.Proofs.ContinuumFourier

open MeasureTheory Set
open scoped RealInnerProductSpace ENNReal Pointwise
open scoped FourierTransform SchwartzMap

/-! ### 0. Private helpers -/

/-- Pointwise equality of integrands. -/
private lemma int_congr {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : Measure α} {f g : α → F} (h : ∀ x, f x = g x) :
    ∫ x, f x ∂μ = ∫ x, g x ∂μ :=
  congrArg (integral μ) (funext h)

/-- Pointwise equality transports integrability. -/
private lemma integ_congr {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : Measure α} {f g : α → F} (hf : Integrable f μ) (h : ∀ x, f x = g x) :
    Integrable g μ := by
  have hfg : f = g := funext h
  rw [← hfg]
  exact hf

private lemma mem_tr {d : ℕ} {E : Set (Rd d)} {h x : Rd d} : x ∈ h +ᵥ E ↔ x - h ∈ E := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have e : (h + y) - h = y := add_sub_cancel_left h y
    change (h + y) - h ∈ E
    rw [e]
    exact hy
  · intro hx
    exact ⟨x - h, hx, add_sub_cancel h x⟩

private lemma tr_eq {d : ℕ} (E : Set (Rd d)) (h : Rd d) :
    h +ᵥ E = (fun x : Rd d => x - h) ⁻¹' E := by
  ext x
  exact mem_tr

private lemma measurableSet_tr {d : ℕ} {E : Set (Rd d)} (hE : MeasurableSet E) (h : Rd d) :
    MeasurableSet (h +ᵥ E) := by
  rw [tr_eq]
  have hm : Measurable (fun x : Rd d => x - h) := by fun_prop
  exact hm hE

private lemma volume_tr {d : ℕ} {E : Set (Rd d)} (hE : MeasurableSet E) (h : Rd d) :
    volume (h +ᵥ E) = volume E := by
  rw [tr_eq]
  exact (measurePreserving_sub_right (volume : Measure (Rd d)) h).measure_preimage
    hE.nullMeasurableSet

private lemma real_tr {d : ℕ} {E : Set (Rd d)} (hE : MeasurableSet E) (h : Rd d) :
    volume.real (h +ᵥ E) = volume.real E :=
  congrArg ENNReal.toReal (volume_tr hE h)

private lemma sdiff_tr {d : ℕ} {E : Set (Rd d)} (hE : MeasurableSet E) (hEtop : volume E ≠ ⊤)
    (h : Rd d) : volume.real ((h +ᵥ E) \ E) = phi_cont E h := by
  have hT : volume (h +ᵥ E) ≠ ⊤ := by
    rw [volume_tr hE]
    exact hEtop
  have h1 : volume.real (E ∩ (h +ᵥ E)) + volume.real (E \ (h +ᵥ E)) = volume.real E :=
    measureReal_inter_add_sdiff (measurableSet_tr hE h) hEtop
  have h2 : volume.real ((h +ᵥ E) ∩ E) + volume.real ((h +ᵥ E) \ E) = volume.real (h +ᵥ E) :=
    measureReal_inter_add_sdiff hE hT
  rw [real_tr hE h, Set.inter_comm (h +ᵥ E) E] at h2
  unfold phi_cont
  linarith

private lemma integrable_ind {d : ℕ} {S : Set (Rd d)} (hS : MeasurableSet S)
    (ht : volume S ≠ ⊤) : Integrable (S.indicator fun _ => (1 : ℝ)) :=
  (integrable_indicator_iff hS).2 (integrableOn_const ht)

private lemma int_ind {d : ℕ} {S : Set (Rd d)} (hS : MeasurableSet S) :
    ∫ x : Rd d, S.indicator (fun _ => (1 : ℝ)) x = volume.real S := by
  rw [integral_indicator_const (1 : ℝ) hS, smul_eq_mul, mul_one]

private lemma ind_norm_le {α : Type*} (S : Set α) (x : α) :
    ‖S.indicator (fun _ => (1 : ℝ)) x‖ ≤ 1 := by
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx]
    simp
  · rw [Set.indicator_of_notMem hx]
    simp

/-! ### 1. Brunn–Minkowski on `Rd d` -/

private lemma vec_image {d : ℕ} {A : Set (Rd d)} (hA : IsCompact A) :
    IsCompact ((fun x : Rd d => (WithLp.ofLp x : Fin d → ℝ)) '' A) ∧
      volume ((fun x : Rd d => (WithLp.ofLp x : Fin d → ℝ)) '' A) = volume A := by
  refine ⟨hA.image (PiLp.continuous_ofLp 2 _), ?_⟩
  have himg : (fun x : Rd d => (WithLp.ofLp x : Fin d → ℝ)) '' A =
      (fun y : Fin d → ℝ => (WithLp.toLp 2 y : Rd d)) ⁻¹' A := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      exact ⟨WithLp.toLp 2 y, hy, rfl⟩
  rw [himg]
  exact (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
    hA.measurableSet.nullMeasurableSet

theorem brunn_minkowski_Rd {d : ℕ} (hd : 1 ≤ d) {A B : Set (Rd d)}
    (hA : IsCompact A) (hB : IsCompact B) (hAne : A.Nonempty) (hBne : B.Nonempty) :
    (volume.real A) ^ ((1 : ℝ) / (d : ℝ)) + (volume.real B) ^ ((1 : ℝ) / (d : ℝ)) ≤
      (volume.real (A + B)) ^ ((1 : ℝ) / (d : ℝ)) := by
  have hAB : IsCompact (A + B) := hA.add hB
  obtain ⟨cA, vA⟩ := vec_image hA
  obtain ⟨cB, vB⟩ := vec_image hB
  obtain ⟨-, vAB⟩ := vec_image hAB
  have hsum : (fun x : Rd d => (WithLp.ofLp x : Fin d → ℝ)) '' (A + B) =
      (fun x : Rd d => (WithLp.ofLp x : Fin d → ℝ)) '' A +
        (fun x : Rd d => (WithLp.ofLp x : Fin d → ℝ)) '' B := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_add.1 hw
      exact Set.mem_add.2 ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    · intro hz
      obtain ⟨u, ⟨x, hx, rfl⟩, v, ⟨y, hy, rfl⟩, rfl⟩ := Set.mem_add.1 hz
      exact ⟨x + y, Set.add_mem_add hx hy, rfl⟩
  have h := PDE.BrunnMinkowskiProof.result d hd _ _ cA cB (hAne.image _) (hBne.image _)
  rw [← hsum, vA, vB, vAB] at h
  have hy : (0 : ℝ) ≤ (1 : ℝ) / (d : ℝ) := by positivity
  have tA : volume A ^ ((1 : ℝ) / (d : ℝ)) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hy hA.measure_lt_top.ne
  have tB : volume B ^ ((1 : ℝ) / (d : ℝ)) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hy hB.measure_lt_top.ne
  have tAB : volume (A + B) ^ ((1 : ℝ) / (d : ℝ)) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hy hAB.measure_lt_top.ne
  simp only [measureReal_def, ENNReal.toReal_rpow]
  rw [← ENNReal.toReal_add tA tB]
  exact ENNReal.toReal_mono tAB h

theorem volume_add_self_ge_Rd {d : ℕ} (hd : 1 ≤ d) {S : Set (Rd d)}
    (hS : IsCompact S) (hSne : S.Nonempty) :
    (2 : ℝ) ^ d * volume.real S ≤ volume.real (S + S) := by
  have h := brunn_minkowski_Rd hd hS hS hSne hSne
  have hd0 : d ≠ 0 := by omega
  have v0 : 0 ≤ volume.real S := measureReal_nonneg
  have w0 : 0 ≤ volume.real (S + S) := measureReal_nonneg
  rw [one_div, ← two_mul] at h
  have hpow := pow_le_pow_left₀ (mul_nonneg zero_le_two (Real.rpow_nonneg v0 _)) h d
  rw [mul_pow, Real.rpow_inv_natCast_pow v0 hd0, Real.rpow_inv_natCast_pow w0 hd0] at hpow
  exact hpow

/-! ### 2. Properties of `phi_cont` and Lemma 2.1 (`ℝ^d`) -/

theorem phi_cont_nonneg {d : ℕ} (E : Set (Rd d)) (h : Rd d) :
    0 ≤ phi_cont E h := by
  unfold phi_cont
  exact measureReal_nonneg

theorem phi_cont_zero {d : ℕ} (E : Set (Rd d)) :
    phi_cont E 0 = 0 := by
  have hempty : E \ ((0 : Rd d) +ᵥ E) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 ?_
    rintro x ⟨h1, h2⟩
    refine h2 (mem_tr.2 ?_)
    rw [sub_zero]
    exact h1
  unfold phi_cont
  rw [hempty]
  exact measureReal_empty

theorem phi_cont_le_vol {d : ℕ} {E : Set (Rd d)} (hEtop : volume E ≠ ⊤) (h : Rd d) :
    phi_cont E h ≤ volume.real E := by
  unfold phi_cont
  exact measureReal_mono (fun x hx => hx.1) hEtop

theorem phi_cont_neg {d : ℕ} {E : Set (Rd d)} (hEm : MeasurableSet E) (hEtop : volume E ≠ ⊤)
    (h : Rd d) :
    phi_cont E (-h) = phi_cont E h := by
  have e : ∀ x : Rd d, x - h - -h = x := fun x => by
    rw [sub_neg_eq_add, sub_add_cancel]
  have hset : h +ᵥ (E \ ((-h) +ᵥ E)) = (h +ᵥ E) \ E := by
    ext x
    constructor
    · intro hx
      have hx' := mem_tr.1 hx
      refine ⟨mem_tr.2 hx'.1, fun hxE => hx'.2 (mem_tr.2 ?_)⟩
      rw [e]
      exact hxE
    · rintro ⟨h1, h2⟩
      refine mem_tr.2 ⟨mem_tr.1 h1, fun h3 => h2 ?_⟩
      have h4 := mem_tr.1 h3
      rw [e] at h4
      exact h4
  rw [← sdiff_tr hEm hEtop h, ← hset, real_tr (hEm.diff (measurableSet_tr hEm _))]
  rfl

theorem phi_cont_subadd {d : ℕ} {E : Set (Rd d)} (hEm : MeasurableSet E) (hEtop : volume E ≠ ⊤)
    (h h' : Rd d) :
    phi_cont E (h + h') ≤ phi_cont E h + phi_cont E h' := by
  have hsub : E \ ((h + h') +ᵥ E) ⊆ (E \ (h +ᵥ E)) ∪ (h +ᵥ (E \ (h' +ᵥ E))) := by
    rintro x ⟨hx, hx'⟩
    by_cases hc : x ∈ h +ᵥ E
    · refine Or.inr (mem_tr.2 ⟨mem_tr.1 hc, fun h3 => hx' (mem_tr.2 ?_)⟩)
      have h4 := mem_tr.1 h3
      rw [sub_sub] at h4
      exact h4
    · exact Or.inl ⟨hx, hc⟩
  have hm : MeasurableSet (E \ (h' +ᵥ E)) := hEm.diff (measurableSet_tr hEm _)
  have hlt : ∀ T : Set (Rd d), volume (E \ T) < ⊤ := fun T =>
    lt_of_le_of_lt (measure_mono fun x hx => hx.1) hEtop.lt_top
  have hfin : volume ((E \ (h +ᵥ E)) ∪ (h +ᵥ (E \ (h' +ᵥ E)))) ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (measure_union_le _ _) ?_)
    rw [volume_tr hm]
    exact ENNReal.add_lt_top.2 ⟨hlt _, hlt _⟩
  have h1 : volume.real (E \ ((h + h') +ᵥ E)) ≤
      volume.real ((E \ (h +ᵥ E)) ∪ (h +ᵥ (E \ (h' +ᵥ E)))) := measureReal_mono hsub hfin
  have h2 : volume.real ((E \ (h +ᵥ E)) ∪ (h +ᵥ (E \ (h' +ᵥ E)))) ≤
      volume.real (E \ (h +ᵥ E)) + volume.real (h +ᵥ (E \ (h' +ᵥ E))) :=
    measureReal_union_le _ _
  rw [real_tr hm] at h2
  exact h1.trans h2

/-- Continuity of `phi_cont` at the origin. -/
private lemma phi_cont_tendsto_zero {d : ℕ} {E : Set (Rd d)} (hEm : MeasurableSet E)
    (hEtop : volume E ≠ ⊤) :
    Filter.Tendsto (phi_cont E) (nhds 0) (nhds 0) := by
  obtain ⟨f, hf⟩ : ∃ f : Rd d → C(Rd d, Rd d), ∀ h x, f h x = x - h :=
    ⟨fun h => ⟨fun x => x - h, by fun_prop⟩, fun _ _ => rfl⟩
  have hcoe : ∀ h, (f h : Rd d → Rd d) = fun x => x - h := fun h => funext (hf h)
  have hpres : ∀ h, MeasurePreserving (f h) (volume : Measure (Rd d)) volume := fun h => by
    rw [hcoe h]
    exact measurePreserving_sub_right volume h
  have hcont : Continuous f := by
    refine ContinuousMap.continuous_of_continuous_uncurry f ?_
    have hu : (Function.uncurry fun h x => f h x) = fun p : Rd d × Rd d => p.2 - p.1 :=
      funext fun p => hf p.1 p.2
    rw [hu]
    fun_prop
  have key := tendsto_measure_symmDiff_preimage_nhds_zero (hcont.tendsto 0)
    (Filter.Eventually.of_forall hpres) (hpres 0) hEm.nullMeasurableSet hEtop
  have key2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp key
  rw [ENNReal.toReal_zero] at key2
  refine squeeze_zero (fun h => phi_cont_nonneg E h) (fun h => ?_) key2
  have hvol : ∀ a, volume (f a ⁻¹' E) ≠ ⊤ := fun a => by
    rw [(hpres a).measure_preimage hEm.nullMeasurableSet]
    exact hEtop
  refine ENNReal.toReal_mono (measure_symmDiff_ne_top (hvol h) (hvol 0)) (measure_mono ?_)
  rintro x ⟨hx, hx'⟩
  refine Set.mem_symmDiff.2 (Or.inr ⟨?_, fun h3 => hx' (mem_tr.2 ?_)⟩)
  · change f 0 x ∈ E
    rw [hf, sub_zero]
    exact hx
  · have h4 : f h x ∈ E := h3
    rw [hf] at h4
    exact h4
theorem phi_cont_continuous {d : ℕ} {E : Set (Rd d)} (hEm : MeasurableSet E)
    (hEtop : volume E ≠ ⊤) :
    Continuous (phi_cont E) := by
  rw [continuous_iff_continuousAt]
  intro a
  change Filter.Tendsto (phi_cont E) (nhds a) (nhds (phi_cont E a))
  have hlim : Filter.Tendsto (fun h => phi_cont E (h - a)) (nhds a) (nhds 0) := by
    have hc : Continuous fun h : Rd d => h - a := by fun_prop
    have ht := hc.tendsto a
    simp only [sub_self] at ht
    exact (phi_cont_tendsto_zero hEm hEtop).comp ht
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) (fun h => ?_) hlim)
  have h1 := phi_cont_subadd hEm hEtop h (a - h)
  have h2 := phi_cont_subadd hEm hEtop a (h - a)
  have h3 : phi_cont E (a - h) = phi_cont E (h - a) := by
    rw [← neg_sub h a]
    exact phi_cont_neg hEm hEtop _
  rw [add_sub_cancel] at h1 h2
  rw [h3] at h1
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

theorem isCompact_S_cont {d : ℕ} {E : Set (Rd d)} (hEm : MeasurableSet E)
    (hEtop : volume E ≠ ⊤) {ε : ℝ} (hε : ε < volume.real E) :
    IsCompact (S_cont E ε) := by
  have hclosed : IsClosed (S_cont E ε) :=
    isClosed_le (phi_cont_continuous hEm hEtop) continuous_const
  have hη : 0 < (volume.real E - ε) / 2 := by linarith
  obtain ⟨K, hKE, hK, hKlt⟩ := hEm.exists_isCompact_sdiff_lt hEtop
    (ε := ENNReal.ofReal ((volume.real E - ε) / 2)) (ENNReal.ofReal_pos.2 hη).ne'
  have hDtop : volume (E \ K) ≠ ⊤ := ne_top_of_lt hKlt
  have hDm : MeasurableSet (E \ K) := hEm.diff hK.measurableSet
  have hDlt : volume.real (E \ K) < (volume.real E - ε) / 2 :=
    (ENNReal.lt_ofReal_iff_toReal_lt hDtop).1 hKlt
  obtain ⟨R, -, hR⟩ := hK.isBounded.exists_pos_norm_le
  refine Metric.isCompact_of_isClosed_isBounded hclosed
    ((Metric.isBounded_closedBall (x := (0 : Rd d)) (r := R + R)).subset ?_)
  intro h hh
  have hh' : phi_cont E h ≤ ε := hh
  rw [mem_closedBall_zero_iff]
  by_contra hcon
  have hsub : E ∩ (h +ᵥ E) ⊆ (E \ K) ∪ (h +ᵥ (E \ K)) := by
    rintro x ⟨hx1, hx2⟩
    have hx3 : x - h ∈ E := mem_tr.1 hx2
    by_cases hxK : x ∈ K
    · refine Or.inr (mem_tr.2 ⟨hx3, fun hxK' => hcon ?_⟩)
      have e : h = x - (x - h) := (sub_sub_cancel x h).symm
      calc ‖h‖ = ‖x - (x - h)‖ := congrArg norm e
        _ ≤ ‖x‖ + ‖x - h‖ := norm_sub_le _ _
        _ ≤ R + R := add_le_add (hR _ hxK) (hR _ hxK')
    · exact Or.inl ⟨hx1, hxK⟩
  have hfin : volume ((E \ K) ∪ (h +ᵥ (E \ K))) ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (measure_union_le _ _) ?_)
    rw [volume_tr hDm]
    exact ENNReal.add_lt_top.2 ⟨hDtop.lt_top, hDtop.lt_top⟩
  have h1 : volume.real (E ∩ (h +ᵥ E)) ≤ volume.real ((E \ K) ∪ (h +ᵥ (E \ K))) :=
    measureReal_mono hsub hfin
  have h2 : volume.real ((E \ K) ∪ (h +ᵥ (E \ K))) ≤
      volume.real (E \ K) + volume.real (h +ᵥ (E \ K)) := measureReal_union_le _ _
  rw [real_tr hDm] at h2
  have h3 : volume.real (E ∩ (h +ᵥ E)) + phi_cont E h = volume.real E :=
    measureReal_inter_add_sdiff (measurableSet_tr hEm h) hEtop
  linarith

/-- The statement of `volume_S_cont_pos` with the extra hypothesis `ε < |E|` that it needs. -/
private lemma volume_S_cont_pos_of_lt {d : ℕ} {E : Set (Rd d)} (hEm : MeasurableSet E)
    (hEtop : volume E ≠ ⊤) {ε : ℝ} (hε : 0 < ε) (hε' : ε < volume.real E) :
    0 < volume.real (S_cont E ε) := by
  have hnhds : S_cont E ε ∈ nhds (0 : Rd d) := by
    have h0 : ∀ᶠ y in nhds (phi_cont E 0), y < ε := by
      rw [phi_cont_zero]
      exact gt_mem_nhds hε
    have h1 : ∀ᶠ x in nhds (0 : Rd d), phi_cont E x ≤ ε :=
      (((phi_cont_continuous hEm hEtop).tendsto 0).eventually h0).mono fun x hx => hx.le
    exact h1
  exact ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds volume hnhds).ne'
    (isCompact_S_cont hEm hEtop hε').measure_lt_top.ne

/-- Positivity of the volume of the sublevel set `S_cont E ε` for `0 < ε < volume.real E`. -/
theorem volume_S_cont_pos {d : ℕ} {E : Set (Rd d)} (hEm : MeasurableSet E)
    (hEtop : volume E ≠ ⊤) {ε : ℝ} (hε : 0 < ε) (hε' : ε < volume.real E) :
    0 < volume.real (S_cont E ε) :=
  volume_S_cont_pos_of_lt hEm hEtop hε hε'

/-- Fubini and the substitution `h = y - x`. -/
private lemma tonelli_core {d : ℕ} {A C : Set (Rd d)} (hA : MeasurableSet A)
    (hAtop : volume A ≠ ⊤) (hC : MeasurableSet C) {G : Rd d → ℝ} (hG : Integrable G) :
    Integrable (fun h : Rd d => G h * volume.real (A ∩ (h +ᵥ C))) ∧
      ∫ y in A, ∫ x in C, G (y - x) = ∫ h : Rd d, G h * volume.real (A ∩ (h +ᵥ C)) := by
  have hmeas : Measurable fun z : Rd d × Rd d => C.indicator (fun _ => (1 : ℝ)) (z.1 - z.2) :=
    (measurable_const.indicator hC).comp (measurable_fst.sub measurable_snd)
  have hF : Integrable (fun z : Rd d × Rd d =>
      A.indicator (fun _ => (1 : ℝ)) z.1 * G z.2 * C.indicator (fun _ => (1 : ℝ)) (z.1 - z.2))
      (volume.prod volume) :=
    ((integrable_ind hA hAtop).mul_prod hG).mul_bdd (c := 1) hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ind_norm_le C _)
  have hy : ∀ h : Rd d, ∫ y : Rd d, A.indicator (fun _ => (1 : ℝ)) y * G h *
      C.indicator (fun _ => (1 : ℝ)) (y - h) = G h * volume.real (A ∩ (h +ᵥ C)) := by
    intro h
    rw [← int_ind (hA.inter (measurableSet_tr hC h)), ← integral_const_mul]
    refine int_congr fun y => ?_
    by_cases h1 : y ∈ A <;> by_cases h2 : y - h ∈ C <;>
      simp [Set.indicator, mem_tr, h1, h2]
  have hh : ∀ y : Rd d, ∫ h : Rd d, A.indicator (fun _ => (1 : ℝ)) y * G h *
      C.indicator (fun _ => (1 : ℝ)) (y - h) =
        A.indicator (fun y => ∫ x in C, G (y - x)) y := by
    intro y
    have e1 : ∫ h : Rd d, G h * C.indicator (fun _ => (1 : ℝ)) (y - h) =
        ∫ x in C, G (y - x) := by
      calc ∫ h : Rd d, G h * C.indicator (fun _ => (1 : ℝ)) (y - h)
          = ∫ x : Rd d, G (y - x) * C.indicator (fun _ => (1 : ℝ)) (y - (y - x)) :=
            (integral_sub_left_eq_self
              (fun h : Rd d => G h * C.indicator (fun _ => (1 : ℝ)) (y - h)) volume y).symm
        _ = ∫ x : Rd d, C.indicator (fun x => G (y - x)) x := by
            refine int_congr fun x => ?_
            rw [sub_sub_cancel]
            by_cases h1 : x ∈ C <;> simp [h1]
        _ = ∫ x in C, G (y - x) := integral_indicator hC
    by_cases h1 : y ∈ A
    · rw [Set.indicator_of_mem h1 (fun y => ∫ x in C, G (y - x)), ← e1]
      refine int_congr fun h => ?_
      rw [Set.indicator_of_mem h1, one_mul]
    · rw [Set.indicator_of_notMem h1 (fun y => ∫ x in C, G (y - x))]
      have hz : ∀ h : Rd d, A.indicator (fun _ => (1 : ℝ)) y * G h *
          C.indicator (fun _ => (1 : ℝ)) (y - h) = 0 := fun h => by
        rw [Set.indicator_of_notMem h1, zero_mul, zero_mul]
      rw [int_congr hz]
      simp
  refine ⟨integ_congr hF.integral_prod_right hy, ?_⟩
  calc ∫ y in A, ∫ x in C, G (y - x)
      = ∫ y : Rd d, A.indicator (fun y => ∫ x in C, G (y - x)) y := (integral_indicator hA).symm
    _ = ∫ y : Rd d, ∫ h : Rd d, A.indicator (fun _ => (1 : ℝ)) y * G h *
          C.indicator (fun _ => (1 : ℝ)) (y - h) := int_congr fun y => (hh y).symm
    _ = ∫ h : Rd d, ∫ y : Rd d, A.indicator (fun _ => (1 : ℝ)) y * G h *
          C.indicator (fun _ => (1 : ℝ)) (y - h) := integral_integral_swap hF
    _ = ∫ h : Rd d, G h * volume.real (A ∩ (h +ᵥ C)) := int_congr hy

theorem lemma_2_1_base_cont {d : ℕ} {E : Set (Rd d)} (hEm : MeasurableSet E)
    (hE0 : 0 < volume E) (hEtop : volume E ≠ ⊤) :
    volume.real (S_cont E (volume.real E / 2)) ≤ 2 * volume.real E := by
  have hM : 0 < volume.real E := ENNReal.toReal_pos hE0.ne' hEtop
  have hSc : IsCompact (S_cont E (volume.real E / 2)) :=
    isCompact_S_cont hEm hEtop (by linarith)
  have hSm := hSc.measurableSet
  obtain ⟨hI, hEq⟩ := tonelli_core hEm hEtop hEm (integrable_ind hSm hSc.measure_lt_top.ne)
  have hinner : ∀ y : Rd d, ‖∫ x in E, (S_cont E (volume.real E / 2)).indicator
      (fun _ => (1 : ℝ)) (y - x)‖ ≤ 1 * volume.real E := fun y =>
    norm_setIntegral_le_of_norm_le_const hEtop.lt_top fun x _ => ind_norm_le _ _
  have hupper : ∫ y in E, ∫ x in E, (S_cont E (volume.real E / 2)).indicator
      (fun _ => (1 : ℝ)) (y - x) ≤ 1 * volume.real E * volume.real E :=
    (Real.le_norm_self _).trans
      (norm_setIntegral_le_of_norm_le_const hEtop.lt_top fun y _ => hinner y)
  have hlower : volume.real (S_cont E (volume.real E / 2)) * (volume.real E / 2) ≤
      ∫ h : Rd d, (S_cont E (volume.real E / 2)).indicator (fun _ => (1 : ℝ)) h *
        volume.real (E ∩ (h +ᵥ E)) := by
    rw [← int_ind hSm, ← integral_mul_const]
    refine integral_mono ((integrable_ind hSm hSc.measure_lt_top.ne).mul_const _) hI
      fun h => ?_
    change (S_cont E (volume.real E / 2)).indicator (fun _ => (1 : ℝ)) h * (volume.real E / 2) ≤
      (S_cont E (volume.real E / 2)).indicator (fun _ => (1 : ℝ)) h * volume.real (E ∩ (h +ᵥ E))
    by_cases hh : h ∈ S_cont E (volume.real E / 2)
    · have hh' : phi_cont E h ≤ volume.real E / 2 := hh
      have h3 : volume.real (E ∩ (h +ᵥ E)) + phi_cont E h = volume.real E :=
        measureReal_inter_add_sdiff (measurableSet_tr hEm h) hEtop
      rw [Set.indicator_of_mem hh, one_mul, one_mul]
      linarith
    · rw [Set.indicator_of_notMem hh, zero_mul, zero_mul]
  rw [hEq] at hupper
  have hM2 : 0 < volume.real E / 2 := by linarith
  refine le_of_mul_le_mul_right ?_ hM2
  calc volume.real (S_cont E (volume.real E / 2)) * (volume.real E / 2)
      ≤ 1 * volume.real E * volume.real E := hlower.trans hupper
    _ = 2 * volume.real E * (volume.real E / 2) := by ring

private lemma arith_step {a b X M : ℝ} (h : a * b = 1) :
    a * (2 * (X * b) * M) = 2 * X * M := by
  linear_combination (2 * X * M) * h

private lemma half_pow_mul_lt {M : ℝ} (hM : 0 < M) (j : ℕ) : (1 / 2 : ℝ) ^ (j + 1) * M < M :=
  mul_lt_of_lt_one_left hM (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero j))

/-- Lemma 2.1 with natural powers of `1 / 2`. -/
private lemma lemma_2_1_nat {d : ℕ} (hd : 1 ≤ d) {E : Set (Rd d)} (hEm : MeasurableSet E)
    (hE0 : 0 < volume E) (hEtop : volume E ≠ ⊤) (j : ℕ) :
    volume.real (S_cont E ((1 / 2 : ℝ) ^ (j + 1) * volume.real E)) ≤
      2 * ((1 / 2 : ℝ) ^ j) ^ d * volume.real E := by
  have hM : 0 < volume.real E := ENNReal.toReal_pos hE0.ne' hEtop
  induction j with
  | zero =>
    have e1 : (1 / 2 : ℝ) ^ (0 + 1) * volume.real E = volume.real E / 2 := by ring
    have e2 : 2 * ((1 / 2 : ℝ) ^ 0) ^ d * volume.real E = 2 * volume.real E := by simp
    rw [e1, e2]
    exact lemma_2_1_base_cont hEm hE0 hEtop
  | succ j ih =>
    have hSc := isCompact_S_cont hEm hEtop (half_pow_mul_lt hM (j + 1))
    have hSc' := isCompact_S_cont hEm hEtop (half_pow_mul_lt hM j)
    have hne : (S_cont E ((1 / 2 : ℝ) ^ (j + 1 + 1) * volume.real E)).Nonempty := by
      refine ⟨0, ?_⟩
      change phi_cont E 0 ≤ _
      rw [phi_cont_zero]
      positivity
    have e : (1 / 2 : ℝ) ^ (j + 1 + 1) * volume.real E =
        ((1 / 2 : ℝ) ^ (j + 1) * volume.real E) / 2 := by
      rw [pow_succ _ (j + 1)]
      ring
    have hsub : S_cont E ((1 / 2 : ℝ) ^ (j + 1 + 1) * volume.real E) +
        S_cont E ((1 / 2 : ℝ) ^ (j + 1 + 1) * volume.real E) ⊆
          S_cont E ((1 / 2 : ℝ) ^ (j + 1) * volume.real E) := by
      intro z hz
      obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_add.1 hz
      have hx' : phi_cont E x ≤ (1 / 2 : ℝ) ^ (j + 1 + 1) * volume.real E := hx
      have hy' : phi_cont E y ≤ (1 / 2 : ℝ) ^ (j + 1 + 1) * volume.real E := hy
      have hxy := phi_cont_subadd hEm hEtop x y
      rw [e] at hx' hy'
      change phi_cont E (x + y) ≤ (1 / 2 : ℝ) ^ (j + 1) * volume.real E
      linarith
    have h1 := volume_add_self_ge_Rd hd hSc hne
    have h2 : volume.real (S_cont E ((1 / 2 : ℝ) ^ (j + 1 + 1) * volume.real E) +
        S_cont E ((1 / 2 : ℝ) ^ (j + 1 + 1) * volume.real E)) ≤
          volume.real (S_cont E ((1 / 2 : ℝ) ^ (j + 1) * volume.real E)) :=
      measureReal_mono hsub hSc'.measure_lt_top.ne
    have h3 : (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ d = 1 := by
      rw [← mul_pow]
      norm_num
    have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    refine le_of_mul_le_mul_left ?_ h2d
    rw [pow_succ (1 / 2 : ℝ) j, mul_pow, arith_step h3]
    exact (h1.trans h2).trans ih

theorem lemma_2_1_cont {d : ℕ} (hd : 1 ≤ d) {E : Set (Rd d)} (hEm : MeasurableSet E)
    (hE0 : 0 < volume E) (hEtop : volume E ≠ ⊤) (j : ℕ) :
    volume.real (S_cont E ((2 : ℝ) ^ (-(↑j + 1 : ℤ)) * volume.real E)) ≤
      (2 : ℝ) ^ (1 - (d : ℤ) * (j : ℤ)) * volume.real E := by
  have n1 : ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) := by simp
  have n2 : ((d : ℤ) * (j : ℤ)) = ((j * d : ℕ) : ℤ) := by
    rw [Nat.cast_mul, mul_comm]
  have e1 : (2 : ℝ) ^ (-(↑j + 1 : ℤ)) = (1 / 2 : ℝ) ^ (j + 1) := by
    rw [n1, zpow_neg, zpow_natCast, one_div, inv_pow]
  have e2 : (2 : ℝ) ^ (1 - (d : ℤ) * (j : ℤ)) = 2 * ((1 / 2 : ℝ) ^ j) ^ d := by
    rw [zpow_sub₀ two_ne_zero, zpow_one, n2, zpow_natCast, one_div, inv_pow, inv_pow,
      ← pow_mul, div_eq_mul_inv]
  rw [e1, e2]
  exact lemma_2_1_nat hd hEm hE0 hEtop j

/-! ### 3. Plancherel, Lemma 3.1, Proposition 3.2, and eq. (3.3) on `ℝ^d` -/

private lemma L2_sq {d : ℕ} (u : Lp ℂ 2 (volume : Measure (Rd d))) :
    ∫ x : Rd d, ‖u x‖ ^ 2 = ‖u‖ ^ 2 := by
  have h1 : (inner ℂ u u : ℂ) = ∫ x : Rd d, (inner ℂ (u x) (u x) : ℂ) := L2.inner_def u u
  have h2 : ∫ x : Rd d, (inner ℂ (u x) (u x) : ℂ) = ((∫ x : Rd d, ‖u x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine int_congr fun x => ?_
    rw [inner_self_eq_norm_sq_to_K]
    exact (Complex.ofReal_pow ‖u x‖ 2).symm
  have h3 : (inner ℂ u u : ℂ) = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    exact (Complex.ofReal_pow ‖u‖ 2).symm
  exact Complex.ofReal_injective (h2.symm.trans (h1.symm.trans h3))

/-- On `L¹ ∩ L²` the Fourier integral and the `L²` Fourier transform coincide a.e. -/
private lemma fourier_ae {d : ℕ} {f : Rd d → ℂ} (hf1 : Integrable f)
    (hf2 : MemLp f 2 volume) :
    ∀ᵐ x : Rd d, 𝓕 f x = (𝓕 (hf2.toLp f) : Lp ℂ 2 (volume : Measure (Rd d))) x := by
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      continuous_inner hf1
  refine ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable
    ((Lp.memLp _).locallyIntegrable fact_one_le_two_ennreal.elim) ?_
  intro g hg hgc
  have hgc' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left (by simp)
  obtain ⟨G, hG⟩ : ∃ G : 𝓢(Rd d, ℂ), ∀ x, G x = (g x : ℂ) :=
    ⟨hgc'.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg), fun x => rfl⟩
  have h1 := DFunLike.congr_fun (Lp.fourier_toTemperedDistribution_eq (hf2.toLp f)) G
  rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply] at h1
  have h2 : ∫ ξ : Rd d, 𝓕 f ξ • G ξ = ∫ x : Rd d, f x • 𝓕 (G : Rd d → ℂ) x := by
    have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (μ := (volume : Measure (Rd d))) (ν := (volume : Measure (Rd d)))
      (L := innerₗ (Rd d)) (f := f) (g := (G : Rd d → ℂ))
      Real.continuous_fourierChar continuous_inner hf1 G.integrable
    rw [flip_innerₗ] at h
    exact h
  calc ∫ x : Rd d, g x • 𝓕 f x = ∫ x : Rd d, 𝓕 f x • G x := by
        refine int_congr fun x => ?_
        rw [hG, Complex.real_smul, smul_eq_mul, mul_comm]
    _ = ∫ x : Rd d, f x • 𝓕 (G : Rd d → ℂ) x := h2
    _ = ∫ x : Rd d, (𝓕 G) x • (hf2.toLp f) x := by
        refine integral_congr_ae (hf2.coeFn_toLp.mono fun x hx => ?_)
        change f x • 𝓕 (G : Rd d → ℂ) x = 𝓕 (G : Rd d → ℂ) x • (hf2.toLp f) x
        rw [hx, smul_eq_mul, smul_eq_mul, mul_comm]
    _ = ∫ x : Rd d, G x • (𝓕 (hf2.toLp f) : Lp ℂ 2 (volume : Measure (Rd d))) x := h1
    _ = ∫ x : Rd d, g x • (𝓕 (hf2.toLp f) : Lp ℂ 2 (volume : Measure (Rd d))) x := by
        refine int_congr fun x => ?_
        rw [hG, Complex.real_smul, smul_eq_mul]

private lemma planch_core {d : ℕ} {f : Rd d → ℂ} (hf1 : Integrable f)
    (hf2 : MemLp f 2 volume) :
    Integrable (fun x : Rd d => ‖𝓕 f x‖ ^ 2) ∧
      ∫ x : Rd d, ‖𝓕 f x‖ ^ 2 = ∫ x : Rd d, ‖f x‖ ^ 2 := by
  have hae := fourier_ae hf1 hf2
  have h0 := (memLp_two_iff_integrable_sq_norm
    (Lp.aestronglyMeasurable (𝓕 (hf2.toLp f)))).1 (Lp.memLp (𝓕 (hf2.toLp f)))
  refine ⟨h0.congr (hae.mono fun x hx => by simp only [hx]), ?_⟩
  calc ∫ x : Rd d, ‖𝓕 f x‖ ^ 2
      = ∫ x : Rd d, ‖(𝓕 (hf2.toLp f) : Lp ℂ 2 (volume : Measure (Rd d))) x‖ ^ 2 :=
        integral_congr_ae (hae.mono fun x hx => by simp only [hx])
    _ = ‖(𝓕 (hf2.toLp f) : Lp ℂ 2 (volume : Measure (Rd d)))‖ ^ 2 := L2_sq _
    _ = ‖hf2.toLp f‖ ^ 2 := by rw [Lp.norm_fourier_eq]
    _ = ∫ x : Rd d, ‖(hf2.toLp f) x‖ ^ 2 := (L2_sq _).symm
    _ = ∫ x : Rd d, ‖f x‖ ^ 2 :=
        integral_congr_ae (hf2.coeFn_toLp.mono fun x hx => by simp only [hx])

private lemma hatFn_eq {d : ℕ} (f : Rd d → ℝ) (h : Rd d) :
    hatFn_cont f h = 𝓕 (fun x : Rd d => (f x : ℂ)) ((2 * Real.pi)⁻¹ • h) := by
  rw [Real.fourier_eq']
  unfold hatFn_cont
  refine int_congr fun v => ?_
  have e1 : -2 * Real.pi * (2 * Real.pi)⁻¹ = -1 := by
    rw [neg_mul, neg_mul, mul_inv_cancel₀ (by positivity)]
  have e2 : (-2 * Real.pi * (inner ℝ v ((2 * Real.pi)⁻¹ • h) : ℝ) : ℝ) = -(inner ℝ v h : ℝ) := by
    rw [real_inner_smul_right, ← mul_assoc, e1, neg_one_mul]
  have e3 : (((-(inner ℝ v h : ℝ)) : ℝ) : ℂ) * Complex.I =
      -(Complex.I * ((inner ℝ v h : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [e2, e3, smul_eq_mul]
  exact mul_comm _ _

theorem plancherel_cont {d : ℕ} {f : Rd d → ℝ}
    (hf1 : Integrable f) (hf2 : MemLp f 2 volume) :
    Integrable (fun h : Rd d => ‖hatFn_cont f h‖ ^ 2) ∧
    ∫ h : Rd d, ‖hatFn_cont f h‖ ^ 2 = (2 * Real.pi) ^ d * ∫ x : Rd d, (f x) ^ 2 := by
  have hF1 : Integrable (fun x : Rd d => (f x : ℂ)) := hf1.ofReal
  have hF2 : MemLp (fun x : Rd d => (f x : ℂ)) 2 volume := hf2.ofReal
  obtain ⟨hI, hE⟩ := planch_core hF1 hF2
  have hR : (2 * Real.pi)⁻¹ ≠ 0 := by positivity
  refine ⟨integ_congr (hI.comp_smul hR) fun h => by rw [hatFn_eq], ?_⟩
  calc ∫ h : Rd d, ‖hatFn_cont f h‖ ^ 2
      = ∫ h : Rd d, ‖𝓕 (fun x : Rd d => (f x : ℂ)) ((2 * Real.pi)⁻¹ • h)‖ ^ 2 :=
        int_congr fun h => by rw [hatFn_eq]
    _ = |(((2 * Real.pi)⁻¹) ^ Module.finrank ℝ (Rd d))⁻¹| •
          ∫ w : Rd d, ‖𝓕 (fun x : Rd d => (f x : ℂ)) w‖ ^ 2 :=
        Measure.integral_comp_smul volume
          (fun w : Rd d => ‖𝓕 (fun x : Rd d => (f x : ℂ)) w‖ ^ 2) ((2 * Real.pi)⁻¹)
    _ = (2 * Real.pi) ^ d * ∫ x : Rd d, ‖(f x : ℂ)‖ ^ 2 := by
        rw [hE, finrank_euclideanSpace_fin, smul_eq_mul, inv_pow, inv_inv,
          abs_of_pos (by positivity)]
    _ = (2 * Real.pi) ^ d * ∫ x : Rd d, (f x) ^ 2 := by
        refine congrArg (fun z : ℝ => (2 * Real.pi) ^ d * z) (int_congr fun x => ?_)
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma memLp_ind {d : ℕ} {S : Set (Rd d)} (hS : MeasurableSet S) (ht : volume S ≠ ⊤) :
    MemLp (S.indicator fun _ => (1 : ℝ)) 2 (volume : Measure (Rd d)) :=
  memLp_indicator_const 2 hS.nullMeasurableSet (1 : ℝ) (Or.inr ht)
private lemma hatFn_ind {d : ℕ} {B : Set (Rd d)} (hB : MeasurableSet B) (h : Rd d) :
    hatFn_cont (B.indicator fun _ => (1 : ℝ)) h = hatInd_cont B h := by
  unfold hatFn_cont hatInd_cont
  rw [← integral_indicator hB]
  refine int_congr fun p => ?_
  by_cases hp : p ∈ B
  · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, Complex.ofReal_one, one_mul]
  · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, Complex.ofReal_zero, zero_mul]

private lemma int_ind_sq {d : ℕ} {S : Set (Rd d)} (hS : MeasurableSet S) :
    ∫ x : Rd d, (S.indicator (fun _ => (1 : ℝ)) x) ^ 2 = volume.real S := by
  rw [← int_ind hS]
  refine int_congr fun x => ?_
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx, one_pow]
  · rw [Set.indicator_of_notMem hx, zero_pow two_ne_zero]

theorem plancherel_ind_cont {d : ℕ} {B : Set (Rd d)} (hBm : MeasurableSet B)
    (hBtop : volume B ≠ ⊤) :
    Integrable (fun h : Rd d => ‖hatInd_cont B h‖ ^ 2) ∧
    ∫ h : Rd d, ‖hatInd_cont B h‖ ^ 2 = (2 * Real.pi) ^ d * volume.real B := by
  obtain ⟨h1, h2⟩ := plancherel_cont (integrable_ind hBm hBtop) (memLp_ind hBm hBtop)
  refine ⟨integ_congr h1 fun h => by rw [hatFn_ind hBm], ?_⟩
  rw [int_ind_sq hBm] at h2
  rw [← h2]
  exact int_congr fun h => by rw [hatFn_ind hBm]

/-- Lemma 3.1, eq. (3.1) on `ℝ^d`:
`(2π)^{2d} 𝒱(A, B) = ∫ |𝟏̂_B(h)|² φ_A(h) dh`. -/
theorem lemma_3_1_V_cont {d : ℕ} {A B : Set (Rd d)}
    (hAm : MeasurableSet A) (hAtop : volume A ≠ ⊤)
    (hBm : MeasurableSet B) (hBtop : volume B ≠ ⊤) :
    Integrable (fun h : Rd d => ‖hatInd_cont B h‖ ^ 2 * phi_cont A h) ∧
    (2 * Real.pi) ^ (2 * d) * V_cont A B =
      ∫ h : Rd d, ‖hatInd_cont B h‖ ^ 2 * phi_cont A h := by
  have hset : ∀ h : Rd d, volume.real (A ∩ (h +ᵥ Aᶜ)) = phi_cont A h := by
    intro h
    have e : A ∩ (h +ᵥ Aᶜ) = A \ (h +ᵥ A) := by
      ext x
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun h3 => mem_tr.1 h2 (mem_tr.1 h3)⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, mem_tr.2 fun h3 => h2 (mem_tr.2 h3)⟩
    rw [e]
    rfl
  obtain ⟨h1, h2⟩ := tonelli_core hAm hAtop hAm.compl (plancherel_ind_cont hBm hBtop).1
  refine ⟨integ_congr h1 fun h => by rw [hset], ?_⟩
  have hP : ((2 * Real.pi) ^ (2 * d) : ℝ) ≠ 0 := by positivity
  unfold V_cont
  rw [mul_inv_cancel_left₀ hP, h2]
  exact int_congr fun h => by rw [hset]

private lemma norm_phase (t : ℝ) : ‖Complex.exp (-(Complex.I * (t : ℂ)))‖ = 1 := by
  have e : -(Complex.I * (t : ℂ)) = ((-t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [e, Complex.norm_exp_ofReal_mul_I]

private lemma phase_sq_le (t : ℝ) :
    ‖‖1 - Complex.exp (-(Complex.I * (t : ℂ)))‖ ^ 2‖ ≤ 4 := by
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : ‖1 - Complex.exp (-(Complex.I * (t : ℂ)))‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_phase, norm_one]
    norm_num
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  linarith

private lemma int_phase {d : ℕ} {f : Rd d → ℝ} (hf : Integrable f) (p : Rd d) :
    Integrable (fun x : Rd d => (f x : ℂ) *
      Complex.exp (-(Complex.I * ((inner ℝ x p : ℝ) : ℂ)))) := by
  have hc : Integrable (fun x : Rd d => (f x : ℂ)) := hf.ofReal
  have hcont : Continuous fun x : Rd d =>
      Complex.exp (-(Complex.I * ((inner ℝ x p : ℝ) : ℂ))) := by fun_prop
  exact hc.mul_bdd (c := 1) hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => (norm_phase _).le)

/-- The transform of `x ↦ f x - f (x - h)`. -/
private lemma hat_shift {d : ℕ} {f : Rd d → ℝ} (hf : Integrable f) (h p : Rd d) :
    hatFn_cont (fun x => f x - f (x - h)) p =
      hatFn_cont f p * (1 - Complex.exp (-(Complex.I * ((inner ℝ h p : ℝ) : ℂ)))) := by
  have c1 := int_phase hf p
  have c2 := int_phase (hf.comp_sub_right h) p
  have e2 : ∫ x : Rd d, ((f (x - h) : ℝ) : ℂ) *
      Complex.exp (-(Complex.I * ((inner ℝ x p : ℝ) : ℂ))) =
        hatFn_cont f p * Complex.exp (-(Complex.I * ((inner ℝ h p : ℝ) : ℂ))) := by
    calc ∫ x : Rd d, ((f (x - h) : ℝ) : ℂ) *
          Complex.exp (-(Complex.I * ((inner ℝ x p : ℝ) : ℂ)))
        = ∫ x : Rd d, ((f (x - h) : ℝ) : ℂ) *
            Complex.exp (-(Complex.I * ((inner ℝ (x - h) p : ℝ) : ℂ))) *
              Complex.exp (-(Complex.I * ((inner ℝ h p : ℝ) : ℂ))) := by
          refine int_congr fun x => ?_
          have e : -(Complex.I * ((inner ℝ (x - h) p : ℝ) : ℂ)) +
              -(Complex.I * ((inner ℝ h p : ℝ) : ℂ)) =
                -(Complex.I * ((inner ℝ x p : ℝ) : ℂ)) := by
            rw [inner_sub_left, Complex.ofReal_sub]
            ring
          rw [mul_assoc, ← Complex.exp_add, e]
      _ = ∫ x : Rd d, ((f x : ℝ) : ℂ) *
            Complex.exp (-(Complex.I * ((inner ℝ x p : ℝ) : ℂ))) *
              Complex.exp (-(Complex.I * ((inner ℝ h p : ℝ) : ℂ))) :=
          integral_sub_right_eq_self (fun x : Rd d => ((f x : ℝ) : ℂ) *
            Complex.exp (-(Complex.I * ((inner ℝ x p : ℝ) : ℂ))) *
              Complex.exp (-(Complex.I * ((inner ℝ h p : ℝ) : ℂ)))) h
      _ = hatFn_cont f p * Complex.exp (-(Complex.I * ((inner ℝ h p : ℝ) : ℂ))) :=
          integral_mul_const _ _
  calc hatFn_cont (fun x => f x - f (x - h)) p
      = ∫ x : Rd d, (((f x : ℝ) : ℂ) * Complex.exp (-(Complex.I * ((inner ℝ x p : ℝ) : ℂ))) -
          ((f (x - h) : ℝ) : ℂ) * Complex.exp (-(Complex.I * ((inner ℝ x p : ℝ) : ℂ)))) := by
        unfold hatFn_cont
        refine int_congr fun x => ?_
        change ((f x - f (x - h) : ℝ) : ℂ) * _ = _
        rw [Complex.ofReal_sub, sub_mul]
    _ = hatFn_cont f p - ∫ x : Rd d, ((f (x - h) : ℝ) : ℂ) *
          Complex.exp (-(Complex.I * ((inner ℝ x p : ℝ) : ℂ))) := integral_sub c1 c2
    _ = hatFn_cont f p * (1 - Complex.exp (-(Complex.I * ((inner ℝ h p : ℝ) : ℂ)))) := by
        rw [e2]
        ring

/-- Plancherel for `x ↦ f x - f (x - h)`. -/
private lemma shift_planch {d : ℕ} {f : Rd d → ℝ} (hf1 : Integrable f)
    (hf2 : MemLp f 2 volume) (h : Rd d) :
    ∫ p : Rd d, ‖hatFn_cont f p‖ ^ 2 *
        ‖1 - Complex.exp (-(Complex.I * ((inner ℝ h p : ℝ) : ℂ)))‖ ^ 2 =
      (2 * Real.pi) ^ d * ∫ x : Rd d, (f x - f (x - h)) ^ 2 := by
  have g1 : Integrable (fun x : Rd d => f x - f (x - h)) := hf1.sub (hf1.comp_sub_right h)
  have g2 : MemLp (fun x : Rd d => f x - f (x - h)) 2 volume :=
    hf2.sub (hf2.comp_measurePreserving (measurePreserving_sub_right volume h))
  have key : ∫ p : Rd d, ‖hatFn_cont (fun x => f x - f (x - h)) p‖ ^ 2 =
      (2 * Real.pi) ^ d * ∫ x : Rd d, (f x - f (x - h)) ^ 2 := (plancherel_cont g1 g2).2
  rw [← key]
  refine int_congr fun p => ?_
  rw [hat_shift hf1 h p, norm_mul, mul_pow]

private lemma ind_sub_sq {d : ℕ} {B : Set (Rd d)} (hBm : MeasurableSet B)
    (hBtop : volume B ≠ ⊤) (p : Rd d) :
    ∫ x : Rd d, (B.indicator (fun _ => (1 : ℝ)) x - B.indicator (fun _ => (1 : ℝ)) (x - p)) ^ 2 =
      2 * phi_cont B p := by
  have hTm := measurableSet_tr hBm p
  have hTtop : volume (p +ᵥ B) ≠ ⊤ := by
    rw [volume_tr hBm]
    exact hBtop
  have t1 : volume (B \ (p +ᵥ B)) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono fun x hx => hx.1) hBtop.lt_top)
  have t2 : volume ((p +ᵥ B) \ B) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono fun x hx => hx.1) hTtop.lt_top)
  calc ∫ x : Rd d, (B.indicator (fun _ => (1 : ℝ)) x -
        B.indicator (fun _ => (1 : ℝ)) (x - p)) ^ 2
      = ∫ x : Rd d, ((B \ (p +ᵥ B)).indicator (fun _ => (1 : ℝ)) x +
          ((p +ᵥ B) \ B).indicator (fun _ => (1 : ℝ)) x) := by
        refine int_congr fun x => ?_
        by_cases h1 : x ∈ B <;> by_cases h2 : x - p ∈ B <;>
          simp [Set.indicator, mem_tr, h1, h2]
    _ = (∫ x : Rd d, (B \ (p +ᵥ B)).indicator (fun _ => (1 : ℝ)) x) +
          ∫ x : Rd d, ((p +ᵥ B) \ B).indicator (fun _ => (1 : ℝ)) x :=
        integral_add (integrable_ind (hBm.diff hTm) t1) (integrable_ind (hTm.diff hBm) t2)
    _ = phi_cont B p + phi_cont B p := by
        rw [int_ind (hBm.diff hTm), int_ind (hTm.diff hBm), sdiff_tr hBm hBtop p]
        rfl
    _ = 2 * phi_cont B p := by ring

/-- Lemma 3.1, eq. (3.2) on `ℝ^d`:
`∫ |𝟏̂_B(h)|² (∫ (s(x) - s(x - h))² dx) dh = 2 ∫ |ŝ(p)|² φ_B(p) dp`. -/
theorem lemma_3_1_s_cont {d : ℕ} {B : Set (Rd d)}
    (hBm : MeasurableSet B) (hBtop : volume B ≠ ⊤)
    {s : Rd d → ℝ} (hs1 : Integrable s) (hs2 : MemLp s 2 volume) :
    Integrable (fun h : Rd d => ‖hatInd_cont B h‖ ^ 2 * ∫ x : Rd d, (s x - s (x - h)) ^ 2) ∧
    Integrable (fun p : Rd d => ‖hatFn_cont s p‖ ^ 2 * phi_cont B p) ∧
    ∫ h : Rd d, ‖hatInd_cont B h‖ ^ 2 * (∫ x : Rd d, (s x - s (x - h)) ^ 2) =
      2 * ∫ p : Rd d, ‖hatFn_cont s p‖ ^ 2 * phi_cont B p := by
  have hP : (0 : ℝ) < (2 * Real.pi) ^ d := by positivity
  have hP2 : (0 : ℝ) < (2 * Real.pi) ^ d * 2 := by positivity
  have hu := (plancherel_ind_cont hBm hBtop).1
  have hv := (plancherel_cont hs1 hs2).1
  have hb : ∀ p : Rd d, ∫ h : Rd d, ‖hatInd_cont B h‖ ^ 2 *
      ‖1 - Complex.exp (-(Complex.I * ((inner ℝ h p : ℝ) : ℂ)))‖ ^ 2 =
        (2 * Real.pi) ^ d * (2 * phi_cont B p) := by
    intro p
    rw [← ind_sub_sq hBm hBtop p,
      ← shift_planch (integrable_ind hBm hBtop) (memLp_ind hBm hBtop) p]
    refine int_congr fun h => ?_
    rw [hatFn_ind hBm, real_inner_comm p h]
  have hcont : Continuous fun z : Rd d × Rd d =>
      ‖1 - Complex.exp (-(Complex.I * ((inner ℝ z.1 z.2 : ℝ) : ℂ)))‖ ^ 2 := by fun_prop
  have hH : Integrable (fun z : Rd d × Rd d =>
      ‖hatInd_cont B z.1‖ ^ 2 * ‖hatFn_cont s z.2‖ ^ 2 *
        ‖1 - Complex.exp (-(Complex.I * ((inner ℝ z.1 z.2 : ℝ) : ℂ)))‖ ^ 2)
      (volume.prod volume) :=
    (hu.mul_prod hv).mul_bdd (c := 4) hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => phase_sq_le _)
  have i1 : ∀ h : Rd d, ∫ p : Rd d, ‖hatInd_cont B h‖ ^ 2 * ‖hatFn_cont s p‖ ^ 2 *
      ‖1 - Complex.exp (-(Complex.I * ((inner ℝ h p : ℝ) : ℂ)))‖ ^ 2 =
        (2 * Real.pi) ^ d *
          (‖hatInd_cont B h‖ ^ 2 * ∫ x : Rd d, (s x - s (x - h)) ^ 2) := by
    intro h
    rw [mul_left_comm, ← shift_planch hs1 hs2 h, ← integral_const_mul]
    exact int_congr fun p => mul_assoc _ _ _
  have i2 : ∀ p : Rd d, ∫ h : Rd d, ‖hatInd_cont B h‖ ^ 2 * ‖hatFn_cont s p‖ ^ 2 *
      ‖1 - Complex.exp (-(Complex.I * ((inner ℝ h p : ℝ) : ℂ)))‖ ^ 2 =
        (2 * Real.pi) ^ d * 2 * (‖hatFn_cont s p‖ ^ 2 * phi_cont B p) := by
    intro p
    have e : (2 * Real.pi) ^ d * 2 * (‖hatFn_cont s p‖ ^ 2 * phi_cont B p) =
        ‖hatFn_cont s p‖ ^ 2 * ((2 * Real.pi) ^ d * (2 * phi_cont B p)) := by ring
    rw [e, ← hb p, ← integral_const_mul]
    exact int_congr fun h => by ring
  refine ⟨integ_congr (hH.integral_prod_left.const_mul ((2 * Real.pi) ^ d)⁻¹) fun h => ?_,
    integ_congr (hH.integral_prod_right.const_mul ((2 * Real.pi) ^ d * 2)⁻¹) fun p => ?_, ?_⟩
  · exact (congrArg (fun z : ℝ => ((2 * Real.pi) ^ d)⁻¹ * z) (i1 h)).trans
      (inv_mul_cancel_left₀ hP.ne' _)
  · exact (congrArg (fun z : ℝ => ((2 * Real.pi) ^ d * 2)⁻¹ * z) (i2 p)).trans
      (inv_mul_cancel_left₀ hP2.ne' _)
  · refine mul_left_cancel₀ hP.ne' ?_
    calc (2 * Real.pi) ^ d *
          ∫ h : Rd d, ‖hatInd_cont B h‖ ^ 2 * (∫ x : Rd d, (s x - s (x - h)) ^ 2)
        = ∫ h : Rd d, (2 * Real.pi) ^ d *
            (‖hatInd_cont B h‖ ^ 2 * ∫ x : Rd d, (s x - s (x - h)) ^ 2) :=
          (integral_const_mul _ _).symm
      _ = ∫ h : Rd d, ∫ p : Rd d, ‖hatInd_cont B h‖ ^ 2 * ‖hatFn_cont s p‖ ^ 2 *
            ‖1 - Complex.exp (-(Complex.I * ((inner ℝ h p : ℝ) : ℂ)))‖ ^ 2 :=
          int_congr fun h => (i1 h).symm
      _ = ∫ p : Rd d, ∫ h : Rd d, ‖hatInd_cont B h‖ ^ 2 * ‖hatFn_cont s p‖ ^ 2 *
            ‖1 - Complex.exp (-(Complex.I * ((inner ℝ h p : ℝ) : ℂ)))‖ ^ 2 :=
          integral_integral_swap hH
      _ = ∫ p : Rd d, (2 * Real.pi) ^ d * 2 * (‖hatFn_cont s p‖ ^ 2 * phi_cont B p) :=
          int_congr i2
      _ = (2 * Real.pi) ^ d * 2 * ∫ p : Rd d, ‖hatFn_cont s p‖ ^ 2 * phi_cont B p :=
          integral_const_mul _ _
      _ = (2 * Real.pi) ^ d * (2 * ∫ p : Rd d, ‖hatFn_cont s p‖ ^ 2 * phi_cont B p) :=
          mul_assoc _ _ _

private lemma hatFn_norm_le {d : ℕ} (s : Rd d → ℝ) (p : Rd d) :
    ‖hatFn_cont s p‖ ≤ ∫ x : Rd d, |s x| := by
  unfold hatFn_cont
  refine (norm_integral_le_integral_norm _).trans (le_of_eq (int_congr fun x => ?_))
  rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- Real-number bookkeeping: from `t / 2` between two powers of `1 / 2`. -/
private lemma arith_eps {M t q : ℝ} (hM : 0 < M) (hq : t / 2 ≤ q) :
    M * t / 4 ≤ q / 2 * M := by
  have h := mul_le_mul_of_nonneg_right hq hM.le
  linarith

private lemma arith_mass {N1 M P N2 T vS v : ℝ} (hT : T * (4 * N1 ^ 2 * M) ≤ P * N2)
    (hvS : vS ≤ 2 * T * M) (hv : v ≤ N1 ^ 2 * vS) : v ≤ P * N2 / 2 := by
  have h := mul_le_mul_of_nonneg_left hvS (sq_nonneg N1)
  have e : N1 ^ 2 * (2 * T * M) = T * (4 * N1 ^ 2 * M) / 2 := by ring
  rw [e] at h
  linarith

/-- The concentration estimate behind Proposition 3.2, for one admissible scale `t`. -/
private lemma prop_core {d : ℕ} (hd : 1 ≤ d) {B : Set (Rd d)}
    (hBm : MeasurableSet B) (hB0 : 0 < volume B) (hBtop : volume B ≠ ⊤)
    {s : Rd d → ℝ} (hs1 : Integrable s) (hs2 : MemLp s 2 volume) {N1 N2 t : ℝ}
    (hN1 : ∫ x : Rd d, |s x| = N1) (hN2 : ∫ x : Rd d, (s x) ^ 2 = N2)
    (ht0 : 0 < t) (ht2 : t ≤ 2)
    (ht : t ^ d * (4 * N1 ^ 2 * volume.real B) ≤ (2 * Real.pi) ^ d * N2) :
    ((2 * Real.pi) ^ d / 8) * volume.real B * N2 * t ≤
      ∫ p : Rd d, ‖hatFn_cont s p‖ ^ 2 * phi_cont B p := by
  have hM : 0 < volume.real B := ENNReal.toReal_pos hB0.ne' hBtop
  obtain ⟨hv, hvtot⟩ := plancherel_cont hs1 hs2
  have hvphi := (lemma_3_1_s_cont hBm hBtop hs1 hs2).2.1
  rw [hN2] at hvtot
  obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near_of_lt_one (x := t / 2) (y := (1 / 2 : ℝ))
    (by linarith) (by linarith) (by norm_num) (by norm_num)
  have ej : (1 / 2 : ℝ) ^ (j + 1) = (1 / 2 : ℝ) ^ j / 2 := by
    rw [pow_succ]
    ring
  have hεlt : volume.real B * t / 4 < volume.real B := by
    have := mul_le_mul_of_nonneg_left ht2 hM.le
    linarith
  have hSc : IsCompact (S_cont B (volume.real B * t / 4)) := isCompact_S_cont hBm hBtop hεlt
  have hSm := hSc.measurableSet
  have hεle : volume.real B * t / 4 ≤ (1 / 2 : ℝ) ^ (j + 1) * volume.real B := by
    rw [ej]
    exact arith_eps hM hj2
  have hsub : S_cont B (volume.real B * t / 4) ⊆
      S_cont B ((1 / 2 : ℝ) ^ (j + 1) * volume.real B) := by
    intro p hp
    have hp' : phi_cont B p ≤ volume.real B * t / 4 := hp
    exact hp'.trans hεle
  have hvolS : volume.real (S_cont B (volume.real B * t / 4)) ≤ 2 * t ^ d * volume.real B := by
    have h1 : volume.real (S_cont B (volume.real B * t / 4)) ≤
        volume.real (S_cont B ((1 / 2 : ℝ) ^ (j + 1) * volume.real B)) :=
      measureReal_mono hsub
        (isCompact_S_cont hBm hBtop (half_pow_mul_lt hM j)).measure_lt_top.ne
    have h2 := lemma_2_1_nat hd hBm hB0 hBtop j
    have hjt : (1 / 2 : ℝ) ^ j ≤ t := by linarith
    have h3 : ((1 / 2 : ℝ) ^ j) ^ d ≤ t ^ d := pow_le_pow_left₀ (by positivity) hjt d
    refine (h1.trans h2).trans (mul_le_mul_of_nonneg_right ?_ hM.le)
    linarith
  have hinS : ∫ p in S_cont B (volume.real B * t / 4), ‖hatFn_cont s p‖ ^ 2 ≤
      N1 ^ 2 * volume.real (S_cont B (volume.real B * t / 4)) := by
    refine (Real.le_norm_self _).trans
      (norm_setIntegral_le_of_norm_le_const hSc.measure_lt_top fun p _ => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← hN1]
    exact pow_le_pow_left₀ (norm_nonneg _) (hatFn_norm_le s p) 2
  have hinS2 : ∫ p in S_cont B (volume.real B * t / 4), ‖hatFn_cont s p‖ ^ 2 ≤
      (2 * Real.pi) ^ d * N2 / 2 := arith_mass ht hvolS hinS
  have hsplit := integral_add_compl hSm hv
  rw [hvtot] at hsplit
  have hout : (2 * Real.pi) ^ d * N2 / 2 ≤
      ∫ p in (S_cont B (volume.real B * t / 4))ᶜ, ‖hatFn_cont s p‖ ^ 2 := by linarith
  have hε0 : 0 ≤ volume.real B * t / 4 := by positivity
  calc ((2 * Real.pi) ^ d / 8) * volume.real B * N2 * t
      = ((2 * Real.pi) ^ d * N2 / 2) * (volume.real B * t / 4) := by ring
    _ ≤ (∫ p in (S_cont B (volume.real B * t / 4))ᶜ, ‖hatFn_cont s p‖ ^ 2) *
          (volume.real B * t / 4) := mul_le_mul_of_nonneg_right hout hε0
    _ = ∫ p in (S_cont B (volume.real B * t / 4))ᶜ,
          ‖hatFn_cont s p‖ ^ 2 * (volume.real B * t / 4) := (integral_mul_const _ _).symm
    _ ≤ ∫ p in (S_cont B (volume.real B * t / 4))ᶜ, ‖hatFn_cont s p‖ ^ 2 * phi_cont B p := by
        refine setIntegral_mono_on (hv.mul_const _).integrableOn hvphi.integrableOn hSm.compl
          fun p hp => ?_
        have hp' : volume.real B * t / 4 < phi_cont B p := lt_of_not_ge fun hle => hp hle
        exact mul_le_mul_of_nonneg_left hp'.le (sq_nonneg _)
    _ ≤ ∫ p : Rd d, ‖hatFn_cont s p‖ ^ 2 * phi_cont B p :=
        setIntegral_le_integral hvphi (Filter.Eventually.of_forall fun p =>
          mul_nonneg (sq_nonneg _) (phi_cont_nonneg _ _))

private lemma arith_r {P N1 N2 M : ℝ} (hN1 : N1 ≠ 0) (hN2 : N2 ≠ 0) (hM : M ≠ 0) :
    P / (4 * (N1 ^ 2 / N2) * M) * (4 * N1 ^ 2 * M) = P * N2 := by
  field_simp

/-- Proposition 3.2 with the two norms as parameters. -/
private lemma prop_mid {d : ℕ} (hd : 1 ≤ d) {B : Set (Rd d)}
    (hBm : MeasurableSet B) (hB0 : 0 < volume B) (hBtop : volume B ≠ ⊤)
    {s : Rd d → ℝ} (hs1 : Integrable s) (hs2 : MemLp s 2 volume) {N1 N2 : ℝ}
    (hN1 : ∫ x : Rd d, |s x| = N1) (hN2 : ∫ x : Rd d, (s x) ^ 2 = N2) (hN2pos : 0 < N2) :
    ((2 * Real.pi) ^ d / 8) * volume.real B * N2 *
        min 2 (((2 * Real.pi) ^ d / (4 * (N1 ^ 2 / N2) * volume.real B)) ^
          ((1 : ℝ) / (d : ℝ))) ≤
      ∫ p : Rd d, ‖hatFn_cont s p‖ ^ 2 * phi_cont B p := by
  have hM : 0 < volume.real B := ENNReal.toReal_pos hB0.ne' hBtop
  have hd0 : d ≠ 0 := by omega
  have hdR : (1 : ℝ) / (d : ℝ) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.2 hd0)
  have hN1nn : 0 ≤ N1 := by
    rw [← hN1]
    exact integral_nonneg fun x => abs_nonneg _
  rcases hN1nn.eq_or_lt with h0 | hN1pos
  · have hr : (2 * Real.pi) ^ d / (4 * (N1 ^ 2 / N2) * volume.real B) = 0 := by
      rw [← h0]
      simp
    have hmin : min (2 : ℝ) 0 = 0 := min_eq_right zero_le_two
    rw [hr, Real.zero_rpow hdR, hmin, mul_zero]
    exact integral_nonneg fun p => mul_nonneg (sq_nonneg _) (phi_cont_nonneg _ _)
  · have hr : 0 < (2 * Real.pi) ^ d / (4 * (N1 ^ 2 / N2) * volume.real B) := by positivity
    have ht0 : 0 < min 2 (((2 * Real.pi) ^ d / (4 * (N1 ^ 2 / N2) * volume.real B)) ^
        ((1 : ℝ) / (d : ℝ))) := lt_min zero_lt_two (Real.rpow_pos_of_pos hr _)
    refine prop_core hd hBm hB0 hBtop hs1 hs2 hN1 hN2 ht0 (min_le_left _ _) ?_
    have h1 : (min 2 (((2 * Real.pi) ^ d / (4 * (N1 ^ 2 / N2) * volume.real B)) ^
        ((1 : ℝ) / (d : ℝ)))) ^ d ≤
          (2 * Real.pi) ^ d / (4 * (N1 ^ 2 / N2) * volume.real B) := by
      refine (pow_le_pow_left₀ ht0.le (min_le_right _ _) d).trans (le_of_eq ?_)
      rw [one_div, Real.rpow_inv_natCast_pow hr.le hd0]
    have hnn : 0 ≤ 4 * N1 ^ 2 * volume.real B := by positivity
    exact (mul_le_mul_of_nonneg_right h1 hnn).trans
      (le_of_eq (arith_r hN1pos.ne' hN2pos.ne' hM.ne'))

/-- Proposition 3.2 on `ℝ^d`. -/
theorem prop_3_2_cont {d : ℕ} (hd : 1 ≤ d) {B : Set (Rd d)}
    (hBm : MeasurableSet B) (hB0 : 0 < volume B) (hBtop : volume B ≠ ⊤)
    {s : Rd d → ℝ} (hs1 : Integrable s) (hs2 : MemLp s 2 volume)
    (hs_pos : 0 < ∫ x : Rd d, (s x) ^ 2) :
    let norm1 := ∫ x : Rd d, |s x|
    let norm2sq := ∫ x : Rd d, (s x) ^ 2
    let m := norm1 ^ 2 / norm2sq
    let r := (2 * Real.pi) ^ d / (4 * m * volume.real B)
    ((2 * Real.pi) ^ d / 8) * volume.real B * norm2sq *
        min 2 (r ^ ((1 : ℝ) / (d : ℝ))) ≤
      ∫ p : Rd d, ‖hatFn_cont s p‖ ^ 2 * phi_cont B p := by
  intro norm1 norm2sq m r
  exact prop_mid hd hBm hB0 hBtop hs1 hs2 rfl rfl hs_pos

private lemma arith_rpow {X y : ℝ} (hX : 0 < X) :
    X / 8 * ((4 * X)⁻¹) ^ y = X ^ (1 - y) / (8 * (4 : ℝ) ^ y) := by
  have h4 : (0 : ℝ) < 4 := by norm_num
  have hX4 : 0 ≤ 4 * X := by positivity
  rw [Real.inv_rpow hX4, Real.mul_rpow h4.le hX.le, Real.rpow_sub hX, Real.rpow_one]
  have h1 : X ^ y ≠ 0 := (Real.rpow_pos_of_pos hX y).ne'
  have h2 : (4 : ℝ) ^ y ≠ 0 := (Real.rpow_pos_of_pos h4 y).ne'
  field_simp

private lemma arith_X {P a M : ℝ} (hP : P ≠ 0) (ha : a ≠ 0) (hM : M ≠ 0) :
    P / (4 * (a ^ 2 / a) * M) = (4 * (a * M / P))⁻¹ := by
  field_simp

private lemma arith_V {P a M μ : ℝ} (hP : P ≠ 0) :
    P * P * (a * M / P / 8 * μ) = P / 8 * M * a * μ := by
  field_simp

/-- Equation (3.3) on `ℝ^d`: bound without the logarithm. -/
theorem eq_3_3_cont {d : ℕ} (hd : 1 ≤ d) {A B : Set (Rd d)}
    (hAm : MeasurableSet A) (hA0 : 0 < volume A) (hAtop : volume A ≠ ⊤)
    (hBm : MeasurableSet B) (hB0 : 0 < volume B) (hBtop : volume B ≠ ⊤) :
    min (X_cont A B / 4)
      ((X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) / (8 * (4 : ℝ) ^ ((1 : ℝ) / (d : ℝ)))) ≤
      V_cont A B := by
  have ha : 0 < volume.real A := ENNReal.toReal_pos hA0.ne' hAtop
  have hM : 0 < volume.real B := ENNReal.toReal_pos hB0.ne' hBtop
  have hP : (0 : ℝ) < (2 * Real.pi) ^ d := by positivity
  have hXdef : X_cont A B = volume.real A * volume.real B / (2 * Real.pi) ^ d := rfl
  have hX : 0 < X_cont A B := by
    rw [hXdef]
    positivity
  have hs1 := integrable_ind hAm hAtop
  have hs2 := memLp_ind hAm hAtop
  have n1 : ∫ x : Rd d, |A.indicator (fun _ => (1 : ℝ)) x| = volume.real A := by
    rw [← int_ind hAm]
    refine int_congr fun x => ?_
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx, abs_one]
    · rw [Set.indicator_of_notMem hx, abs_zero]
  have h1 := prop_mid hd hBm hB0 hBtop hs1 hs2 n1 (int_ind_sq hAm) ha
  have h2 : ∫ h : Rd d, ‖hatInd_cont B h‖ ^ 2 * phi_cont A h =
      ∫ p : Rd d, ‖hatFn_cont (A.indicator fun _ => (1 : ℝ)) p‖ ^ 2 * phi_cont B p := by
    have h3 := (lemma_3_1_s_cont hBm hBtop hs1 hs2).2.2
    have h4 : ∫ h : Rd d, ‖hatInd_cont B h‖ ^ 2 * (∫ x : Rd d,
        (A.indicator (fun _ => (1 : ℝ)) x - A.indicator (fun _ => (1 : ℝ)) (x - h)) ^ 2) =
          2 * ∫ h : Rd d, ‖hatInd_cont B h‖ ^ 2 * phi_cont A h := by
      rw [← integral_const_mul]
      refine int_congr fun h => ?_
      rw [ind_sub_sq hAm hAtop h]
      ring
    rw [h4] at h3
    linarith
  have h5 := (lemma_3_1_V_cont hAm hAtop hBm hBtop).2
  have hPP : (2 * Real.pi) ^ (2 * d) = (2 * Real.pi) ^ d * (2 * Real.pi) ^ d := by
    rw [two_mul d, pow_add]
  rw [← h2, ← h5, hPP, arith_X hP.ne' ha.ne' hM.ne', ← hXdef, ← arith_V hP.ne', ← hXdef] at h1
  have h6 := le_of_mul_le_mul_left h1 (mul_pos hP hP)
  have h7 : X_cont A B / 8 * min 2 (((4 * X_cont A B)⁻¹) ^ ((1 : ℝ) / (d : ℝ))) =
      min (X_cont A B / 4)
        ((X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) / (8 * (4 : ℝ) ^ ((1 : ℝ) / (d : ℝ)))) := by
    have e8 : X_cont A B / 8 * 2 = X_cont A B / 4 := by ring
    rw [mul_min_of_nonneg _ _ (by positivity), arith_rpow hX, e8]
  rw [← h7]
  exact h6

end FreeFermionEntanglement.Proofs.ContinuumFourier
