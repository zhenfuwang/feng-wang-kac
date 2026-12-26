import FengWangKac.SharpPowerCurve

/-!
# Comparison of moving and fixed powers

The chain rule along a differentiable power curve and the static
inequality at the corresponding tilt are the two evolution inputs.
The comparison below is uniform in all spatial and energy cutoffs.
No time differentiability at the initial endpoint is needed.
-/

noncomputable section

open Real Set MeasureTheory

namespace FengWangKac.Sharp

/-- Right hand side of the logarithmic power identity. The argument
`d` is the tilted expectation of the log likelihood ratio. -/
def powerRate (p v d j i : ℝ) := (p - 1) * (-p⁻¹ * j + i) + v * d

/-- Log power, tilted log ratio, tilted dissipation and tilted defect,
each evaluated first at time and then at exponent. The chain rule is
stated along a curve to allow exceptional sets to depend on that curve. -/
structure PowerEvolution (C L p₀ T : ℝ) (Ψ D J I : ℝ → ℝ → ℝ) : Prop where
  initial : ∀ p ∈ Icc 1 p₀, Ψ 0 p ≤ 0
  mass : ∀ t ∈ Icc 0 T, Ψ t 1 ≤ 0
  lower : ∀ t ∈ Icc 0 T, ∀ p ∈ Icc 1 p₀, -L ≤ Ψ t p
  support : ∀ t ∈ Icc 0 T, ∀ p ∈ Icc 1 p₀, ∀ q ∈ Icc 1 p₀,
    Ψ t p + (q - p) * D t p ≤ Ψ t q
  evolution : ∀ p v : ℝ → ℝ, (∀ t ∈ Icc 0 T, p t ∈ Ioc 1 p₀) →
    (∀ t ∈ Icc 0 T, HasDerivAt p (v t) t) →
    ContinuousOn v (Icc 0 T) →
    let g := fun t => powerRate (p t) (v t) (D t (p t)) (J t (p t)) (I t (p t))
    IntervalIntegrable g volume 0 T ∧
    IntervalIntegrable (fun t => J t (p t)) volume 0 T ∧
    (∀ t ∈ Icc 0 T, Ψ t (p t) = Ψ 0 (p 0) + ∫ s in (0 : ℝ)..t, g s) ∧
    (∀ᵐ t ∂volume.restrict (Ioc 0 T), 0 ≤ J t (p t) ∧
      I t (p t) ≤ J t (p t) / 4 + C * (p t * D t (p t) - Ψ t (p t) + 1))

variable {C L p₀ T : ℝ} {Ψ D J I : ℝ → ℝ → ℝ}

def powerLogBound (C L T : ℝ) := C * (1 + L) * T

def powerEntropyBound (C L p₀ T : ℝ) :=
  2 * ((powerLogBound C L T + L) / (fixedPower C p₀ T - 1)) + L

theorem powerRate_le {p v d j i ψ : ℝ} (hp : 1 ≤ p) (hu : p ≤ 2)
    (hj : 0 ≤ j) (hi : i ≤ j / 4 + C * (p * d - ψ + 1)) :
    powerRate p v d j i + (p - 1) * (j / 4) ≤
      (p - 1) * (C * (p * d - ψ + 1)) + v * d := by
  have hd : 1 / 2 ≤ p⁻¹ := by
    rw [← one_div p]
    exact one_div_le_one_div_of_le (by linarith) hu
  have h : -p⁻¹ * j + i + j / 4 ≤ C * (p * d - ψ + 1) := by
    linarith only [hi, mul_le_mul_of_nonneg_right hd hj]
  unfold powerRate
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hp)]

theorem movingPower_rate_le {p d j i ψ : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hp : 1 ≤ p) (hu : p ≤ 2) (hj : 0 ≤ j) (hl : -L ≤ ψ)
    (hi : i ≤ j / 4 + C * (p * d - ψ + 1)) :
    powerRate p (-C * p * (p - 1)) d j i ≤ C * (1 + L) := by
  have h := powerRate_le (v := -C * p * (p - 1)) hp hu hj hi
  have h₁ := mul_le_mul_of_nonneg_left (show 1 - ψ ≤ 1 + L by linarith)
    (mul_nonneg (sub_nonneg.mpr hp) hC)
  have h₂ := mul_le_of_le_one_left (show 0 ≤ C * (1 + L) by positivity)
    (show p - 1 ≤ 1 by linarith)
  have h₃ := mul_nonneg (sub_nonneg.mpr hp) (div_nonneg hj (by norm_num : (0:ℝ) ≤ 4))
  refine (le_add_of_nonneg_right h₃).trans (h.trans ?_)
  refine le_trans ?_ (h₁.trans ?_)
  · exact le_of_eq (by ring)
  · exact le_trans (le_of_eq (by ring)) h₂

theorem power_interval_le_constant {g : ℝ → ℝ} {A : ℝ} (hT : 0 ≤ T)
    (hg : IntervalIntegrable g volume 0 T)
    (ha : ∀ᵐ t ∂volume.restrict (Ioc 0 T), g t ≤ A) :
    (∫ s in (0:ℝ)..T, g s) ≤ A * T := by
  have he := setIntegral_mono_ae_restrict hg.1
    (intervalIntegrable_const (μ := volume) (a := 0) (b := T) (c := A) (by finiteness)).1 ha
  rw [← intervalIntegral.integral_of_le hT, ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at he
  exact he

theorem PowerEvolution.moving (h : PowerEvolution C L p₀ T Ψ D J I)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hp : 1 < p₀) (hu : p₀ ≤ 2) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Ψ t (movingPower C p₀ t) ≤ powerLogBound C L T := by
  let p := movingPower C p₀
  let v := fun s => -C * p s * (p s - 1)
  have hmem (s) (hs : s ∈ Icc 0 T) : p s ∈ Ioc 1 p₀ :=
    ⟨one_lt_movingPower hC hp hs.1,movingPower_le hC hp hs.1⟩
  have hd (s) (hs : s ∈ Icc 0 T) : HasDerivAt p (v s) s := movingPower_deriv hC hp hs.1
  have hc : ContinuousOn p (Icc 0 T) := fun s hs => (hd s hs).continuousAt.continuousWithinAt
  obtain ⟨hg,_,he,hb⟩ := h.evolution p v hmem hd
    ((continuousOn_const.mul hc).mul (hc.sub continuousOn_const))
  have h₀ := h.initial (p 0) (Ioc_subset_Icc_self (hmem 0 ⟨le_rfl,ht.1.trans ht.2⟩))
  have hsub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc le_rfl ht.2
  have hi := hg.mono_set (c := 0) (d := t) (by
    rw [uIcc_of_le ht.1,uIcc_of_le (ht.1.trans ht.2)]
    exact Icc_subset_Icc le_rfl ht.2)
  refine (he t ht).trans_le ((add_le_of_nonpos_left h₀).trans ?_)
  refine le_trans (power_interval_le_constant (A := C * (1 + L)) ht.1 hi ?_)
    (mul_le_mul_of_nonneg_left ht.2 (by positivity))
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae_restrict_of_subset hsub hb] with s hs hs'
  have hsT : s ∈ Icc 0 T := Ioc_subset_Icc_self (hsub hs)
  have hm : p s ∈ Icc 1 p₀ := Ioc_subset_Icc_self (hmem s hsT)
  exact movingPower_rate_le hC hL hm.1 (hm.2.trans hu) hs'.1 (h.lower s hsT _ hm) hs'.2

end FengWangKac.Sharp
