import FengWangKac.EmpiricalVariance
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Equivalence of chaos and empirical convergence

For exchangeable laws, convergence of only the first and second
marginal tensor tests controls the empirical fluctuations. Conversely,
empirical convergence in probability controls the mean deviation of a
single bounded test. Replacing a fresh coordinate by this mean and
inducting on the number of coordinates proves all tensor tests.
-/

noncomputable section
open MeasureTheory Filter Real
open scoped Topology

namespace FengWangKac

variable {F : ∀ n, Configuration n → ℝ} {f : Velocity → ℝ}
  {N k : ℕ} {D : Configuration N → ℝ} {φ : Velocity → ℝ}

namespace Empirical

/-- Induction step for a general tensor, with the repeated-label error explicit. -/
theorem tensor_step (hx : ExchangeableDensity D) (hn : 0 ≤ᵐ[volume] D) (hm : (∫ V, D V) = 1)
    (hk : k+1 ≤ N) {ψ : Fin (k+1) → Velocity → ℝ}
    (hc : ∀ i, Continuous (ψ i)) (hb : ∀ i v, |ψ i v| ≤ 1)
    {a : ℝ} (ha : |a| ≤ 1) :
    |(∫ W, tensorTest ψ W * marginalDensity hk D W) -
      a * (∫ W, tensorTest (fun i : Fin k => ψ i.succ) W *
        marginalDensity (by omega : k ≤ N) D W)| ≤ 2 * k / N +
        (∫ V, |empiricalAverage (ψ 0) V - a| * D V) := by
  have hi := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  let ι := Fin.castLEEmb (by omega : k ≤ N)
  let u := fun i : Fin k => ψ i.succ
  let W (V : Configuration N) := tensorTest u (V ∘ ι)
  have hw : Continuous W := continuous_coordinates (ψ := u) (fun i => hc i.succ) ι
  have hu : ∀ V, |W V| ≤ 1 := fun V => abs_tensorTest_le (φ := u) (fun i => hb i.succ) _
  have h₁ := integrable_test hi hw hu
  have h₂ := integrable_test hi ((continuous_empiricalAverage (hc 0)).mul hw)
    (bounded_product (abs_empiricalAverage_le (hb 0)) hu)
  have hfresh := fresh_label hx hn hm hk ι hc hb
  rw [abs_sub_comm] at hfresh
  rw [← coordinate_test hx hi (by omega : k ≤ N) ι (ψ := u)
    (fun i => hc i.succ) (fun i => hb i.succ)]
  refine (abs_sub_le _ _ _).trans (add_le_add hfresh ?_)
  rw [← integral_const_mul,← integral_sub h₂ (h₁.const_mul a)]
  refine abs_integral_le_integral_abs.trans
    (integral_mono_ae (h₂.sub' (h₁.const_mul a)).abs
      (integrable_deviation hi (hc 0) (hb 0) ha) ?_)
  filter_upwards [hn] with V hv
  change |empiricalAverage (ψ 0) V * W V * D V - a * (W V * D V)| ≤ _
  rw [mul_assoc,← sub_mul,abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ D V from hv)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hv (hu V)) (abs_nonneg _)

theorem deviation_tendsto (hf : PositiveDensity f)
    (hF : ∀ n, 0 < n → (0 ≤ᵐ[volume] F n) ∧ (∫ V, F n V) = 1 ∧ ExchangeableDensity (F n))
    (h : EmpiricalConvergence F f) (hc : Continuous φ) (hb : ∀ v, |φ v| ≤ 1) :
    Tendsto (fun n => ∫ V, |empiricalAverage φ V - (∫ v, φ v * f v)| * F n V)
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hh := h φ hc hb (ε/2) (half_pos hε)
  have ht := (hh.const_mul 2).eventually (gt_mem_nhds
    (show 2 * (0:ℝ) < ε / 2 by linarith))
  filter_upwards [ht,eventually_gt_atTop (0:ℕ)] with n hp hN
  obtain ⟨hn,hm,_⟩ := hF n hN
  have h₀ : 0 ≤ ∫ V, |empiricalAverage φ V - (∫ v, φ v * f v)| * F n V := by
    apply integral_nonneg_of_ae
    filter_upwards [hn] with V hv
    exact mul_nonneg (abs_nonneg _) hv
  rw [Real.dist_eq,sub_zero,abs_of_nonneg h₀]
  exact (deviation_le hn hm hc hb (abs_target_le hf hb) (half_pos hε)).trans_lt
    ((add_lt_add_left hp (ε/2)).trans_eq (by ring))

end Empirical

open Empirical

theorem TensorChaos.empirical (h : TensorChaos F f) (hf : PositiveDensity f)
    (hF : ∀ n, 0 < n → (0 ≤ᵐ[volume] F n) ∧ (∫ V, F n V) = 1 ∧ ExchangeableDensity (F n)) :
    EmpiricalConvergence F f := by
  intro φ hc hb ε hε
  have h₁ := h 1 (by decide) (fun _ => φ) (fun _ => hc) (fun _ => hb)
  have h₂ := h 2 (by decide) (fun _ => φ) (fun _ => hc) (fun _ => hb)
  simp only [integral_tensorTest,Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_one] at h₁ h₂
  let a := ∫ v, φ v * f v
  have herr := (((tendsto_const_div_atTop_nhds_zero_nat 2).add
    (h₂.sub_const (a^2)).abs).add ((h₁.sub_const a).abs.const_mul 2)).div_const (ε^2)
  simp only [a,sub_self,abs_zero,mul_zero,add_zero,zero_div] at herr
  refine squeeze_zero' ?_ ?_ herr
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact probability_nonneg (hF n hn).1 _
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  obtain ⟨hn',hm,hx⟩ := hF n (by omega)
  have hi := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  simp only [marginalObservable,dif_pos hn,dif_pos (show 1 ≤ n by omega)]
  exact (probability_le hn' hi hc hb a hε).trans
    (div_le_div_of_nonneg_right (variance_le hx hn' hm hn hc hb (abs_target_le hf hb))
      (sq_nonneg _))

theorem EmpiricalConvergence.chaos (h : EmpiricalConvergence F f) (hf : PositiveDensity f)
    (hF : ∀ n, 0 < n → (0 ≤ᵐ[volume] F n) ∧ (∫ V, F n V) = 1 ∧ ExchangeableDensity (F n)) :
    TensorChaos F f := by
  have ht : ∀ k : ℕ, ∀ ψ : Fin k → Velocity → ℝ, (∀ i, Continuous (ψ i)) →
      (∀ i v, |ψ i v| ≤ 1) →
      Tendsto (marginalObservable F (tensorTest ψ)) atTop (𝓝 (∏ i, ∫ v, ψ i v * f v)) := by
    intro k
    induction k with
    | zero =>
      intro ψ hc hb
      simp only [Finset.univ_eq_empty,Finset.prod_empty]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      obtain ⟨_,hm,hx⟩ := hF n hn
      have hi := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
      rw [marginalObservable,dif_pos (Nat.zero_le n),
        ← coordinate_test hx hi (Nat.zero_le n) (Fin.castLEEmb (Nat.zero_le n)) hc hb]
      simp [tensorTest,hm]
    | succ k ih =>
      intro ψ hc hb
      let u := fun i : Fin k => ψ i.succ
      let a := ∫ v, ψ 0 v * f v
      have hh := ih u (fun i => hc i.succ) (fun i => hb i.succ)
      have hd := deviation_tendsto hf hF h (hc 0) (hb 0)
      have herr := (tendsto_const_div_atTop_nhds_zero_nat (2*k)).add hd
      rw [zero_add] at herr
      have hsmall : Tendsto (fun n => marginalObservable F (tensorTest ψ) n -
          a * marginalObservable F (tensorTest u) n) atTop (𝓝 0) := by
        refine tendsto_iff_norm_sub_tendsto_zero.mpr
          (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ herr)
        filter_upwards [eventually_ge_atTop (k+1)] with n hn
        obtain ⟨hn',hm,hx⟩ := hF n (by omega)
        simp only [sub_zero,Real.norm_eq_abs,marginalObservable,dif_pos hn,
          dif_pos (show k ≤ n by omega)]
        exact tensor_step hx hn' hm hn hc hb (abs_target_le hf (hb 0))
      rw [Fin.prod_univ_succ]
      simpa only [sub_add_cancel,zero_add] using hsmall.add (hh.const_mul a)
  intro k _ ψ hc hb
  rw [integral_tensorTest]
  exact ht k ψ hc hb

/-- Exchangeable chaos is equivalent to convergence of the empirical
measure in probability, tested against bounded continuous functions. -/
theorem tensorChaos_iff_empirical (hf : PositiveDensity f)
    (hF : ∀ n, 0 < n → (∀ᵐ V ∂volume, 0 ≤ F n V) ∧
      (∫ V, F n V) = 1 ∧ ExchangeableDensity (F n)) :
    TensorChaos F f ↔ EmpiricalConvergence F f :=
  ⟨fun h => h.empirical hf hF, fun h => h.chaos hf hF⟩

end FengWangKac
