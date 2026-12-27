import FengWangKac.BoltzmannEntropyTail

/-! # Recovering the full relative entropy from the low-energy particle law -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B : ℝ → ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {X Y : ℝ → State n} {C' a' : ℝ}
local notation "Eₙ" => FengWangKac.energy

theorem partial_entropy {H : Configuration n → ℝ} {p : ℝ}
    (hF : EntropyPair F G) (hH : EntropyPair H G) (hs : MeasurableSet S)
    (hp : 0 < p) (hp' : p ≤ 1)
    (he : S.indicator F =ᵐ[volume] fun V => p * H V) :
    (∫ V in S, entropyDensity F G V) ≤ ∫ V, entropyDensity H G V := by
  have hu : S.indicator (entropyDensity F G) ≤ᵐ[volume] fun V => p * entropyDensity H G V := by
    filter_upwards [he,hH.nonneg,hF.pos] with V hv hx hy
    rw [entropyDensity,← mul_assoc]
    by_cases hV : V ∈ S
    · rw [indicator_of_mem hV] at hv ⊢
      rw [entropyDensity,hv]
      rcases hx.eq_or_lt with hz|hz
      · simp [← hz]
      have hh := mul_pos hp hz
      exact mul_le_mul_of_nonneg_left (log_le_log (div_pos hh hy)
        (div_le_div_of_nonneg_right (mul_le_of_le_one_left hx hp') hy.le)) hh.le
    rw [indicator_of_notMem hV] at hv ⊢
    rw [← hv,zero_mul]
  have ht : 0 ≤ ∫ V, entropyDensity H G V := by
    rw [← integral_cost hH]
    apply integral_nonneg_of_ae
    filter_upwards [hH.nonneg,hH.pos] with V hx hy using ell_nonneg hx hy
  rw [← integral_indicator hs]
  refine (integral_mono_ae (hF.integrable.indicator hs) (hH.integrable.const_mul p) hu).trans ?_
  rw [integral_const_mul]
  exact mul_le_of_le_one_left ht hp'

theorem ParticleLaw.sector_comparison {g : Velocity → ℝ} {H : Configuration n → ℝ} {p : ℝ}
    (hF : ParticleLaw g C a F) (hf : PositiveDensity f) (h : TwoGaussians f c C a A)
    (hH : EntropyPair H (tensorDensity f)) (hn : 2 ≤ n) (hp : 0 < p) (hp' : p ≤ 1)
    (he : (lowEnergy (tailLevel C a) n).indicator F =ᵐ[volume] fun V => p * H V) :
    normalizedEntropy F (tensorDensity f) ≤ normalizedEntropy H (tensorDensity f) +
      tailError c C a A * exp (-2 * (n:ℝ)) := by
  have hi := hF.entropy_pair hf h
  have hs := (lowEnergy_sector (tailLevel C a) n).measurable
  have h₁ := partial_entropy hi hH hs hp hp' he
  have h₂ := hF.tail hf h
  have ht : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  rw [normalizedEntropy,normalizedEntropy,← integral_add_compl hs hi.integrable,mul_add]
  apply add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
  exact (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans
    (mul_le_of_le_one_left (mul_pos h.tailError_pos (exp_pos _)).le (inv_le_one_of_one_le₀ ht))

end FengWangKac.Boltzmann
