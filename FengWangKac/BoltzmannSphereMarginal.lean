import FengWangKac.BoltzmannSpherePower
import FengWangKac.NormalizedMarginal

/-! # Finite-time and uniform consequences for every hard-sphere marginal -/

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
variable {g : Velocity → ℝ} {d m l r δ q : ℝ}
variable {E c₀ C₀ a₀ A₀ c₁ A₁ : ℝ}

theorem marginal_from_entropy {j : ℕ} (hf : GaussianBoundsAE u c C a A) (ht : 0 ≤ t)
    (he : ExchangeableDensity F) (h : EntropyPair F (tensorDensity (u t)))
    (hj : 0 < j) (hjn : j ≤ n) :
    let G := marginalDensity hjn F
    normalizedEntropy G (tensorDensity (u t)) ≤ normalizedEntropy F (tensorDensity (u t)) ∧
      (∫ V, |G V - tensorDensity (u t) V|) ≤ √(2*j*normalizedEntropy F (tensorDensity (u t))) := by
  intro G
  have hp := (hf.curve ht).density t (right_mem_Icc.mpr ht)
  have hh := hf.eq_ae ht
  have hF := tensor_pair_congr h hh
  rw [tensor_entropy_congr F hh,tensor_entropy_congr G hh]
  refine ⟨he.normalized_marginal hF hp hj hjn,le_trans (le_of_eq ?_) (he.sharp_pinsker hF hp hj hjn)⟩
  exact integral_congr_ae ((tensor_ae hh j).mono fun V hv => by simp only [G,hv])

theorem SphereRates.marginal {j : ℕ} (hr : SphereRates s K M r X u)
    (hX : LocalSolution (full hardSphere 1) (u 0) C a X)
    (hf : GaussianBoundsAE u c C a A) (ht : 0 ≤ t)
    (hj : 0 < j) (hjn : j ≤ n) :
    let G := marginalDensity hjn (X t)
    let V := ∫ v, |G v - tensorDensity (u t) v|
    normalizedEntropy G (tensorDensity (u t)) ≤ normalizedEntropy (X t) (tensorDensity (u t)) ∧
      V ≤ √(2*j*(K * (n:ℝ)^(-kappa s) * exp (K*t*√(log n)))) ∧
      V ≤ √(2*j*(M * exp (-r*√(log n)))) := by
  obtain ⟨he,hv⟩ := marginal_from_entropy hf ht (hX.law t ht).symmetric (hr.entropy t ht) hj hjn
  exact ⟨he,hv.trans (sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hr.finite t ht) (by positivity))),
    hv.trans (sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hr.pointwise t ht) (by positivity)))⟩

end FengWangKac.Boltzmann
