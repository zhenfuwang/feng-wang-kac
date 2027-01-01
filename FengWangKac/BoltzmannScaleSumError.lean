import FengWangKac.BoltzmannScaleSumLocal

/-! # Summable localization error, uniformly over choices of centers -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace ScaleSum
open Appendix.Regularized Fisher Fisher.LocalCap Fisher.Clipped
open Higher (basis norm_basis)
open Fisher.LocalCap.Nested.Endpoint.Polynomial
open LocalMass LocalMass.Interior
open LogPeak
open MassTime (radius_pos radius_one)
local notation "dy" => MassTime.radius

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i k j₀ : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y H N Z G E Q p q θ c₀ A₀ R₀ L₀ j σ : ℝ}
variable {W : ℕ → ℝ} {X₀ : ℕ → Velocity} {Z₀ : ℝ → ℝ}
variable {μ : Measure ℝ} {a₀ a₁ a₂ a₃ a₄ : ℝ}

def rate (K p ν₀ z : ℝ) (i : ℕ) :=
  3*K*dy i^(2*p-2-ν₀) + 3*z*factorAt p ν₀ z i

theorem rate_nn (hK : 0 ≤ K) (hu : 2*p < 3) (hz : 0 ≤ Z) (ν₀ : ℝ) (i : ℕ) :
    0 ≤ rate K p ν₀ Z i := by
  have hr := radius_pos i
  have hh := band_nn hu hz ν₀ i
  unfold rate
  positivity

def remainder (K p ν₀ : ℝ) := 3*K*(1-(2:ℝ)^(-(2*p-2-ν₀)))⁻¹

theorem remainder_nn (hK : 0 ≤ K) (hp : 2+ν₀ < 2*p) : 0 ≤ remainder K p ν₀ :=
  mul_nonneg (by positivity) (inv_nonneg.mpr (sub_nonneg.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)).le))

theorem rate_sum (hn : 0 < ν₀) (hp : 2+ν₀ < 2*p) (hu : 2*p < 3)
    (hK : 0 ≤ K) (hz : 0 ≤ Z) (n : ℕ) :
    ∑ i ∈ Finset.range n, rate K p ν₀ Z i ≤
      remainder K p ν₀ + 3*price p ν₀ * (Z^2*Z^ν₀) := by
  have ha : 0 ≤ (2:ℝ)^(-(2*p-2-ν₀)) := by positivity
  have hb : (2:ℝ)^(-(2*p-2-ν₀)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h₁ := (summable_geometric_of_lt_one ha hb).sum_le_tsum
    (Finset.range n) (fun _ _ => by positivity)
  rw [tsum_geometric_of_lt_one ha hb] at h₁
  simp only [rate,Finset.sum_add_distrib,← Finset.mul_sum,LogPeak.radius_pow]
  refine add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
    ((mul_le_mul_of_nonneg_left (sum_band hn hp hu hz n) (by positivity : 0 ≤ 3*Z)).trans_eq ?_)
  rcases hz.eq_or_lt with he|he
  · rw [← he]; ring
  rw [Real.rpow_add he,Real.rpow_one]
  ring

theorem center (hk : j*3 ≤ k) (hf : ∀ v, 0 ≤ f v) (x v : Velocity) :
    (bracket x ^ j)^3 * trim x f v ≤ 3^k * Relaxation.weight k f v := by
  have hv := bracket_pos v
  have hx := bracket_pos x
  rw [trim,Relaxation.weight]
  by_cases h : v ∈ closedBall x 2
  · rw [indicator_of_mem h,← mul_assoc,← mul_pow,← Real.rpow_mul_natCast hx.le]
    rw [mem_closedBall,dist_eq_norm,norm_sub_rev] at h
    have hb : bracket x ≤ 3*bracket v := by
      linarith only [bracket_le_dist_add x v,bracket_ge_one v,h]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (pow_le_pow_left₀ hx.le hb k)) (hf _)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (bracket_ge_one x) (by push_cast; exact hk)
  rw [indicator_of_notMem h,mul_zero]
  have hd := hf v
  positivity

end ScaleSum
end FengWangKac.Boltzmann.Continuation.Viscosity
