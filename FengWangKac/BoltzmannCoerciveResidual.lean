import FengWangKac.BoltzmannCoerciveSmoothing

/-! # A pointwise estimate of the reconstruction error by the pair majorant -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HardRelaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x y z x' y' z' U B' N P Q Y₀ η δ₀ μ₀ ξ ρ θ₀ h₀ k₀ : ℝ}
variable {u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ : ℝ} {e : Event} {h : Velocity → ℝ}
variable {zv : Velocity} {seq : ℕ → Velocity → ℝ}
open Metric
variable {U₀ : Orthogonal} {T₀ T₁ T₂ : Velocity → Velocity} {w' v' z'v : Velocity}
variable {κ : Velocity → ℝ} {φ : ℕ → ℕ} {μ' : Measure Pair}

def residual (h : Velocity → ℝ) (v : Velocity) := h v - reconstruct h v

theorem Trial.residual_mean (d : Trial c C a A g f r) (v : Velocity) :
    let h := signal r f g
    Integrable (fun z => tent z * (h v - five h (v,z))) ∧
    (∫ z, tent z * (h v - five h (v,z))) = mass * residual h v := by
  intro h
  obtain ⟨hi,he⟩ := d.five_mean v
  have ht := tent_int.mul_const (h v)
  simp_rw [mul_sub (tent _) (h v)]
  refine ⟨ht.sub hi,?_⟩
  rw [integral_sub ht hi,he,integral_mul_const]
  change mass * h v - fiveMean h v = mass * (h v - mass⁻¹ * fiveMean h v)
  rw [mul_sub,mul_inv_cancel_left₀ mass_pos.ne']

theorem Trial.residual_bound (d : Trial c C a A g f r) (hR : 1 ≤ R)
    (hv : ‖v‖ ≤ R) {U : Pair → ℝ} (hi : Integrable (fun z => U (v,z))) (hn : ∀ p, 0 ≤ U p)
    (hb : ∀ p : Pair, ‖p‖ ≤ R → ‖p.2‖ * (signal r f g p.1 - five (signal r f g) p)^2 ≤ U p) :
    residual (signal r f g) v ^ 2 ≤ mass⁻¹ * ∫ z, U (v,z) := by
  obtain ⟨ht,he⟩ := d.residual_mean v
  have h := average_square hi ht (fun z => by
    rcases le_total 1 ‖z‖ with hz|hz
    · rw [tent_zero hz,zero_mul]
      exact hn _
    exact (mul_le_mul_of_nonneg_right (tent_le z) (sq_nonneg _)).trans
      (hb (v,z) (by rw [Prod.norm_def]; exact max_le hv (hz.trans hR))))
  rw [he,mul_pow,sq mass,mul_assoc] at h
  rw [le_inv_mul_iff₀ mass_pos]
  exact le_of_mul_le_mul_left h mass_pos

end HardRelaxation

end FengWangKac.Boltzmann
