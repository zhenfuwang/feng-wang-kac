import FengWangKac.BoltzmannSpatialScales

/-! # Strictly lower orders for the three errors -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Spatial
open LocalMass LocalMass.Interior LocalMass.Interior.Bootstrap
open LocalMass.Interior.Bootstrap.Flow
open Appendix.ClassicalUpgrade hiding sample
open EndpointStrip
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y : ℝ}
variable {j k : ℕ} {H N Z G E P Q p q θ ξ α₀ β₀ δ₀ : ℝ}
variable {h y z x₁ v₁ w₁ : Velocity} {J J' : Spin} {ψ χ : Velocity → ℝ}
variable {F : Spin × Velocity → ℝ} {U : Velocity → ℝ} {A₀ : Spin → ℝ}
variable {e e' σ : Direction} {L₀ V W : Frame} {H₀ : Velocity → ℝ}

theorem raise_power {F : ℝ → ℝ} (hf : Power F a) (hp : 0 ≤ F 1) (δ : ℝ) :
    Power (fun r => (F r)^δ) (a*δ) := by
  obtain ⟨C,hC⟩ := hf
  rw [hC _ zero_lt_one,Real.one_rpow,mul_one] at hp
  refine ⟨C^δ,fun r hr => ?_⟩
  dsimp only
  rw [hC _ hr,Real.mul_rpow hp (by positivity),Real.rpow_mul hr.le]

namespace Scales
variable (Δ : Scales γ ν₀ α)

def pace := (1-Δ.k)*ν₀-3*Δ.η
def level (δ r : ℝ) := r^(3+δ+Δ.η)
def pull (c l r : ℝ) := force c l ν₀/2 * r^(-Δ.pace)

theorem return_low (hd : δ ≤ α) (M : ℝ) :
    LowerOrder (fun r => spread M δ (r^(-Δ.η)) (r^(-Δ.k)) r) (3+δ+Δ.η) := by
  have hy := (Power.const 12).mul (Power.base (-Δ.η))
  have hx := (((Power.const 13).mul (Power.base (-Δ.η))).mul (Power.base (-Δ.k))).mul Power.linear
  have hi := raise_power hx (by positivity) δ
  refine (((Power.const (π*4/3)).mul (hy.pow 3)).mul
    (((Power.const 72).div (Power.base (-Δ.k))).mul
    (((Power.const (π*4/3)).mul (Power.linear.pow 3)).mul ((Power.const M).mul hi)))).small ?_
  norm_num
  linarith only [Δ.profile,mul_le_mul_of_nonneg_left hd Δ.gain.le,
    mul_le_mul_of_nonneg_left hd Δ.slide.1.le]

theorem cost_low (hd : δ ≤ α) (b : Angular) (M : ℝ) :
    LowerOrder (fun r => chargeCost b γ M δ Δ.q (r^Δ.a) r) (3+δ+Δ.η-Δ.pace) := by
  have hs := (Power.const (2*M)).mul ((Power.const (π*4/3)).mul
    (((Power.const 2).mul Power.linear).pow 3))
  have hh := ((Power.const (6*M*Morrey.price γ)).mul
    (Power.base (δ-Δ.q))).mul (Power.nested Δ.a (3+γ+Δ.q))
  have hj := (Power.const (36*M*factor γ)).mul (Power.nested Δ.a γ)
  have he := Power.const (fractional b Δ.q)
  simp only [chargeCost,discounted,size,add_mul]
  refine (((hs.mul hh).mul he).small ?_).add
    ((((hs.mul hj).mul (Power.base (δ*(1-Δ.q)))).mul he).small ?_)
  · norm_num [pace]
    linarith only [Δ.near]
  norm_num [pace]
  have hq := Δ.target.1.trans_le (Δ.target.2.trans Δ.order.1.le)
  linarith only [mul_le_mul_of_nonneg_right hd hq.le,Δ.far]

theorem damping_eq (hr : 0 < r) (c l : ℝ) :
    2*Δ.pull c l r = damping c l ν₀ (r^(-Δ.η)) (r^(-Δ.k)) r := by
  have hh : r^(-Δ.k)*r = r^(1-Δ.k) := by
    rw [mul_comm,Real.rpow_sub hr,Real.rpow_one,Real.rpow_neg hr.le,div_eq_mul_inv]
  rw [pull,damping,hh,← Real.rpow_mul hr.le,← Real.rpow_mul_natCast hr.le,
    div_eq_mul_inv _ (r^(-Δ.η*(↑(3:ℕ):ℝ))),← Real.rpow_neg hr.le]
  rw [mul_assoc (force c l ν₀),← Real.rpow_add hr]
  rw [show -Δ.pace = -(-Δ.η*(↑(3:ℕ):ℝ))+(1-Δ.k)*(-ν₀) by unfold pace; norm_num; ring]
  ring

end Scales

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
