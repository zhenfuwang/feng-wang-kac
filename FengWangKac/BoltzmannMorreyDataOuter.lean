import FengWangKac.BoltzmannMorreyDataPropagate
import FengWangKac.BoltzmannElasticFloorThermal

/-! # Estimates above and below the chosen starting radius -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
open LocalMass.Interior
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}

variable {π₁ : Powers κ ν₀ j}
namespace MorreyData
open Frozen.Portion
open Relaxation
variable {N₀ N₁ X₂ C₂ M₀ M₁ B₁ a₁ c₁ L₁ H₁ T₁ U₁ V₁ Z₀ : ℝ} {u₀ : ℝ → Velocity → ℝ} {k k₁ k₂ : ℕ}

def baseCost (τ : ℝ) := π*4/3*thermalScale τ + 1

theorem base_one (hτ : 0 < τ) : 1 ≤ baseCost τ :=
  le_add_of_nonneg_left (by have := thermalScale_pos hτ; positivity)

theorem outer_growth (hf : Density f) (hτ : 0 < τ) (ha : 0 < a)
    (hd : velocityL1 f (thermal τ w) ≤ a^(3:ℝ)) :
    Growth f a (baseCost τ) 3 := by
  intro r hr hra _
  refine peak_le fun x => (sample_ball hf hr x).trans ?_
  let E := closedBall x r
  have h₁ : IntegrableOn (fun _ => thermalScale τ) E :=
    integrableOn_const measure_closedBall_lt_top.ne
  have h₂ := (hf.integrable.sub' (thermal_density hτ w).integrable).abs
  have h₃ : (∫ v in E, f v) ≤ ∫ v in E, thermalScale τ + |f v - thermal τ w v| := by
    refine integral_mono hf.integrable.integrableOn (h₁.add h₂.integrableOn) fun v => ?_
    have hb : thermal τ w v ≤ thermalScale τ :=
      bell_cap (thermalScale_pos hτ).le (by positivity : 0 ≤ 1/(2*τ)) (v-w)
    change f v ≤ thermalScale τ + |f v-thermal τ w v|
    linarith only [hb,le_abs_self (f v-thermal τ w v)]
  refine h₃.trans ?_
  rw [integral_add h₁ h₂.integrableOn,setIntegral_const,smul_eq_mul,baseCost,add_mul,one_mul]
  apply add_le_add
  · unfold E
    rw [volume_velocity_ball _ hr.le,Real.rpow_ofNat]
    exact le_of_eq (by ring)
  exact (setIntegral_le_integral h₂ (ae_of_all _ fun _ => abs_nonneg _)).trans
    (hd.trans (Real.rpow_le_rpow ha.le hra (by norm_num)))

theorem quadratic (ha : a ∈ Ioc (0:ℝ) 1) (hκ : 2 ≤ κ) (hj : κ < j)
    (hB : 1 ≤ B) (ho : Growth f a B 3)
    (hh : ∀ ρ ∈ Ioc (0:ℝ) 1, Scale f a κ j ρ) : Growth f 0 B 2 := by
  intro r hr _ hu
  rcases le_total a r with h|h
  · exact (ho _ hr h hu).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hr hu (by norm_num)) (zero_le_one.trans hB))
  have hρ : r/a ∈ Ioc (0:ℝ) 1 := ⟨div_pos hr ha.1,(div_le_one ha.1).mpr h⟩
  have hp := hh (r/a) hρ
  rw [Scale,mul_div_cancel₀ _ ha.1.ne'] at hp
  refine hp.trans (le_trans ?_ (le_mul_of_one_le_left (Real.rpow_nonneg hr.le _) hB))
  conv_rhs => rw [← mul_div_cancel₀ r ha.1.ne',Real.mul_rpow ha.1.le hρ.1.le]
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_ge ha.1 ha.2 hκ)
    (Real.rpow_le_rpow_of_exponent_ge hρ.1 hρ.2 (hκ.trans hj.le))
    (Real.rpow_nonneg hρ.1.le _) (Real.rpow_nonneg ha.1.le _)

end MorreyData
end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
