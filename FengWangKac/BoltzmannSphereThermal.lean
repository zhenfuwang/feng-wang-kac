import FengWangKac.BoltzmannSphereMoments
import FengWangKac.BoltzmannLongThermal

/-! # Positive thermal variance for measurable Gaussian densities -/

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
variable {x y z x' y' z' U B' N P Y₀ η δ₀ μ₀ ξ ρ θ₀ h₀ k₀ : ℝ}
variable {u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ : ℝ} {e : Event} {h : Velocity → ℝ}
variable {zv : Velocity} {seq : ℕ → Velocity → ℝ}
open Metric
variable {U₀ : Orthogonal} {T₀ T₁ T₂ : Velocity → Velocity} {w' v' z'v : Velocity}
variable {κ : Velocity → ℝ} {φ : ℕ → ℕ} {μ' : Measure Pair}
variable {scale : ℕ → ℝ} {seq' : ℕ → Velocity → ℝ}

theorem density_totals (hf : TwoGaussians f c C a A) (hp : PositiveDensity f) :
    Packets.Totals f 1 (bulk f) (LongTime.kinetic f) :=
  ⟨hp.integrable,energy_int hp hf,hp.mass,rfl,rfl⟩

theorem density_heat_pos (hf : TwoGaussians f c C a A) (hp : PositiveDensity f) : 0 < heat f := by
  let w := bulk f
  let G := fun v : Velocity => ‖v-w‖^2 * f v
  have he : G = fun v => (‖v‖^2*f v - 2*(⟪v,w⟫_ℝ*f v)) + f v*‖w‖^2 := by
    funext v
    unfold G
    rw [norm_sub_sq_real]
    ring
  have h₁ := energy_int hp hf
  have h₂ := (momentum_int hp hf w).const_mul 2
  have h₃ := hp.integrable.mul_const (‖w‖^2)
  have hi : Integrable G := by
    rw [he]
    exact (h₁.sub h₂).add h₃
  obtain ⟨v,hv⟩ := exists_ne w
  have hG : 0 < ∫ z, G z := by
    refine (integral_pos_iff_support_of_nonneg
      (fun z => show 0 ≤ G z from mul_nonneg (sq_nonneg _) (hp.pos z).le) hi).mpr ?_
    have ho : IsOpen {z : Velocity | z ≠ w} := isOpen_compl_singleton
    refine (ho.measure_pos volume ⟨v,hv⟩).trans_le (measure_mono fun z hz => ?_)
    exact mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)))
      (hp.pos z).ne'
  rw [he,integral_add (h₁.sub' h₂) h₃,integral_sub h₁ h₂,integral_const_mul,
    totals_project (density_totals hf hp) w,integral_mul_const,hp.mass] at hG
  unfold w at hG
  rw [real_inner_self_eq_norm_sq] at hG
  unfold heat LongTime.kinetic
  linarith

theorem matching_eq (hf : TwoGaussians f c C a A) (hp : PositiveDensity f) :
    SameMoments f (equilibriumDensity f) := by
  have ht := Packets.thermal_totals (density_heat_pos hf hp) (bulk f)
  refine ⟨hp.mass.trans ht.mass.symm,fun w =>
    (totals_project (density_totals hf hp) w).trans (totals_project ht w).symm,?_⟩
  rw [equilibriumDensity,ht.energy]
  unfold heat LongTime.kinetic
  ring

end HardRelaxation

end FengWangKac.Boltzmann
