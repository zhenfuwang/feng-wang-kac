import FengWangKac.BoltzmannCoerciveResidual

/-! # Quadratic approximation of the normalized log by a locally Lipschitz function -/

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

def squareOn (R : ℝ) (h : Velocity → ℝ) :=
  (ball (0:Velocity) R).indicator (fun v => (h v)^2)

theorem squareOn_nonneg (R : ℝ) (h : Velocity → ℝ) (v) : 0 ≤ squareOn R h v :=
  indicator_nonneg (fun _ _ => sq_nonneg _) _

theorem approximation (hc : 0 < c) (hA : 0 < A) (hR : 1 ≤ R) :
    ∃ B > (0:ℝ), ∀ {C a r : ℝ} {f g : Velocity → ℝ}, Trial c C a A g f r →
      Expected volume (squareOn R (residual (signal r f g))) (B * (r^2 * production f)) := by
  obtain ⟨K,hK,hk⟩ := five_local hc hA hR
  refine ⟨mass⁻¹*K,mul_pos (inv_pos.mpr mass_pos) hK,?_⟩
  intro C a r f g d
  obtain ⟨U,hu,hn,hb⟩ := hk d
  have hi : Integrable U ((volume : Measure Velocity).prod volume) := hu.integrable
  have h₀ : Expected volume (fun v => ∫ z, U (v,z)) (K * (r^2 * production f)) :=
    ⟨hi.integral_prod_left,(integral_prod _ hi).symm.trans_le hu.le⟩
  rw [mul_assoc]
  refine (h₀.scale (inv_pos.mpr mass_pos).le).mono_ae
    (((d.signal_meas.sub d.continuous.measurable).pow_const 2).indicator measurableSet_ball)
    (ae_of_all _ (squareOn_nonneg _ _)) ?_
  filter_upwards [hi.prod_right_ae] with v hv
  unfold squareOn
  by_cases hx : v ∈ ball (0:Velocity) R
  · rw [indicator_of_mem hx]
    rw [mem_ball,dist_zero_right] at hx
    exact d.residual_bound hR hx.le hv hn hb
  rw [indicator_of_notMem hx]
  exact mul_nonneg (inv_pos.mpr mass_pos).le (integral_nonneg fun _ => hn _)

end HardRelaxation

end FengWangKac.Boltzmann
