import FengWangKac.BoltzmannCoerciveLimit

/-! # An integrable envelope for the local squared approximation error -/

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
variable {scale : ℕ → ℝ} {seq' : ℕ → Velocity → ℝ}

def localError (R : ℝ) (h g : Velocity → ℝ) := squareOn R (h-g)

theorem localError_meas (hf : Measurable f) (hg : Measurable g) (R : ℝ) :
    Measurable (localError R f g) :=
  ((hf.sub hg).pow_const 2).indicator measurableSet_ball

theorem localError_bound (x y : ℝ) (hx : |x| ≤ K) (hy : |y| ≤ K) :
    (x-y)^2 ≤ (K+K)^2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub x y).trans (add_le_add hx hy)) _

theorem Converges.envelope (d : Converges c C a A g seq scale h) (hR : 1 ≤ R) :
    ∃ U : Velocity → ℝ, Integrable U ∧
      ∀ n, ∀ᵐ v ∂volume, ‖localError R (logs g seq scale n) h v‖ ≤ U v := by
  obtain ⟨K,_,hk⟩ := d.on_balls R hR
  have hl := limit_ball (φ := id) hk d.limit
  obtain ⟨F,hF,hb⟩ := Ito.summable_control (d.residual_integrable hR)
    (fun _ => squareOn_nonneg _ _) (d.residual_summable hR)
  let S := ball (0:Velocity) R
  let W := S.indicator (fun _ => (K+K)^2)
  have hw : Integrable W :=
    (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne)
  refine ⟨_,(hF.add hw).const_mul 2,fun n => ?_⟩
  filter_upwards [hb] with v hv
  rw [localError,Real.norm_of_nonneg (squareOn_nonneg _ _ _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add (hv.2 n) (le_refl (W v))) (by norm_num : (0:ℝ) ≤ 2))
  unfold squareOn W S
  by_cases hx : v ∈ ball (0:Velocity) R
  · rw [indicator_of_mem hx,indicator_of_mem hx,indicator_of_mem hx,Pi.sub_apply,residual]
    rw [mem_ball,dist_zero_right] at hx
    have he := localError_bound _ _ ((hk n).bound v hx.le) (hl.bound v hx.le)
    nlinarith only [he,sq_nonneg (logs g seq scale n v -
      2*reconstruct (logs g seq scale n) v + h v)]
  rw [indicator_of_notMem hx,indicator_of_notMem hx,indicator_of_notMem hx]
  norm_num

end HardRelaxation

end FengWangKac.Boltzmann
