import FengWangKac.BoltzmannHSLwvApproximation
import FengWangKac.BoltzmannHSLwuSequence

/-! # A quadratic weak Fisher inequality for unnormalized conditional densities -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {α β₀ : ℝ} {π₀ : Equiv.Perm (Fin n)}

namespace Marginal
open LongTime KacFisherPropagation

variable {k : ℕ} {ι : Fin k ↪ Fin n} {i₀ j₀ : Fin k} {X₀ Y₀ : Configuration k}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : Configuration n → Velocity}
variable {C₀ A₀ I : ℝ} {f₀ : Velocity → ℝ}

variable {Z : ∀ n, ℝ → State n} {φ ψ : ℕ → ℕ}
variable {U : ∀ k, ℝ → Configuration k → ℝ}

open Continuation.Viscosity Sums

variable {A₁ : ∀ k, Configuration k → ℝ}

variable {f₁ g₁ j₁ d₁ : Velocity → ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {R₁ : Ω → Velocity → ℝ} {S₁ : ℕ → Ω → Velocity → ℝ}
variable {J₁ : Ω → ℝ} {J₂ : ℕ → Ω → ℝ}

/-- Weak Fisher information on one copy of velocity. The cost is homogeneous
of degree one in the (possibly unnormalized) section. -/
def OneCost (f : Velocity → ℝ) (K : ℝ) : Prop :=
  ∀ (Y : Configuration 1 → Velocity), ContDiff ℝ 1 Y → HasCompactSupport Y → ∀ r : ℝ,
    2*r*expect (tensorDensity f) (particleDivergence Y 0) -
      r^2 * expect (tensorDensity f) (fun V => ‖Y V‖^2) ≤ K

theorem OneCost.fisher (h : OneCost f₁ K) (hK : 0 ≤ K) :
    ParticleFisherBound (tensorDensity (N := 1) f₁) (√K) := by
  intro i Y hy hk
  rw [Subsingleton.elim i 0]
  let D := expect (tensorDensity f₁) (particleDivergence Y 0)
  let B := expect (tensorDensity f₁) (fun V => ‖Y V‖^2)
  have hd : discrim B (-2*D) K ≤ 0 :=
    discrim_le_zero fun z => by
      have h : 2*z*D - z^2*B ≤ K := h Y hy hk z
      linarith only [h]
  rw [discrim] at hd
  rw [← sqrt_sq_eq_abs,← sqrt_mul hK]
  exact sqrt_le_sqrt (by change D^2 ≤ K * B; linarith only [hd])

theorem single_expect (f : Velocity → ℝ) (P : Configuration 1 → ℝ) :
    expect (tensorDensity f) P = ∫ v, P (single v) * f v := by
  rw [expect,← single_preserving.integral_comp']
  simp only [single_product]

theorem OneCost.scale (h : OneCost f₁ K) (ha : 0 ≤ a) :
    OneCost (fun v => a * f₁ v) (a * K) := by
  intro Y hy hk r
  have he (P : Configuration 1 → ℝ) : expect (tensorDensity (fun v => a * f₁ v)) P =
      a * expect (tensorDensity f₁) P := by
    rw [single_expect,single_expect,← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun v => mul_left_comm _ _ _)
  rw [he,he]
  linarith only [mul_le_mul_of_nonneg_left (h Y hy hk r) ha]

theorem OneCost.congr (h : OneCost f₁ K) (he : f₁ =ᵐ[volume] g₁) : OneCost g₁ K := by
  intro Y hy hk r
  rw [← expect_congr (tensor_ae he 1),← expect_congr (tensor_ae he 1)]
  exact h Y hy hk r

variable {seq : ℕ → Velocity → ℝ}

theorem single_expect_limit (hi : ∀ m, Integrable (seq m)) (hf : Integrable f₁)
    (ht : Tendsto (fun m => velocityL1 (seq m) f₁) atTop (𝓝 0))
    {P : Configuration 1 → ℝ} (hc : Continuous P) (hk : HasCompactSupport P) :
    Tendsto (fun m => expect (tensorDensity (seq m)) P) atTop
      (𝓝 (expect (tensorDensity f₁) P)) := by
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuous hc
  rw [tendsto_iff_dist_tendsto_zero]
  have hv := ht.const_mul M
  rw [mul_zero] at hv
  refine squeeze_zero (fun _ => dist_nonneg) (fun m => ?_) hv
  rw [Real.dist_eq]
  refine (expect_compare (tensorDensity_integrable (hi m)) (tensorDensity_integrable hf)
    hc.measurable hM).trans_eq ?_
  rw [variation,← single_preserving.integral_comp']
  simp only [single_product,velocityL1]

theorem OneCost.limit (hi : ∀ m, Integrable (seq m)) (hf : Integrable f₁)
    (ht : Tendsto (fun m => velocityL1 (seq m) f₁) atTop (𝓝 0))
    {j : ℕ → ℝ} (hj : ∀ m, OneCost (seq m) (j m))
    (hb : liminf (fun m => ENNReal.ofReal (j m)) atTop ≤ ENNReal.ofReal K) (hK : 0 ≤ K) :
    OneCost f₁ K := by
  intro Y hy hk r
  have h₁ := single_expect_limit hi hf ht (continuous_particleDivergence hy 0) (compact_div_one hk 0)
  have h₂ := single_expect_limit hi hf ht (hy.continuous.norm.pow 2) (compact_sq_norm hk)
  have hl := (ENNReal.continuous_ofReal.tendsto _).comp
    ((h₁.const_mul (2*r)).sub (h₂.const_mul (r^2)))
  refine (ENNReal.ofReal_le_ofReal_iff hK).mp
    (hl.liminf_eq.ge.trans (le_trans (liminf_le_liminf ?_) hb))
  exact Eventually.of_forall fun m => ENNReal.ofReal_le_ofReal (hj m Y hy hk r)

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
