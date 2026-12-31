import FengWangKac.BoltzmannEntropySupportWitness

/-! # The logarithmic depth of the initial datum and its bounded probes -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace EntropySupport
open MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type} {Ω : Type} [MeasurableSpace Ω]
variable {K L M T R C D ε η δ r s t u : ℝ} {y z v w : E}


open Transport Continuation Continuation.Viscosity Continuation.Viscosity.Comparison
open Fisher KacFisherPropagation ParticleFI ParticleFI.Marginal Sums
open Appendix Appendix.ClassicalUpgrade

variable {k n : ℕ} {γ I J a c Λ l ν₀ : ℝ} {b : Angular} {β : ℝ → ℝ}
variable {f g h ψ : Velocity → ℝ} {p : Pair}
variable {U : ∀ k, ℝ → Configuration k → ℝ}
variable {Z : ∀ n, ℝ → State n} {φ : ℕ → ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {S : Scheme b γ f} {B : Mixture b γ f I U}

variable {a₀ : Control} {p₀ : Observable}
variable {P : Fin k → Observable} {c₀ : Fin k → ℝ}

variable {A₁ : ∀ k, Configuration k → ℝ}
variable {μ₁ : DeFinetti A₁ I}

variable {a₁ : ℝ → Control} {P₁ : ℕ → Observable}
variable {a₂ : ℕ → ℝ → Control} {W₀ : Dynamics b γ}

variable {μ : Measure Ω} {A₂ : ℕ → Ω → ℝ}
open TopologicalSpace Metric

variable {A : ℕ → Control}
variable {a₃ : ℝ → Control}

variable {a₄ : ℝ → Velocity → ℝ} {J₀ : ℝ → ℝ}

variable {H₀ : Realization b γ f P₁ T u K L a₂ a₄ J₀} {W : Dynamics b γ}

variable {σ : ℕ → ℕ} {p₁ : Observable}
variable {g₁ g₂ : ℝ → Velocity → ℝ} {v₀ w₀ x₀ : Velocity}
variable {R₀ I₀ M₀ L₀ D₀ K₀ c₁ A₀ Q r₀ s₀ : ℝ}
open Fisher.Temporal JointEntropyPair Sharp LongTime
variable {H₁ F G A B₁ ρ d αθ ζ c₀ : ℝ} {e₀ : Event} {e : Direction}
variable {v₁ v₂ w₁ w₂ x₁ y₁ : Velocity}
variable {x₂ y₂ z₂ : State n} {V : Configuration n} {D₁ : Set (Configuration n)}
variable {F₂ G₂ H₂ : Configuration n → ℝ} {E₀ : Set Velocity}
variable {ℓ : ℝ} {ξ : Velocity → ℝ}

def depth (C : ℝ) (f : Velocity → ℝ) (v : Velocity) := log C - logDensity f v

theorem depth_lower (hf : Appendix.Datum f C a L) (v : Velocity) :
    a*‖v‖^2 ≤ depth C f v := by
  have h := log_le_log (hf.density.pos v) (hf.upper v)
  rw [bell,log_mul hf.amplitude.ne' (exp_pos _).ne',log_exp] at h
  unfold depth logDensity
  linarith only [h]

theorem depth_nn (hf : Appendix.Datum f C a L) (v : Velocity) : 0 ≤ depth C f v :=
  (mul_nonneg hf.decay.le (sq_nonneg _)).trans (depth_lower hf v)

theorem depth_change (hf : Appendix.Datum f C a L) (hR : 1 ≤ R)
    (hv : v₀ ∈ energyBall R) (hw : w₀ ∈ energyBall R) :
    |depth C f v₀ - depth C f w₀| ≤ L * √R * ‖v₀-w₀‖ := by
  rw [depth,depth,sub_sub_sub_cancel_left,abs_sub_comm]
  exact hf.control.increment hR hv hw

theorem depth_le (hf : Appendix.Datum f C a L) (v : Velocity) :
    depth C f v ≤ depth C f 0 + L * linearEnergy v := by
  have hR := linearEnergy_one v
  have hh := depth_change hf hR (show v ∈ energyBall (linearEnergy v) from (le_refl (linearEnergy v)))
    (show (0:Velocity) ∈ energyBall (linearEnergy v) by
      change linearEnergy 0 ≤ _
      simp [linearEnergy])
  rw [sub_zero] at hh
  have hr : ‖v‖ ≤ √(linearEnergy v) := Real.le_sqrt_of_sq_le
    (le_add_of_nonneg_left zero_le_one)
  have he := hh.trans (mul_le_mul_of_nonneg_left hr
    (mul_nonneg hf.nonneg (Real.sqrt_nonneg _)))
  rw [mul_assoc,Real.mul_self_sqrt (zero_le_one.trans hR)] at he
  linarith only [(le_abs_self _).trans he]

set_option maxHeartbeats 600000 in
theorem depth_lipschitz (hf : Appendix.Datum f C a L) (hd : 0 < δ) (v w : Velocity) :
    |soften δ (depth C f v) - soften δ (depth C f w)| ≤
      L * (1+(δ*a)⁻¹)*‖v-w‖ := by
  have hv := depth_nn hf v
  have hw := depth_nn hf w
  have ha := hf.decay
  have hL := hf.nonneg
  have hp : 0 < (1+δ*depth C f v)*(1+δ*depth C f w) := by positivity
  rw [soften_sub hd hv hw,abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_right_comm _ ‖v-w‖]
  have hh := depth_change hf (pairSize_one (v,w)) (v₀ := v) (w₀ := w)
    (pairSize_left (v,w)) (pairSize_right (v,w))
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [mul_assoc L (1+(δ*a)⁻¹)]
  refine mul_le_mul_of_nonneg_left ?_ hL
  have he : 1+δ*a*energy (v,w) ≤ (1+δ*depth C f v)*(1+δ*depth C f w) := by
    change 1 + δ*a*(‖v‖^2+‖w‖^2) ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left (depth_lower hf v) hd.le,
      mul_le_mul_of_nonneg_left (depth_lower hf w) hd.le,
      show 0 ≤ δ^2*depth C f v*depth C f w by positivity]
  have hs : √(pairSize (v,w)) ≤ pairSize (v,w) :=
    Real.sqrt_le_iff.mpr ⟨(pairSize_pos _).le,by nlinarith only [pairSize_one (v,w)]⟩
  refine hs.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity))
  rw [add_mul,one_mul,mul_add (δ*a)⁻¹,inv_mul_cancel_left₀ (mul_pos hd ha).ne']
  unfold pairSize
  linarith only [mul_nonneg (mul_pos hd ha).le (energy_nonneg (v,w)),inv_pos.mpr (mul_pos hd ha)]

end EntropySupport
end FengWangKac.Boltzmann
