import FengWangKac.BoltzmannEntropySupportDepth
import FengWangKac.BoltzmannEntropySupportFactors

/-! # Uniform second-order collision bound for truncated logarithms -/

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

theorem depth_speed (hf : Appendix.Datum f C a L) (p : Pair) :
    |depth C f p.1 - depth C f p.2| ≤ L * √(pairSize p) * speed p :=
  depth_change hf (pairSize_one p) (pairSize_left p) (pairSize_right p)

theorem depth_shift (hf : Appendix.Datum f C a L) (p : Pair) (e : Direction) :
    |depth C f (outgoing p e).1 - depth C f p.1| ≤
      L * √(pairSize p) * ‖shift p e‖ := by
  have hh := depth_change hf (pairSize_one p) (shifted_left p e)
    (show p.1 ∈ energyBall (pairSize p) from pairSize_left p)
  rw [add_sub_cancel_left] at hh
  rw [outgoing_shift]
  exact hh

theorem pair_depth (hf : Appendix.Datum f C a L) (p : Pair) (e : Direction) :
    |pairChange (depth C f) (p,e)| ≤ 3*L*pairSize p*speed p*‖shift p e‖ := by
  have he : pairChange (depth C f) (p,e) = -logIncrement f p e := by
    simp only [pairChange,after,before,outgoing_shift,depth,logIncrement_eq hf.density]
    ring
  rw [he,abs_neg]
  exact hf.slice.log_speed _ _

theorem saturated_pair (hf : Appendix.Datum f C a L) (hd : δ ∈ Ioc (0:ℝ) 1) (z : Event) :
    |pairChange (fun v => soften δ (depth C f v)) z| ≤
      (3*L+2*L^2)*pairSize (before z)*speed (before z)*‖(before z).1-(after z).1‖ := by
  rcases z with ⟨p,e⟩
  have he : ‖p.1-(outgoing p e).1‖ = ‖shift p e‖ := by
    rw [outgoing_shift]
    simp
  simp only [before,after,he]
  have h := depth_speed hf (outgoing p e)
  rw [pairSize_outgoing,speed_outgoing] at h
  have hn := depth_nn hf
  refine (pair_bound hd (hn p.1) (hn p.2) (hn (outgoing p e).1) (hn (outgoing p e).2)).trans ?_
  have hp := add_le_add (pair_depth hf p e)
    (mul_le_mul (depth_shift hf p e) (add_le_add h (depth_speed hf p))
      (add_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_nonneg (mul_nonneg hf.nonneg (Real.sqrt_nonneg _)) (norm_nonneg _)))
  refine hp.trans_eq ?_
  linear_combination 2 * L^2 * speed p * ‖shift p e‖ * Real.sq_sqrt (pairSize_pos p).le

end EntropySupport
end FengWangKac.Boltzmann
