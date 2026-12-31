import FengWangKac.BoltzmannTransportCancellation

/-! # Exchange symmetry and convergence of the quadratic collision drift -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Transport
open MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type} {Ω : Type} [MeasurableSpace Ω]
variable {K L M T R C D ε η δ r s t u : ℝ} {y z v w : E}


open Continuation Continuation.Viscosity Continuation.Viscosity.Comparison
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


def pairMotion (f ψ : Velocity → ℝ) (z : Event) :=
  pairChange ψ z * product f f (before z) / 2

theorem pairMotion_eq (f ψ : Velocity → ℝ) :
    pairMotion f ψ = fun z => (Comparison.motion f ψ z + Comparison.motion f ψ (exchange z)) / 2 := by
  funext z
  simp only [pairMotion,pairChange,Comparison.motion,impact,after_exchange,before_exchange,
    product,Prod.fst_swap,Prod.snd_swap]
  ring

theorem Slice.pairMotion_int (h : Slice f M) (W : Dynamics b γ) (p : Observable) :
    Integrable (pairMotion f p.ψ) (full b γ).law := by
  have hi := p.regular.integrable h.density W.soft
    (inverse_rough h.density h.fisher) (sq_nonneg _) W.moment
  rw [pairMotion_eq]
  exact (hi.add ((full b γ).exchange_preserving.integrable_comp_of_integrable hi)).div_const _

theorem flow_pair {W : Rate} (hi : Integrable (Comparison.motion f ψ) W.law) :
    flow W f ψ = ∫ z, pairMotion f ψ z ∂W.law := by
  have he := W.exchange_preserving
  have hi' : Integrable (fun z => Comparison.motion f ψ (exchange z)) W.law :=
    by simpa only [Function.comp_def] using he.integrable_comp_of_integrable hi
  change (∫ z, Comparison.motion f ψ z ∂W.law) = _
  rw [pairMotion_eq,integral_div,integral_add hi hi',he.integral_comp' (Comparison.motion f ψ),
    add_self_div_two]

theorem Slice.flow_eq_pair (h : Slice f M) (W : Dynamics b γ) (p : Observable) :
    flow (full b γ) f p.ψ = ∫ z, pairMotion f p.ψ z ∂(full b γ).law :=
  flow_pair (p.regular.integrable h.density W.soft
    (inverse_rough h.density h.fisher) (sq_nonneg _) W.moment)

theorem energy_pair_bound (hf : Density f) (x : Velocity) (n : ℕ) (z : Event) :
    ‖pairMotion f (energyTest x n).ψ z‖ ≤ 8 * quadraticCost f z := by
  have hp : 0 ≤ product f f (before z) := mul_nonneg (hf.nonneg _) (hf.nonneg _)
  rw [pairMotion,Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg hp,abs_of_pos (zero_lt_two : (0:ℝ) < 2)]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (energyTest_change n x z) hp) zero_le_two).trans_eq ?_
  unfold quadraticCost Comparison.displacement
  ring

theorem energy_pair_limit (f : Velocity → ℝ) (x : Velocity) (z : Event) :
    Tendsto (fun n => pairMotion f (energyTest x n).ψ z) atTop (𝓝 0) := by
  have hl := ((((energyTest_limit x (after z).1).add (energyTest_limit x (after z).2)).sub
    ((energyTest_limit x (before z).1).add (energyTest_limit x (before z).2))).mul_const
    (product f f (before z))).div_const 2
  have he : ‖(after z).1-x‖^2 + ‖(after z).2-x‖^2 =
      ‖(before z).1-x‖^2 + ‖(before z).2-x‖^2 := CapMass.centered_energy _ _ _
  rw [he,sub_self,zero_mul,zero_div] at hl
  exact hl

theorem Slice.energy_flow (h : Slice f M) (W : Dynamics b γ) (x : Velocity) (n : ℕ) :
    ‖flow (full b γ) f (energyTest x n).ψ‖ ≤ 8*((1+M)*ClassicalUpgrade.moment b) := by
  rw [h.flow_eq_pair W]
  have hi := (quadraticCost_bound h.density W.soft
    (inverse_rough h.density h.fisher) (sq_nonneg _) W.moment).scale (by norm_num : (0:ℝ) ≤ 8)
  rw [sq_sqrt h.nonneg] at hi
  exact (norm_integral_le_of_norm_le hi.integrable
    (ae_of_all _ (energy_pair_bound h.density x n))).trans hi.le

theorem Slice.energy_flow_limit (h : Slice f M) (W : Dynamics b γ) (x : Velocity) :
    Tendsto (fun n => flow (full b γ) f (energyTest x n).ψ) atTop (𝓝 0) := by
  have hi := (quadraticCost_bound h.density W.soft
    (inverse_rough h.density h.fisher) (sq_nonneg _) W.moment).integrable
  simp only [h.flow_eq_pair W]
  have hh := tendsto_integral_of_dominated_convergence (fun z => 8 * quadraticCost f z)
    (fun n => (h.pairMotion_int W (energyTest x n)).aestronglyMeasurable) (hi.const_mul _)
    (fun n => ae_of_all _ (energy_pair_bound h.density x n))
    (ae_of_all _ (energy_pair_limit f x))
  simpa only [integral_zero] using hh

end Transport
end FengWangKac.Boltzmann
