import FengWangKac.BoltzmannSymmetricLoss

/-! # Dissipation controls the generator for every dominated reversible collision rate -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}

theorem Jump.finite_at_equilibrium {Ω : Type*} [MeasurableSpace Ω] {π₁ : Measure Ω}
    {J₀ : Jump π₁} {P₀ G₀ : Ω → ℝ}
    (hw : J₀.Bounded K) (hi : Integrable P₀ π₁) (hp : ∀ᵐ v ∂π₁, 0 < P₀ v)
    (hg : ∀ v, 0 < G₀ v) (he : ∀ z, G₀ (J₀.target z) = G₀ z.1)
    (hc : Integrable (J₀.costFlux P₀ G₀) J₀.law) :
    J₀.FiniteTerms P₀ G₀ := by
  have hz (z) : J₀.excessFlux P₀ G₀ z = 0 := by
    rw [excessFlux,he,div_self (hg _).ne',sub_self,mul_zero]
  refine ⟨(J₀.ae_target hp).mono fun _ h _ => h,?_,hc,by simp only [funext hz,integrable_zero]⟩
  refine (((hw.target hi).sub (hw.source hi)).sub hc).congr ?_
  filter_upwards with z
  have hu := J₀.entropy_algebra P₀ hg z
  rw [hz,sub_zero,likelihood,likelihood,he,mul_div_cancel₀ _ (hg _).ne',
    mul_div_cancel₀ _ (hg _).ne'] at hu
  exact (eq_sub_of_add_eq hu).symm

theorem ProductBarriers.thermal_terms (h : ProductBarriers F c C a A)
    (hf : TwoGaussians f c C a A) (hi : Integrable F)
    (hw : W.pair.Bounded K) (k : Fin n) :
    FiniteProduction W F baseThermal k := by
  refine ⟨fun i j hij => Jump.finite_at_equilibrium (W.bounded_particle hij hw) hi
    (h.positive hf.lower_pos) (tensorDensity_pos baseThermal_density.pos)
    (baseThermal_equilibrium.particle_fixed baseThermal_density W hij) ?_,?_⟩
  · rw [costFlux_loss]
    exact h.event_integrable hf hi.1 hw hij
  simp [projection,excess,baseThermal_equilibrium.ratio baseThermal_density]

theorem ProductBarriers.loss_nonneg (h : ProductBarriers F c C a A)
    (hf : TwoGaussians f c C a A) (hi : Integrable F)
    (hn : 2 ≤ n) (hw : W.pair.Bounded K) : 0 ≤ entropyLoss W F :=
  dissipation_nonneg (h.thermal_terms hf hi hw (label₀ hn)) baseThermal_density
    ((h.positive hf.lower_pos).mono fun _ hv => hv.le) hn

theorem ProductBarriers.subrate_drift (h : ProductBarriers F c C a A)
    (hf : TwoGaussians f c C a A) (hi : Integrable F) (hn : 2 ≤ n)
    (hw : W.pair.Bounded K) (hw' : W'.pair.Bounded D) (hd : ∀ z, W' z ≤ W z)
    (hm : AEStronglyMeasurable Φ volume) (hb : ∀ V, ‖Φ V‖ ≤ B) (s : ℝ) :
    s * ((n:ℝ)⁻¹ * expectation F (master W' Φ)) ≤
      entropyLoss W F + s^2 * expectation F (carreMean W' Φ) := by
  refine (drift_cost hn hw' hi ((h.positive hf.lower_pos).mono fun _ hv => hv.le) hm hb
    baseThermal_equilibrium baseThermal_density (h.thermal_terms hf hi hw' (label₀ hn)) s).trans ?_
  exact add_le_add (h.loss_mono hf hi hn hw hw' hd) le_rfl

end FengWangKac.Boltzmann
