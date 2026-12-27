import FengWangKac.BoltzmannPacketThreshold

/-! # Adding a holding probability to a bounded collision kernel -/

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
variable {U' V' a' b' c' d' : Configuration n}
variable {P₁ P₂ : Pair → ℝ} {A₁ A₂ : Set Pair} {T₁ T₂ : ℝ} {x₀ y₀ z₀ : Velocity}
open scoped ContDiff
variable {H₁ H₂ H₃ : Set Velocity} {A₃ A₄ : Set Pair}

namespace Uniformization
variable {Φ₀ : Pair → ℝ} {ρ₁ ρ₂ : Measure Pair} {m₁ : ℕ → Measure Velocity}
variable {curve curve' : ℝ → Measure Velocity} {ι : Type*} {weights : ι → ℝ} {laws : ι → Measure Velocity}

structure Clock (W : Rate) (L : ℝ) : Prop where
  positive : 0 < L
  bounded : W.pair.Bounded L
  slack : ∀ p, W.pair.frequency p ≤ L/2

def speedup (K : ℝ) := 2*(1+K)

theorem clock_of_bound (hw : W.pair.Bounded K) : Clock W (speedup K) := by
  have hp := hw.nonneg
  have he : 0 < speedup K := by unfold speedup; positivity
  exact ⟨he,⟨he.le,hw.integrable,fun p => (hw.bound p).trans (by unfold speedup; linarith)⟩,
    fun p => (hw.bound p).trans (by unfold speedup; linarith)⟩

def hold (W : Rate) (L : ℝ) (p : Pair) := L - W.pair.frequency p

def gain (W : Rate) (Φ : Pair → ℝ) (p : Pair) :=
  ∫ σ, W (p,σ) * Φ (outgoing p σ) ∂surface

def step (W : Rate) (L : ℝ) (Φ : Pair → ℝ) (p : Pair) :=
  L⁻¹*(hold W L p*Φ p + gain W Φ p)

theorem hold_meas (W : Rate) (L : ℝ) : Measurable (hold W L) :=
  measurable_const.sub W.pair.frequency_meas

theorem Clock.hold_lower (h : Clock W L) (p : Pair) : L/2 ≤ hold W L p := by
  unfold hold
  linarith only [h.slack p]

theorem Clock.hold_nonneg (h : Clock W L) (p : Pair) : 0 ≤ hold W L p :=
  (half_pos h.positive).le.trans (h.hold_lower p)

theorem hold_upper (W : Rate) (L : ℝ) (p : Pair) : hold W L p ≤ L :=
  sub_le_self _ (W.pair.frequency_nonneg p)

theorem Clock.hold_integrable (h : Clock W L) [IsFiniteMeasure π₀] :
    Integrable (hold W L) π₀ :=
  Integrable.of_bound (hold_meas W L).aestronglyMeasurable L (ae_of_all _ fun p => by
    rw [Real.norm_of_nonneg (h.hold_nonneg p)]; exact hold_upper _ _ _)

theorem gain_meas (W : Rate) (hm : Measurable Φ₀) : Measurable (gain W Φ₀) :=
  (W.measurable.mul (hm.comp continuous_outgoing.measurable)).stronglyMeasurable.integral_prod_right'.measurable

theorem step_meas (W : Rate) (L : ℝ) (hm : Measurable Φ₀) : Measurable (step W L Φ₀) :=
  measurable_const.mul (((hold_meas W L).mul hm).add (gain_meas W hm))

theorem Clock.gain_integrable (h : Clock W L) (hm : Measurable Φ₀)
    (hb : ∀ p, ‖Φ₀ p‖ ≤ B) (p : Pair) :
    Integrable (fun σ => W (p,σ)*Φ₀ (outgoing p σ)) surface := by
  have hi : Integrable (fun σ => W (p,σ)) surface := h.bounded.integrable p
  have hm' : Measurable (fun σ => Φ₀ (outgoing p σ)) :=
    (hm.comp continuous_outgoing.measurable).comp measurable_prodMk_left
  simpa only [mul_comm] using hi.bdd_mul hm'.aestronglyMeasurable ⟨B,fun _ => hb _⟩

end Uniformization

end FengWangKac.Boltzmann
