import FengWangKac.BoltzmannPacketInformationReal
import FengWangKac.BoltzmannCollisionCongr

/-! # Changing the representative of a weak density in the gain coefficient -/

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

namespace Packets
open Matching
variable {j₀ k₀ : ℕ} {ε₀ δ₀ : ℝ}
open InformationTheory
variable {π₁ : ℕ → ℝ → Measure Velocity} {X : ∀ n, 2 ≤ n → ℝ → State n}
variable {U₁ U₂ : Set ℝ} {S₁ S₂ : Set Direction}
variable {μ₁ μ₂ μ₃ μ₄ : Measure Velocity} {G₁ G₂ : Pair → ℝ} {A₀ : ℝ}
variable {curve : ℝ → Measure Velocity}
open Uniformization
variable {k₁ k₂ k₃ D₁ D₂ D₃ Q₀ P₀ γ₀ A₅ A₆ L₅ L₆ M₅ M₆ : ℝ}
variable {π₀' : Measure Pair} {m₀ : ℝ → ℝ} {S₃ S₄ : Set Pair}
variable {F₁ F₂ : Pair → ℝ} {v₁ v₂ : Velocity} {P' : Set Velocity}
variable {d₁ d₂ d₃ Q₁ Q₂ : ℝ}

theorem gain_ae (W : Rate) (h : f =ᵐ[volume] g) :
    averagedGain W f =ᵐ[volume] averagedGain W g := by
  have hi : ∀ᵐ z ∂events, product f f z.1 = product g g z.1 :=
    Measure.quasiMeasurePreserving_fst.ae (product_ae h)
  have he := reversal_preserving.quasiMeasurePreserving.ae hi
  filter_upwards [Measure.ae_ae_of_ae_prod he] with p hp
  apply integral_congr_ae
  filter_upwards [hp] with σ hσ
  change product f f (reverse (p,σ)).1 = product g g (reverse (p,σ)).1 at hσ
  rw [reverse_left] at hσ
  exact congrArg (W (p,σ) * ·) hσ

theorem marginal_ae (W : Rate) (h : f =ᵐ[volume] g) :
    gainMarginal W f =ᵐ[volume] gainMarginal W g := by
  filter_upwards [Measure.ae_ae_of_ae_prod (gain_ae W h)] with v hv
  exact integral_congr_ae hv

theorem information_ae (W : Rate) (h : f =ᵐ[volume] g) (R : ℝ) :
    information W f R = information W g R := by
  have ha : ∀ᵐ p : Pair, gainMarginal W f p.1 = gainMarginal W g p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (marginal_ae W h)
  have hb : ∀ᵐ p : Pair, f p.2 = g p.2 := Measure.quasiMeasurePreserving_snd.ae h
  apply lintegral_congr_ae
  filter_upwards [ha,hb,gain_ae W h] with p h₁ h₂ h₃
  rw [informationIntegrand,informationIntegrand,h₁,h₂,h₃]

theorem BoundedDensityAt.representative (h : BoundedDensityAt f D) :
    ∃ g, PlainDensity g ∧ f =ᵐ[volume] g ∧ velocityLaw f = velocityLaw g := by
  let g := fun v => max (f v) 0
  have he : f =ᵐ[volume] g := h.nonneg.mono fun _ hv => (max_eq_left hv).symm
  exact ⟨g,⟨fun v => le_max_right _ _,h.integrable.congr he,
    (integral_congr_ae he.symm).trans h.mass⟩,he,
    withDensity_congr_ae (he.mono fun _ hx => congrArg ENNReal.ofReal hx)⟩

end Packets

end FengWangKac.Boltzmann
