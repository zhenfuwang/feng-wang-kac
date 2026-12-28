import FengWangKac.BoltzmannFisherTransfer

/-! # Identification of tested collision derivatives as integrable functions of velocity -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Fisher
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}

def action (φ : Velocity → Velocity) (ψ g : Velocity → ℝ) (v : Velocity) :=
  ψ v * g v + fderiv ℝ g v (φ v)

theorem operator_diff (hf : Datum f C a L) (hb : b.Folded) (hc : b.Cutoff) (hγ : VerySoft γ) :
    Differentiable ℝ (Q (full b γ) f f) := by
  letI := hc.angleFinite
  obtain ⟨_,h,_⟩ := scattering_families hf hb
  rw [operator_mean hf hb hc hγ]
  exact fun v => (h.derivative hγ v).2.differentiableAt

theorem Test.action (h : Test φ ψ K) (hf : Datum f C a L) (hb : b.Folded)
    (hc : b.Cutoff) (hγ : VerySoft γ) :
    Integrable (Fisher.action φ ψ (Q (full b γ) f f)) ∧
    (∫ v, Fisher.action φ ψ (Q (full b γ) f f) v) =
      ∫ x, testing γ f φ ψ x ∂(full b γ).law := by
  have hi := h.integrable hf hc hγ
  have hm := testing_measurable hf γ h.vector h.scalar
  have hg := (law_criterion _ _).mp hi
  have he : nested (full b γ) (testing γ f φ ψ) =ᵐ[volume]
      Fisher.action φ ψ (Q (full b γ) f f) := by
    filter_upwards [hg.prod_right_ae] with v hv
    have hu := (impact_integrable b γ v (section_measurable hm v)).mpr hv
    have hh := impact_integral b γ v (section_measurable hm v)
    rw [integral_prod_symm _ hu] at hh
    exact ((integral_prod _ hv).symm.trans hh.symm).trans (testing_angle hf hb hc hγ v φ ψ)
  exact ⟨(nested_int hi).congr he,(integral_congr_ae he.symm).trans (integral_nested hi)⟩

def linearization (f g : Velocity → ℝ) :=
  action (fun v => (2:ℝ) • logGradient f v) (fun v => -‖logGradient f v‖^2) g

theorem linearization_integral (hf : Datum f C a L) (hb : b.Folded) (hc : b.Cutoff)
    (hγ : VerySoft γ) :
    Integrable (linearization f (Q (full b γ) f f)) ∧
    (∫ v, linearization f (Q (full b γ) f f) v) = ∫ x, variation γ f x ∂(full b γ).law := by
  rw [variation_eq]
  exact (information_test hf).action hf hb hc hγ

end Fisher

end FengWangKac.Boltzmann
