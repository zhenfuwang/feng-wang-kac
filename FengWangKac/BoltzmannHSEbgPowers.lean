import FengWangKac.BoltzmannHSEbgCoarse

/-! # Admissible exponents arbitrarily close to dimension three -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}


namespace Interior

structure Powers (ν₀ α δ : ℝ) : Prop where
  positive : 0 < ν₀
  below : ν₀ < 1/2
  slack : 0 < δ
  upper : α < 3
  weight : 2+ν₀ < α-δ*3
  inside : 0 < (α-δ*3)*(1-ν₀)+ν₀-2

theorem Powers.floor (h : Powers ν₀ α δ) : 0 < α-δ*3 := by
  linarith [h.weight,h.positive]

theorem Powers.good (h : Powers ν₀ α δ) : α ∈ Ioo (0:ℝ) 3 :=
  ⟨by linarith [h.floor,h.slack],h.upper⟩

theorem choose_powers (hv : 0 < ν₀) (hu : ν₀ < 1/2) (ha : α₀ < 3) :
    ∃ α > α₀, ∃ δ, Powers ν₀ α δ := by
  let δ := min ((3-α₀)/2) ((1-2*ν₀)/8)
  have hd : 0 < δ := lt_min (by linarith) (by linarith)
  have h₀ : δ ≤ (3-α₀)/2 := min_le_left _ _
  have h₁ : δ ≤ (1-2*ν₀)/8 := min_le_right _ _
  exact ⟨3-δ,by linarith,δ,hv,hu,hd,by linarith,by linarith,by nlinarith⟩

theorem regular_rim (hf : Regular f ν₀ (X+1) B P) (hX : 1 ≤ X)
    (hr : 0 < r) (hu : r ≤ 1) (hδ : 0 < δ) :
    Regular f ν₀ (rim X δ r) B P := by
  have hh := rim_high hr hX δ
  have he := rim_upper hr hu hδ X
  exact ⟨⟨hf.positive,hf.below,hh,(pow_le_pow_left₀ (by linarith : 0 ≤ 2+rim X δ r)
    (add_le_add_left he 2) 22).trans hf.factor,hf.time,hf.basic,hf.weight,hf.ball,hf.riesz⟩,
    hf.flat⟩

theorem floor_rim (hf : Floor f (X+1) κ₀) (hr : 0 < r) (hu : r ≤ 1) (hδ : 0 < δ) :
    Floor f (rim X δ r) κ₀ := by
  filter_upwards [hf] with v hv
  exact fun he => hv (by linarith [rim_upper hr hu hδ X])

end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
