import FengWangKac.BoltzmannCriticalTraceScales

/-! # A polynomial pressure threshold on the terminal slice -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CriticalTrace
open LocalMass LocalMass.Interior CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {π₁ : CapMass.Powers κ ν₀ j}
variable {P₃ : ℕ → ℝ} {d₂ b₁ V W₁ E Q Y₁ K₂ L₀ L₁ : ℝ}
open LocalMass.Kato

theorem adjust (hr : r₀ ∈ Ioc (0:ℝ) 1) (ha : 0 < α) (hB : 1 ≤ B)
    (n : ℕ) (j : ℝ) :
    ∃ d ∈ Ioc (0:ℝ) r₀, B ≤ d^(-α) ∧
      d^j/(2*2^n) = (r₀^j/(2*2^n))/B^(j/α) := by
  have hb := one_pos.trans_le hB
  have hp := hr.1
  refine ⟨r₀ * B^(-(α⁻¹)),⟨by positivity,mul_le_of_le_one_right hp.le
    (Real.rpow_le_one_of_one_le_of_nonpos hB (by simp [ha.le]))⟩,?_,?_⟩
  · rw [Real.mul_rpow hp.le (by positivity),← Real.rpow_mul hb.le,neg_mul_neg,
      inv_mul_cancel₀ ha.ne',Real.rpow_one]
    exact le_mul_of_one_le_left hb.le (by
      rw [Real.rpow_neg hp.le]
      exact (one_le_inv₀ (by positivity)).mpr (Real.rpow_le_one hp.le hr.2 ha.le))
  rw [Real.mul_rpow hp.le (by positivity),← Real.rpow_mul hb.le,
    show -(α⁻¹)*j = -(j/α) by ring,Real.rpow_neg hb.le]
  ring

theorem product (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (hT : 0 < T)
    (hj : κ < j) (hn : 0 < n)
    (hn' : j ≤ π₁.η*n) (hs : Slack π₁ α) :
    ∃ ε > (0:ℝ), ∀ a ∈ Ioc (0:ℝ) 1, ∀ B ≥ (1:ℝ),
      Budget (u T) a κ B → Light (u T) a κ (ε/B^(j/α)) n →
      LeftGrowth u T j := by
  obtain ⟨r₀,hr,h⟩ := scales hl hb he hk hT hj hn hn' hs
  have hp := hr.1
  refine ⟨r₀^j/(2*2^n),by positivity,fun a ha B hB hb' hh => ?_⟩
  obtain ⟨d,hd,h₁,h₂⟩ := adjust hr hs.pos hB n j
  exact h _ hd _ ha (fun x => (hb' x).trans h₁) (by rwa [h₂])

end CriticalTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
