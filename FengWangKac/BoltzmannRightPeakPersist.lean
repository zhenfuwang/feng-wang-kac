import FengWangKac.BoltzmannRightPeakTravel

/-! # Persistence on the natural time scale at the Hardy endpoint -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RightPeak

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Comparison
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {P₂ : Powers γ ν₀ A}

theorem radius_for (ha : 0 < A) (hH : 0 < H) (hd : 0 < d) :
    ∃ r₀ > (0:ℝ), ∀ r ∈ Ioo (0:ℝ) r₀, H*r^A < d := by
  refine ⟨(d/H)^(A⁻¹),by positivity,fun r hr => ?_⟩
  have hh := Real.rpow_lt_rpow hr.1.le hr.2 ha
  rw [Real.rpow_inv_rpow (by positivity) ha.ne'] at hh
  exact (lt_div_iff₀' hH).mp hh

/-- Uniformly on any bounded time interval and in the probe center,
mass lost in a fixed multiple of the intrinsic time is little-o of the
Hardy mass scale. No height hypothesis is required. -/
theorem persist (hl : S.Limit φ u) (hf : ∀ y ≥ 0, PositiveDensity (u y))
    (hb : PowerAngles b β ν₀ (π/2) l D) (P₂ : Powers γ ν₀ A)
    (hi : Action b γ u) (hT : 0 ≤ T) (hH : 0 < H) (hc : 0 < c) :
    ∃ r₀ > (0:ℝ), ∀ r ∈ Ioo (0:ℝ) r₀, ∀ s t : ℝ,
      0 ≤ s → s ≤ t → t ≤ T → t-s ≤ H*r^A → ∀ ξ : Velocity,
      Backward.average (u s) ξ r ≤ Backward.average (u t) ξ r + c*r^2 := by
  let F := escapeFactor b P₂.δ f
  have hp : 0 ≤ F := escapeFactor_nn _ _ _
  let ε := (c/2)/(H*F+1)
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε*H*F ≤ c/2 := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) he.le).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  obtain ⟨k,hk,h⟩ := trade he P₂.delta.1
    (show P₂.δ < A by linarith only [P₂.balance,P₂.theta_pos]) P₂.sub.le
  obtain ⟨d,hd,hb'⟩ := hi.short hT (show 0 < (c/2)/k by positivity)
  obtain ⟨r₀,hr₀,hr⟩ := radius_for P₂.pos hH hd
  refine ⟨r₀,hr₀,fun r hr' s t hs hst ht hτ ξ => ?_⟩
  have hw := hb' s t hs hst ht (hτ.trans_lt (hr r hr'))
  have hm := ((lt_div_iff₀' hk).mp hw).le
  have hu := (add_le_add hm he').trans_eq (add_halves c)
  exact (travel hl hf hb (show A = -2-γ by linarith only [P₂.kinetic]) P₂.delta.1 P₂.delta.2
    P₂.angle h he hk hi hs hst hτ hr'.1 ξ).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hu (sq_nonneg _)))

end RightPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
