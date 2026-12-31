import FengWangKac.BoltzmannRadialTraceLimit

/-! # An integrable radial envelope for each physical time slice -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RadialTrace
open Fisher RightPeak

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
variable {p₁' p₂' α₂ θ₂' θ₃ z'₀ z'₁ z'₂ J₀' a₂ a₃ u₁ u₂ F₀ F₂ F₃ G₀ G₂ G₃ h₂ h₃ : ℝ}
variable {U₀' : Frame} {S₀ : Shell} {x₁ : Event} {n₂ : ℕ}

theorem meter_transfer {X : ℕ → ℝ≥0∞} {Y : ℝ≥0∞} (a d : ℝ)
    (hl : Y ≤ liminf X atTop)
    (hm : ∀ᶠ n in atTop, X n ≤ ENNReal.ofReal a +
      ENNReal.ofReal d * ENNReal.ofReal (meter S (φ n) t)) :
    Y ≤ ENNReal.ofReal a + ENNReal.ofReal d * budget S φ t := by
  let g := fun y : ℝ≥0∞ => ENNReal.ofReal a + ENNReal.ofReal d*y
  have hc : Continuous g := continuous_const.add (ENNReal.continuous_const_mul
    ENNReal.ofReal_ne_top)
  have hg : Monotone g := fun _ _ h => add_le_add le_rfl (mul_le_mul_left' h _)
  have he : g (budget S φ t) = liminf (g ∘ fun n => ENNReal.ofReal (meter S (φ n) t)) atTop :=
    hg.map_liminf_of_continuousAt _ hc.continuousAt
  exact hl.trans ((liminf_le_liminf hm).trans_eq he.symm)

theorem loss_estimate (hl : S.Limit φ u) (ht : 0 ≤ t)
    (hb : PowerAngles b β ν₀ (π/2) l D) (ha : ν₀ < A)
    (he : 0 < ε) (hu : ε ≤ 1/4) (hn : 0 < n) (hR : 0 < R) :
    lossIntegral b A ε R (u t) ≤
      ENNReal.ofReal (errorPrice b A ε n * R^2 * (information f)^2) +
      ENNReal.ofReal (defectPrice A ε l D n * (2*R^(-γ))) * budget S φ t := by
  refine meter_transfer _ _ (loss_lower hl ht A ε R) ?_
  have hh : Tendsto (fun i => R^(-exponent γ (φ i))) atTop (𝓝 (R^(-γ))) :=
    (Real.continuousAt_const_rpow hR.ne').tendsto.comp
      (((exponent_limit γ).comp hl.strict.tendsto_atTop).neg)
  have hr : R^(-γ) < 2*R^(-γ) := by
    have : 0 < R^(-γ) := by positivity
    linarith
  filter_upwards [hh.eventually (gt_mem_nhds hr)] with i hi
  obtain ⟨_,_,_,_,_,hs⟩ := S.slice (φ i) ht
  refine (static_bound hs (S.kinetic (φ i)) (S.information (φ i) ht) hb ha he hu hn R).trans ?_
  exact add_le_add le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (le_of_lt hi) (defect_nn hb he _ _)))
    (ENNReal.ofReal_le_ofReal (diss_le_meter S _ ht)))

end RadialTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
