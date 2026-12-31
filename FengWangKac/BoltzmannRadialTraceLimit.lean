import FengWangKac.BoltzmannRadialTraceIntegrated

/-! # Comparison of collision laws and lower semicontinuity of large drops -/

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

theorem diss_le_meter (S : Scheme b γ f) (n : ℕ) (ht : 0 ≤ t) :
    Radial.diss b (exponent γ n) (S.path n t) ≤ meter S n t := by
  have hw : (full b (exponent γ n)).law ≤ (full (S.law n) (exponent γ n)).law := by
    refine withDensity_mono (ae_of_all _ fun x => ENNReal.ofReal_le_ofReal ?_)
    by_cases hx : speed x.1 = 0
    · simp [full,isotropic,hx]
    rw [full_eq hx,full_eq hx,S.adds n]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg (S.range n).1.le (S.extra.nonneg _))) (Real.rpow_nonneg (speed_nonneg _) _)
  obtain ⟨_,_,_,_,_,hu⟩ := S.slice n ht
  rw [meter,max_eq_right ht]
  exact integral_mono_measure hw (ae_of_all _ (Radial.cost_nn hu.density _))
    (Radial.cost_int hu (S.first_law n).folded (S.kinetic n))

theorem loss_lower (hl : S.Limit φ u) (ht : 0 ≤ t) (A ε R : ℝ) :
    lossIntegral b A ε R (u t) ≤
      liminf (fun n => lossIntegral b A ε R (S.path (φ n) t)) atTop := by
  let seq := fun n => S.path (φ n) t
  have hc := hl.pointwise t ht
  have hp : ∀ᵐ p ∂volume, Tendsto (fun n => product (seq n) (seq n) p) atTop
      (𝓝 (product (u t) (u t) p)) := by
    rw [Measure.volume_eq_prod]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hc,
      Measure.quasiMeasurePreserving_snd.ae hc] with p h₁ h₂
    exact h₁.mul h₂
  have hx : ∀ᵐ e ∂events, Tendsto (fun n => product (seq n) (seq n) (before e))
      atTop (𝓝 (product (u t) (u t) (before e))) := Measure.quasiMeasurePreserving_fst.ae hp
  unfold lossIntegral
  refine le_trans ?_ (lintegral_liminf_le (fun n =>
    (excess_meas (S.densities (φ n) ht).measurable A ε R).ennreal_ofReal))
  apply lintegral_mono_ae
  have hw : (full b (-2)).law ≪ events := withDensity_absolutelyContinuous _ _
  filter_upwards [hw.ae_le hx,hw.ae_le (reversal_preserving.quasiMeasurePreserving.ae hx)] with x h₁ h₂
  simp only [before_reverse] at h₂
  have hr : Tendsto (fun n => excess (seq n) A ε R x) atTop (𝓝 (excess (u t) A ε R x)) := by
    unfold excess
    by_cases hs : speed x.1 ≤ R
    · simp only [hs,if_true]
      exact (((h₁.sub h₂).sub (h₁.const_mul _)).max tendsto_const_nhds).const_mul _
    simp only [hs,if_false]
    exact tendsto_const_nhds
  exact (ENNReal.tendsto_ofReal hr).liminf_eq.ge

end RadialTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
