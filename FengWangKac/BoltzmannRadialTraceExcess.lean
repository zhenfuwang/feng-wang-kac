import FengWangKac.BoltzmannRadialTraceSum

/-! # Restricting the large product drop to a short relative velocity -/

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

def excess (f : Velocity → ℝ) (A ε R : ℝ) (x : Event) :=
  if speed x.1 ≤ R then arccos (cosine x.1 x.2)^A *
    Radial.excess ε (product f f (before x)) (product f f (after x)) else 0

theorem excess_nn (f : Velocity → ℝ) (A ε R : ℝ) (x : Event) : 0 ≤ excess f A ε R x := by
  unfold excess
  split
  · exact mul_nonneg (Real.rpow_nonneg (arccos_nonneg _) _) (le_max_right _ _)
  exact le_rfl

theorem excess_meas (hf : Measurable f) (A ε R : ℝ) :
    Measurable (excess f A ε R) := by
  have hp : Measurable (product f f) := (hf.comp measurable_fst).mul (hf.comp measurable_snd)
  have hx := hp.comp (measurable_fst : Measurable (fun x : Event => x.1))
  have hy := hp.comp (show Measurable after from continuous_outgoing.measurable)
  exact Measurable.ite (measurableSet_le (continuous_speed.measurable.comp measurable_fst)
    measurable_const) (((measurable_arccos.comp measurable_cosine).pow_const _).mul
      (((hx.sub hy).sub (hx.const_mul _)).max measurable_const)) measurable_const

theorem shellExcess_meas (hf : Measurable f) (S : Shell) (ε : ℝ) :
    Measurable (shellExcess ε f S) := by
  have hp : Measurable (product f f) := (hf.comp measurable_fst).mul (hf.comp measurable_snd)
  have hv : Measurable (value f S) := hp.comp (dir_cont S).measurable
  exact (((hv.comp measurable_fst).sub (hv.comp measurable_snd)).sub
    ((hv.comp measurable_fst).const_mul _)).max measurable_const

theorem shell_excess (hf : Measurable f) (S : Shell) (hb : b.Folded)
    (A ε : ℝ) (hs : (S.2:ℝ) ≤ R) :
    Fisher.circle b (sectionAt (excess f A ε R) S) =
    surface univ * (∫⁻ z, ENNReal.ofReal (shellExcess ε f S (edge 0 1 z)) ∂arcLaw b A) := by
  have hm : Measurable (sectionAt (excess f A ε R) S) :=
    (excess_meas hf _ _ _).comp
      (((dir_cont S).measurable.comp measurable_fst).prodMk measurable_snd)
  have hh : Measurable (fun z => ENNReal.ofReal (shellExcess ε f S (edge 0 1 z))) :=
    ((shellExcess_meas hf S ε).comp (edge_meas _ _)).ennreal_ofReal
  rw [circle_eq b hm,arc_integral _ _ hh]
  refine congrArg (surface univ * ·) (lintegral_congr_ae ?_)
  filter_upwards [angleMeasure_range hb] with θ hθ
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun U => ?_
  rw [edge_unit,← ENNReal.ofReal_mul (Real.rpow_nonneg hθ.1.le _)]
  simp only [sectionAt,eventOf,excess,speed_atDirection,hs,if_true,cosine,incoming_atDirection,
    before,after,outgoing_atDirection,shellExcess,value]
  rw [show ⟪(↑(scatterPair θ U).1 : Velocity),(↑(scatterPair θ U).2 : Velocity)⟫_ℝ =
    Real.cos θ from scatter_cosine _ _,Real.arccos_cos hθ.1.le (by linarith [hθ.2,Real.pi_pos])]

end RadialTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
