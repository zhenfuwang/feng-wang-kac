import FengWangKac.BoltzmannAppendixRotationPaths

/-! # Differentiation under the compact Haar average -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
namespace Transport
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}
variable {V₁ V₂ V₃ X₀ : Velocity} {F₀ F₁ F₂ : Frame} {x₁ x₂ z₀ : Spin} {r₁ r₂ α₁ α₂ N : ℝ}
variable {a₁ a₂ b₁ b₂ : Velocity} {𝒜 𝒝 : Bilinear} {𝒢 ℋ : Covector}
variable {ζ ι D₀ D₁ D₂ G₀ G₁ G₂ A₀ A₁ A₂ : ℝ}

theorem frame_integrable {g : Frame → ℝ} (hg : Continuous g) : Integrable g uniformFrame := by
  simpa only [integrableOn_univ] using hg.continuousOn.integrableOn_compact (μ := uniformFrame)
    (isCompact_univ (X := Frame))

theorem compact_derivative {P Q : ℝ → Frame → ℝ} {S : Set ℝ} (ht : S ∈ 𝓝 t)
    (hp : ∀ s ∈ S, Continuous (P s))
    (hq : ContinuousOn (Function.uncurry Q) (S ×ˢ (univ : Set Frame)))
    (hd : ∀ s ∈ S, ∀ F, HasDerivAt (fun r => P r F) (Q s F) s) :
    HasDerivAt (fun r => ∫ F, P r F ∂uniformFrame) (∫ F, Q t F ∂uniformFrame) t := by
  obtain ⟨ε,hε,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ht
  have hk := (isCompact_closedBall t ε).prod (isCompact_univ (X := Frame))
  obtain ⟨K,hK⟩ := hk.exists_bound_of_continuousOn
    (hq.mono (prod_mono hsub (Subset.refl _)))
  have hm := mem_of_mem_nhds ht
  have hc : Continuous (Q t) := hq.comp_continuous (continuous_const.prodMk continuous_id)
    (fun _ => ⟨hm,mem_univ _⟩)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := P) (F' := Q) (μ := uniformFrame) (bound := fun _ => K) hε ?_
    (frame_integrable (hp _ hm)) hc.aestronglyMeasurable ?_ (integrable_const _) ?_).2
  · filter_upwards [ht] with r hr
    exact (hp _ hr).aestronglyMeasurable
  · exact ae_of_all _ fun F r hr => hK (r,F) ⟨Metric.ball_subset_closedBall hr,mem_univ _⟩
  exact ae_of_all _ fun F r hr => hd _ (hsub (Metric.ball_subset_closedBall hr)) F

@[fun_prop] theorem plane_continuous (i : Bool) : Continuous (plane i) := by
  cases i
  · exact normal_continuous
  exact side_continuous

theorem axisAt_continuous (i : Bool) :
    Continuous (fun z : ℝ × Frame => axisAt i z.2 z.1) := by
  unfold axisAt arc
  fun_prop

theorem tangentAt_continuous (i : Bool) :
    Continuous (fun z : ℝ × Frame => tangentAt i z.2 z.1) := by
  unfold tangentAt tangent
  fun_prop

theorem sideAt_continuous (i : Bool) :
    Continuous (fun z : ℝ × Frame => sideAt i z.2 z.1) := by
  cases i
  · exact side_continuous.comp continuous_snd
  exact tangentAt_continuous true

theorem sideRate_continuous (i : Bool) :
    Continuous (fun z : ℝ × Frame => sideRate i z.2 z.1) := by
  cases i
  · exact continuous_const
  exact (axisAt_continuous true).neg

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
