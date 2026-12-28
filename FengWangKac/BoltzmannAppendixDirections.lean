import FengWangKac.BoltzmannAppendixJetExterior

/-! # Unit tests for the operator norm and reconstruction of continuous derivatives -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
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

theorem operator_max {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Velocity →L[ℝ] E) : ∃ ξ : Velocity, ‖ξ‖ = 1 ∧ ‖g ξ‖ = ‖g‖ := by
  have hn : (Metric.sphere (0:Velocity) 1).Nonempty :=
    ⟨basis 0,by simp [norm_basis]⟩
  obtain ⟨ξ,hξ,hg⟩ := (isCompact_sphere (0:Velocity) 1).exists_isMaxOn hn
    g.continuous.norm.continuousOn
  rw [Metric.mem_sphere,dist_zero_right] at hξ
  refine ⟨ξ,hξ,le_antisymm ?_ (ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _) ?_)⟩
  · simpa only [hξ,mul_one] using g.le_opNorm ξ
  intro η hη
  exact hg (show η ∈ Metric.sphere (0:Velocity) 1 by simpa [Metric.mem_sphere] using hη)

theorem signed_max (g : Covector) : ∃ ξ : Velocity, ‖ξ‖ = 1 ∧ g ξ = ‖g‖ := by
  obtain ⟨ξ,hξ,hg⟩ := operator_max g
  rw [Real.norm_eq_abs] at hg
  rcases le_total 0 (g ξ) with ha|ha
  · exact ⟨ξ,hξ,by rwa [abs_of_nonneg ha] at hg⟩
  exact ⟨-ξ,by rwa [norm_neg],by rw [map_neg,← abs_of_nonpos ha,hg]⟩

theorem bilinear_max (g : Bilinear) : ∃ ξ η : Velocity, ‖ξ‖ = 1 ∧ ‖η‖ = 1 ∧ g ξ η = ‖g‖ := by
  obtain ⟨ξ,hξ,hg⟩ := operator_max g
  obtain ⟨η,hη,hh⟩ := signed_max (g ξ)
  exact ⟨ξ,η,hξ,hη,hh.trans hg⟩

theorem coordinates {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Velocity →L[ℝ] E) :
    g = ∑ i : Fin 3, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (g (basis i)) := by
  refine ContinuousLinearMap.ext fun ξ => ?_
  have he : (∑ i, ξ i • basis i) = ξ := by
    ext j
    change (EuclideanSpace.proj (𝕜 := ℝ) j) (∑ i, ξ i • basis i) = ξ j
    rw [map_sum]
    change (∑ i, (ξ i • basis i) j) = ξ j
    simp [basis,EuclideanSpace.single_apply]
  rw [ContinuousLinearMap.sum_apply]
  simpa only [map_sum,map_smul] using (congrArg g he).symm

theorem continuousOn_coordinates {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] {g : X → Velocity →L[ℝ] E} {l : Set X}
    (hg : ∀ i : Fin 3, ContinuousOn (fun x => g x (basis i)) l) : ContinuousOn g l := by
  have he : g = fun x => ∑ i : Fin 3,
      (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (g x (basis i)) :=
    funext fun x => coordinates (g x)
  rw [he]
  refine continuousOn_finset_sum _ fun i _ => ?_
  exact (ContinuousLinearMap.smulRightL ℝ Velocity E
    (EuclideanSpace.proj (𝕜 := ℝ) i)).continuous.comp_continuousOn (hg i)

theorem second_eval (hc : ContDiff ℝ 2 f) (v ξ η : Velocity) :
    fderiv ℝ (fderiv ℝ f) v ξ η = D ξ (D η f) v := by
  have hd := (hc.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl v
  have he := ((ContinuousLinearMap.apply ℝ ℝ η).hasFDerivAt.comp v hd.hasFDerivAt).fderiv
  exact (congrArg (fun L : Covector => L ξ) he).symm

end Regularized
end Appendix

end FengWangKac.Boltzmann
