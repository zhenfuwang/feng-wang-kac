import FengWangKac.BoltzmannAppendixTranslatedField

/-! # Fréchet differentiation under the joint frame and angle integral -/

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
variable {Φ Ψ Φ₁ Φ₂ : RayField} {y y₁ y₂ : RayPoint}
variable {P₁ P₂ P₃ P₄ : Projection} {d₁ d₂ : RayPoint}

def angleMean (ρ : Measure ℝ) (γ : ℝ) (P : ℝ → RayField) (v : Velocity) :=
  ∫ θ, rayAverage γ (P θ) v ∂ρ

def combined (ρ : Measure ℝ) (γ : ℝ) (P : ℝ → RayField) (v : Velocity) :=
  ∫ z, inFrame P z v ∂ρ.prod (spinLaw γ)

def velocityDerivative (P : ℝ → RayField) (v : Velocity) (z : ℝ × Spin) :=
  fderiv ℝ (inFrame P z) v

variable [IsFiniteMeasure ρ] {Φ₀ : ℝ → RayField}
namespace FieldFamily

theorem joint_int (h : FieldFamily ρ Φ₀ M) (hγ : VerySoft γ) (v : Velocity) :
    Integrable (fun z => inFrame Φ₀ z v) (ρ.prod (spinLaw γ)) := by
  have hm : Continuous (fun z => inFrame Φ₀ z v) :=
    h.joint.comp (continuous_id.prodMk continuous_const)
  refine (((reserve_int hγ v).comp_snd ρ).const_mul M).mono' hm.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h.bounds] with z hz
  rw [Real.norm_eq_abs]
  exact (hz v z.2).1.trans (mul_le_mul_of_nonneg_left (tail_reserve v z.2) h.nonneg)

theorem angle_int (h : FieldFamily ρ Φ₀ M) (hγ : VerySoft γ) (v : Velocity) :
    Integrable (fun θ => rayAverage γ (Φ₀ θ) v) ρ :=
  (h.joint_int hγ v).integral_prod_left

theorem combine (h : FieldFamily ρ Φ₀ M) (hγ : VerySoft γ) :
    combined ρ γ Φ₀ = angleMean ρ γ Φ₀ := by
  funext v
  rw [combined,integral_prod _ (h.joint_int hγ v)]
  rfl

theorem derivative (h : FieldFamily ρ Φ₀ M) (hγ : VerySoft γ) (v : Velocity) :
    Integrable (velocityDerivative Φ₀ v) (ρ.prod (spinLaw γ)) ∧
    HasFDerivAt (angleMean ρ γ Φ₀)
      (∫ z, velocityDerivative Φ₀ v z ∂ρ.prod (spinLaw γ)) v := by
  have hm := (param_derivative_measurable h.joint v).aestronglyMeasurable (μ := ρ.prod (spinLaw γ))
  have hi := ((reserve_int hγ v).comp_snd ρ).const_mul (M * 16)
  have hb : ∀ᵐ z ∂ρ.prod (spinLaw γ), ∀ w : Velocity, ‖w-v‖ ≤ 1 →
      ‖velocityDerivative Φ₀ w z‖ ≤ M*16*reserve v z.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h.bounds] with z hz
    intro w hw
    rw [mul_assoc]
    exact (translation_bound (h.regular z.1) z.2 w).trans
      ((hz w z.2).2.trans (mul_le_mul_of_nonneg_left (local_tail z.2 hw) h.nonneg))
  refine ⟨hi.mono' hm (hb.mono fun _ hz => hz v (by simp)),?_⟩
  rw [← h.combine hγ]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun w z => inFrame Φ₀ z w)
    (F' := velocityDerivative Φ₀) zero_lt_one
    (Eventually.of_forall fun w => (h.joint_int hγ w).1) (h.joint_int hγ v) hm ?_ hi ?_
  · filter_upwards [hb] with z hz w hw
    exact hz w (by rw [← dist_eq_norm];exact (Metric.mem_ball.mp hw).le)
  filter_upwards with z w _
  exact (field_translation (h.regular z.1) z.2 w).differentiableAt.hasFDerivAt

theorem direction (h : FieldFamily ρ Φ₀ M) (hγ : VerySoft γ) (v ξ : Velocity) :
    Integrable (fun θ => rayAverage γ (fixed (Φ₀ θ) ξ) v) ρ ∧
    fderiv ℝ (angleMean ρ γ Φ₀) v ξ = angleMean ρ γ (fun θ => fixed (Φ₀ θ) ξ) v := by
  obtain ⟨hi,he⟩ := h.derivative hγ v
  have hh : Integrable (fun z => velocityDerivative Φ₀ v z ξ) (ρ.prod (spinLaw γ)) :=
    (ContinuousLinearMap.apply ℝ ℝ ξ).integrable_comp hi
  have ha (z : ℝ × Spin) : velocityDerivative Φ₀ v z ξ =
      sample (fixed (Φ₀ z.1) ξ) v z.2 := translation_eval (h.regular z.1) _ _ _
  rw [he.fderiv,ContinuousLinearMap.integral_apply hi,integral_prod _ hh]
  simp_rw [ha] at hh ⊢
  exact ⟨hh.integral_prod_left,rfl⟩

end FieldFamily

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
