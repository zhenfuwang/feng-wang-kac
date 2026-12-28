import FengWangKac.BoltzmannAppendixRayDerivative

/-! # Uniform first and second translation families for the collision field -/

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

theorem moving_sample_cont : Continuous (fun z : (ℝ × Spin) × Velocity => node z.2 z.1.2) := by
  unfold node
  fun_prop

theorem scattering_smooth (hf : ContDiff ℝ 2 f) (θ : ℝ) :
    ContDiff ℝ 2 (scattering f θ) :=
  (rayProduct_smooth hf _ _).sub (rayProduct_smooth hf _ _)

theorem scattering_continuous (hf : Continuous f) :
    Continuous (Function.uncurry (inFrame (scattering f))) := by
  change Continuous (fun z : (ℝ × Spin) × Velocity => scattering f z.1.1 (node z.2 z.1.2))
  simp only [scattering,Pi.sub_apply,baseline,rayProduct]
  have hn := moving_sample_cont
  fun_prop

theorem scattering_direction_continuous (hf : ContDiff ℝ 2 f) (η : Velocity) :
    Continuous (Function.uncurry (inFrame fun θ => fixed (scattering f θ) η)) := by
  change Continuous (fun z : (ℝ × Spin) × Velocity =>
    fixed (scattering f z.1.1) η (node z.2 z.1.2))
  have hd (P Q : Projection) := (rayProduct_smooth hf P Q).differentiable (by norm_num)
  simp only [fixed,scattering,baseline,field_sub (hd _ _) (hd _ _),Pi.sub_apply,
    ContinuousLinearMap.sub_apply,rayProduct_first (hf.differentiable (by norm_num))]
  have hn := moving_sample_cont
  have hc := hf.continuous
  have hd' := hf.continuous_fderiv (by norm_num)
  fun_prop

theorem scattering_families (hf : Datum f C s L) (hb : b.Folded) :
    ∃ M, FieldFamily (angleMeasure b) (scattering f) M ∧
      ∀ η, ‖η‖ = 1 → FieldFamily (angleMeasure b) (fun θ => fixed (scattering f θ) η) M := by
  obtain ⟨L',hj⟩ := datum_jet hf
  have ha : ∀ᵐ θ ∂angleMeasure b, RayDecay (scattering f θ) (128*L'^2) :=
    (angleMeasure_range hb).mono fun _ hθ => scattering_decay hf.smooth hj hθ
  have hd := scattering_smooth hf.smooth
  exact ⟨_,family_of_decay (by positivity) (scattering_continuous hf.smooth.continuous) hd ha,
    fun η hη => family_of_fixed (by positivity) hη
      (scattering_direction_continuous hf.smooth η) hd ha⟩

theorem operator_mean (hf : Datum f C s L) (hb : b.Folded) (hc : b.Cutoff)
    (hγ : VerySoft γ) :
    Q (full b γ) f f = angleMean (angleMeasure b) γ (scattering f) :=
  funext fun v => (operator_average hf hb hc hγ v).2

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
