import FengWangKac.BoltzmannCurvatureOrbit

/-! # Averaging over the base point of a great circle -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Curvature
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Appendix.Regularized Appendix.Regularized.Transport Higher

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}
variable {t ρ η κ μ₀ χ ζ τ₀ θ₀ θ₁ a₁ δ₀ δ₁ e₀ e₁ : ℝ}
variable {U₀ V₀ : Frame} {F₀ : Velocity → Velocity → ℝ} {d₁ d₂ : Direction} {i : Fin 3}

def mean (F : Velocity → Velocity → ℝ) (v w : Velocity) :=
  ∫ U, F (frameMap U v) (frameMap U w) ∂uniformFrame

def between (F : Velocity → Velocity → ℝ) (s : ℝ) (U : Frame) :=
  ∫ t in Ioc (0:ℝ) π, F (orbit U t) (orbit U (t+s))

theorem orbit_integrable (hF : Continuous (Function.uncurry F₀)) (s : ℝ) :
    Integrable (fun z : ℝ × Frame => F₀ (orbit z.2 z.1) (orbit z.2 (z.1+s)))
      ((volume.restrict (Ioc (0:ℝ) π)).prod uniformFrame) := by
  have hh : Continuous (fun z : ℝ × Frame => F₀ (orbit z.2 z.1) (orbit z.2 (z.1+s))) :=
    hF.comp ((orbit_continuous.comp (continuous_snd.prodMk continuous_fst)).prodMk
      (orbit_continuous.comp (continuous_snd.prodMk (continuous_fst.add continuous_const))))
  rw [Measure.restrict_prod_eq_prod_univ]
  exact (hh.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)).mono_set
    (prod_mono_left Ioc_subset_Icc_self)

theorem mean_constant (F : Velocity → Velocity → ℝ) (s t : ℝ) :
    (∫ U, F (orbit U t) (orbit U (t+s)) ∂uniformFrame) =
      mean F (pole : Velocity) (Boltzmann.circle s) := by
  rw [← circle_zero]
  exact frame_integral (by simp) (by simp)
    (by rw [circle_inner,circle_inner,show t-(t+s) = 0-s by ring]) F

theorem between_int (hF : Continuous (Function.uncurry F₀)) (s : ℝ) :
    Integrable (between F₀ s) uniformFrame :=
  (orbit_integrable hF s).integral_prod_right

theorem between_eq (hF : Continuous (Function.uncurry F₀)) (s : ℝ) :
    (∫ U, between F₀ s U ∂uniformFrame) = π * mean F₀ (pole : Velocity) (Boltzmann.circle s) := by
  have hi := orbit_integrable hF s
  have he := (integral_prod_symm _ hi).symm.trans (integral_prod _ hi)
  unfold between
  simp only [mean_constant,setIntegral_const,Real.volume_real_Ioc,sub_zero,smul_eq_mul,
    max_eq_left pi_pos.le] at he
  exact he

end Curvature

end FengWangKac.Boltzmann
