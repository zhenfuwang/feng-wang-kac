import FengWangKac.BoltzmannGreatCirclePeriodic
import FengWangKac.BoltzmannFisherSphere
import FengWangKac.BoltzmannAppendixColumns

/-! # Restriction of the square root density to a rotating frame -/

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

def orbit (U : Frame) (t : ℝ) := frameMap U (Boltzmann.circle t)

theorem orbit_continuous : Continuous (Function.uncurry orbit) :=
  frame_apply_continuous.comp (continuous_fst.prodMk (circle_continuous.comp continuous_snd))

theorem orbit_time (U : Frame) : Continuous (orbit U) :=
  (frameMap U).continuous.comp circle_continuous

theorem orbit_derivative (U : Frame) (t : ℝ) : HasDerivAt (orbit U) (orbit U (t+π/2)) t :=
  (frameMap U).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (circle_derivative t)

theorem orbit_neg (U : Frame) (t : ℝ) : orbit U (t+π) = -orbit U t := by
  simp [orbit,Boltzmann.circle,Real.cos_add_pi,Real.sin_add_pi,add_comm]

def root (g : Velocity → ℝ) (v : Velocity) := exp (g v / 2)

def speed (g : Velocity → ℝ) (v w : Velocity) := root g v * (⟪gradient g v,w⟫_ℝ / 2)

theorem root_derivative (hg : ContDiff ℝ 2 g) (U : Frame) (t : ℝ) :
    HasDerivAt (fun r => root g (orbit U r)) (speed g (orbit U t) (orbit U (t+π/2))) t := by
  have hi := ((hg.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t
    (orbit_derivative U t)).div_const 2
  rw [speed,Bernstein.gradient_inner]
  exact hi.exp

theorem gradient_cont (hg : ContDiff ℝ 2 g) : Continuous (gradient g) :=
  (InnerProductSpace.toDual ℝ Velocity).symm.continuous.comp
    (hg.continuous_fderiv (by norm_num))

theorem speed_cont (hg : ContDiff ℝ 2 g) : Continuous (Function.uncurry (speed g)) := by
  have hi := hg.continuous
  have hj := gradient_cont hg
  unfold Function.uncurry speed root
  fun_prop

theorem speed_time (hg : ContDiff ℝ 2 g) (U : Frame) :
    Continuous (fun t => speed g (orbit U t) (orbit U (t+π/2))) := by
  have h₁ : Continuous (fun t => orbit U (t+π/2)) := (orbit_time U).comp
    (show Continuous (fun t : ℝ => t+π/2) by fun_prop)
  have h₂ := (gradient_cont hg).comp (orbit_time U)
  have h₃ := hg.continuous.comp (orbit_time U)
  exact (h₃.div_const 2).rexp.mul ((h₂.inner (𝕜 := ℝ) h₁).div_const 2)

theorem root_period (he : ∀ v, g (-v) = g v) (U : Frame) :
    Function.Periodic (fun r => root g (orbit U r)) π := by
  intro r
  change root g (orbit U (r+π)) = root g (orbit U r)
  rw [orbit_neg,root,he,root]

theorem orbit_bound (hg : ContDiff ℝ 2 g) (he : ∀ v, g (-v) = g v) (U : Frame) (s : ℝ) :
    (∫ t in Ioc (0:ℝ) π, (root g (orbit U (t+s)) - root g (orbit U t))^2) ≤
      sin s^2 * ∫ t in Ioc (0:ℝ) π, speed g (orbit U t) (orbit U (t+π/2))^2 := by
  exact Fisher.GreatCircle.periodic_shift (H := fun t => root g (orbit U t))
    (J := fun t => speed g (orbit U t) (orbit U (t+π/2))) (root_period he U)
    (root_derivative hg U) (speed_time hg U) s

end Curvature

end FengWangKac.Boltzmann
