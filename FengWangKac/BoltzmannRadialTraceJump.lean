import FengWangKac.BoltzmannRadialTraceDerivative

/-! # Integrating the angular derivative along a subarc -/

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

open Fisher.Temporal TimeScore

theorem fundamental_square {X Y : ℝ → ℝ} (hc : Continuous Y) (hH : 0 < H)
    (ht : 0 < t) (hv : ∀ q ≥ 0, ∀ r, ∃ d, HasDerivAt (fun t => X t * q) d r ∧
      ‖d‖ ≤ H*q^2 + Y r) :
    (X 0-X t)^2 ≤ 4*(t*H)*(∫ r in Ioc (0:ℝ) t, Y r) := by
  rw [← neg_sub (X t),neg_sq]
  refine dual_square (mul_pos ht hH) fun q hq => ?_
  have hx := fundamental (P := fun r => H*q^2 + Y r) (continuous_const.add hc) (hv q hq) t
  rw [← sub_mul,abs_mul,abs_of_nonneg hq,uIoc_of_le ht.le,
    integral_add (integrable_const _) (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self),
    setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le ht.le,sub_zero] at hx
  exact hx.trans_eq (by ring)

theorem path_action (hf : LogSlice f c C a A L) (S : Shell) (U : Frame) :
    Continuous (fun r => actionDensity f (path S U r)) := by
  have hp := (path_cont S).comp (show Continuous (fun t : ℝ => (U,t)) by fun_prop)
  have hh := (action_continuous hf).comp hp
  exact hh

theorem jump_bound (hf : LogSlice f c C a A L) (S : Shell) (U : Frame) (ht : 0 < t) :
    (rootPair f (path S U 0) - rootPair f (path S U t))^2 ≤
      4*(t*(S.2:ℝ))*(∫ r in Ioc (0:ℝ) t, actionDensity f (path S U r)) := by
  exact fundamental_square (X := fun r => rootPair f (path S U r))
    (path_action hf S U) S.2.property ht (fun _ hq => path_deriv hf S U hq)

def shellRoot (f : Velocity → ℝ) (S : Shell) (e : Direction) :=
  √(product f f (atDirection S e))

def shellJump (f : Velocity → ℝ) (S : Shell) (p : Directions) :=
  (shellRoot f S p.1 - shellRoot f S p.2)^2

theorem root_eq (hf : PositiveDensity f) (S : Shell) (e : Direction) :
    shellRoot f S e = rootPair f (atDirection S e) := by
  unfold shellRoot rootPair amplitude product
  exact Real.sqrt_mul (hf.pos _).le _

theorem shell_jump (hf : LogSlice f c C a A L) (S : Shell) (U : Frame) (ht : 0 < t) :
    shellJump f S (scatterPair t U) ≤
      4*(t*(S.2:ℝ))*(∫ r in Ioc (0:ℝ) t, actionDensity f (path S U r)) := by
  have h₀ : meridian 0 = pole := Subtype.ext circle_zero
  have he := jump_bound hf S U ht
  simp only [path,h₀] at he
  simp only [shellJump,scatterPair,root_eq hf.density]
  exact he

end RadialTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
