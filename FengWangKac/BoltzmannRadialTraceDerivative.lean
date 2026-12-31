import FengWangKac.BoltzmannRadialTraceComparison

/-! # Quadratic control of the square root along a velocity circle -/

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

def path (S : Shell) (U : Frame) (t : ℝ) := atDirection S (rotate U (meridian t))

theorem path_cont (S : Shell) :
    Continuous (fun z : Frame × ℝ => path S z.1 z.2) := by
  change Continuous (fun z : Frame × ℝ =>
    assemble S.1 (spoke ((S.2:ℝ),z.1) z.2))
  have hh : Continuous (fun z : Frame × ℝ => spoke ((S.2:ℝ),z.1) z.2) :=
    spoke_continuous.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  unfold assemble
  exact (continuous_const.add (continuous_const.smul hh)).prodMk
    (continuous_const.sub (continuous_const.smul hh))

theorem path_deriv (hf : LogSlice f c C a A L) (S : Shell) (U : Frame)
    (hq : 0 ≤ q) (r : ℝ) :
    ∃ d, HasDerivAt (fun t => rootPair f (path S U t) * q) d r ∧
      ‖d‖ ≤ (S.2:ℝ) * q^2 + actionDensity f (path S U r) := by
  have hd := (amplitude_c1 hf).differentiable le_rfl
  let X : Spin := ((S.2:ℝ),U)
  have hk := (spoke_derivative X r).const_smul ((2:ℝ)⁻¹)
  have hv := (hd (path S U r).1).hasFDerivAt.comp_hasDerivAt r (hk.const_add S.1)
  have hw := (hd (path S U r).2).hasFDerivAt.comp_hasDerivAt r (hk.const_sub S.1)
  have he : speed (path S U r) = (S.2:ℝ) := speed_atDirection _ _
  have hy : ‖(2:ℝ)⁻¹ • spoke X (r+π/2)‖ ≤ speed (path S U r) := by
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹),
      spoke_norm,show X.1 = (S.2:ℝ) by rfl,abs_of_pos S.2.property]
    linarith only [show 0 < (S.2:ℝ) from S.2.property]
  refine ⟨_,(hv.mul hw).mul_const q,?_⟩
  rw [← he]
  exact root_bound hf _ _ _ hy q hq

theorem dual_square {H : ℝ} (h : 0 < H)
    (hh : ∀ q ≥ 0, |a| * q ≤ H*q^2+B) : a^2 ≤ 4*H*B := by
  have hv := hh (|a|/(2*H)) (by positivity)
  field_simp at hv
  nlinarith only [hv,sq_abs a]

end RadialTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
