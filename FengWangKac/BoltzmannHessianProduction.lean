import FengWangKac.BoltzmannHessianPrice
import FengWangKac.BoltzmannHessianSlope
import FengWangKac.BoltzmannHSEhOrbit

/-! # Static bounds for logarithmic curvature and growth along a cutoff orbit -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Fisher.Hessian
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation
open Appendix.Regularized Appendix.Regularized.Transport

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
variable {p' q' : ℝ} {ξ ξ' ξ₀ ξ₁ ζ₀ η₀ η₁ : Velocity} {i j₀ : Fin 3}
variable {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate} {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {E : Axes} {h₀ : coeff} {G₀ : Hess} {ℓ₀ : Covector}

/-- A static first-variation bound. Only one supporting frame per velocity is
needed. Its linear evaluation admits an integrable majorant of integral at most d. -/
def Production (b : Angular) (γ p : ℝ) (f : Velocity → ℝ) (d : ℝ) : Prop :=
  ∃ w, Expected volume w d ∧ ∀ v, ∃ E h₀, Maximizer p (curvature f v) E h₀ ∧
    linear p E h₀ (fderiv ℝ (logDensity f) v) v (Q (full b γ) f f) ≤ w v

theorem production_contact (hp : 1 < p') (hp' : p' ≤ 2) (hu : Orbit b γ u T s)
    (ht : t ∈ Ioc 0 T) (hh : Production b γ p' (u t) d)
    (hj : HasDerivWithinAt H ε (Icc 0 T) t)
    (hm : IsMaxOn (fun r => total p' (u r) - H r) (Icc 0 T) t) : ε ≤ d := by
  obtain ⟨w,hw,hh⟩ := hh
  obtain ⟨m,hi,he⟩ := envelope hp hp' hu
  obtain ⟨C',L',hf⟩ := hu.rough
  have hg (r) (hr : r ∈ Icc (0:ℝ) T) :=
    charge_int (hf r hr).slice (show p' ∈ Icc (0:ℝ) 2 from ⟨by linarith,hp'⟩)
  refine contact ht hg hw hi (fun v => ?_) hj hm
  obtain ⟨E,h₀,hmax,hp₀⟩ := hh v
  have hwt (r) (hr : r ∈ Icc (0:ℝ) T) :
      Weight (u r) ((u r) 0 * exp (-L')) C' s (L'+1) :=
    ⟨(hf r hr).slice.bounds,hu.smooth hr⟩
  have ht' := Ioc_subset_Icc_self ht
  let ℓ := fderiv ℝ (logDensity (u t)) v
  refine ⟨fun r => linear p' E h₀ ℓ v (u r),
    fun r => linear p' E h₀ ℓ v (Q (full b γ) (u r) (u r)),?_,
    fun r hr => linear_le hp (hwt r hr) hmax.ortho hmax.nonneg _ _,
    fun r hr => derivative hu hr _ _ _ _ _,he t ht' v _ _ hmax,hp₀⟩
  have ha := linear_eq (hwt t ht') hmax
  rw [(hwt t ht').score] at ha
  exact ha

end Fisher.Hessian
end FengWangKac.Boltzmann
