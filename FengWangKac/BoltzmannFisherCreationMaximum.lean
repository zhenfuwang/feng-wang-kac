import FengWangKac.BoltzmannUniformCrossingWeights
import FengWangKac.BoltzmannUniformScoreInterpolation

/-! # Fisher dissipation at a maximum of time-weighted information -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace FisherCreation
open Fisher.LocalCap
open Viscosity
variable {I J W E U₀ H₀ D₀ R₀ t t₀ t₁ α₀ p₀ q₀ γ₃ Λ : ℝ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f} {i m₀ : ℕ}
variable {χ₀ s₀ C₀ A₀ γ₄ γ₅ d₁ e₁ N₀ N₁ V₀ L₀ M₀ I₀ G₀ J₀ : ℝ}
variable {m₁ m₂ m₃ j₀ j₁ : ℕ}
open Fisher
variable {c₀ a₀ C₁ A₁ C₂ A₂ I₁ I₂ E₀ E₁ χ₁ τ₁ T₁ α₁ p₁ ρ₁ δ₁ d₂ G₁ : ℝ}
variable {F : ℝ → ℝ}

theorem contact {F : ℝ → ℝ} (ht : 0 < t)
    (hm : ∀ s ∈ Icc 0 t, s^p*F s ≤ t^p*F t) :
    ∃ J : ℝ → ℝ, HasDerivAt J (p*F t/t) t ∧
      ∀ᶠ s in 𝓝[<] t, F s + J s ≤ F t + J t := by
  let J := fun s => -(t^p * F t)*s^(-p)
  have he : ∀ s > (0:ℝ), s^p * J s = -(t^p*F t) := by
    intro s hs
    unfold J
    rw [mul_left_comm,← Real.rpow_add hs,add_neg_cancel,Real.rpow_zero,mul_one]
  refine ⟨J,?_,?_⟩
  · have hh := ((hasDerivAt_id' t).rpow_const (p := -p) (Or.inl ht.ne')).const_mul (-(t^p*F t))
    have h₁ : t^p * t^(-p-1) = t⁻¹ := by
      rw [← Real.rpow_add ht,show p+(-p-1) = -1 by ring,Real.rpow_neg_one]
    convert hh using 1
    rw [div_eq_mul_inv,← h₁]
    ring
  filter_upwards [Ioo_mem_nhdsLT ht] with s hs
  have h₁ : F t + J t = 0 := by
    apply (mul_right_inj' (by positivity : t^p ≠ 0)).mp
    rw [mul_add,he t ht,mul_zero,add_neg_cancel]
  rw [h₁]
  apply nonpos_of_mul_nonpos_right _ (Real.rpow_pos_of_pos hs.1 p)
  rw [mul_add,he s hs.1,← sub_eq_add_neg]
  exact sub_nonpos.mpr (hm s ⟨hs.1.le,hs.2.le⟩)

theorem dissipation (hu : LogSolution b γ u T c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (ht : t ∈ Ioc 0 T)
    (hm : ∀ r ∈ Icc 0 t, r^p*information (u r) ≤ t^p*information (u t)) :
    t * Center.diss b γ (u t) ≤ 2*p*information (u t) := by
  obtain ⟨J,hj,hh⟩ := contact (F := fun s => information (u s)) ht.1 hm
  have he := Center.left_comparison hu hb hγ hg hd ht hj.hasDerivWithinAt hh
  linarith only [(le_div_iff₀ ht.1).mp (sub_nonneg.mp he)]

end FisherCreation
end FengWangKac.Boltzmann.Continuation.Partial
