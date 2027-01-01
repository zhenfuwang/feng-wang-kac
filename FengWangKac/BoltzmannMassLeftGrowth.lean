import FengWangKac.BoltzmannMassTimeGlobal
import FengWangKac.BoltzmannAdaptiveAdvance
import FengWangKac.BoltzmannLeftPeakCubic

/-! # From bounds on coarser caps to a critical growth constant -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace MassTime
open RightPeak CapMass LocalMass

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
variable {P₂ : RightPeak.Powers γ ν₀ A}
variable {P₃ : ℕ → ℝ} {d₂ b₁ V W₁ E Q Y₁ K₂ L₀ L₁ : ℝ}
namespace Left
open LocalMass.Kato.InteriorTrace
open LocalMass.Kato.InteriorTrace.CriticalBand
variable {c₁ c₂ d₃ t₁ r₁ N₁ B₁ P₄ Y₂ : ℝ}

def scale (f : Velocity → ℝ) (P₂ : RightPeak.Powers γ ν₀ A) (K R : ℝ) :=
  MassTime.ceiling f * (K*R^P₂.p)^P₂.q * R^(-(A-ν₀))

theorem growth (hl : S.Limit φ u) (ht : 0 ≤ t) (hf : PositiveDensity (u t))
    (P₂ : RightPeak.Powers γ ν₀ A) (hr : 0 < r) (hK : 1 ≤ K)
    (hg : CapMass.Growth (u t) (2*r) K (2+P₂.p))
    (hs : r ≤ R) (hu : R ≤ 1) :
    Adaptive.Growth (u t) (2+(A-ν₀)) (scale f P₂ K R) R := by
  have hR := hr.trans_le hs
  have hk := one_pos.trans_le hK
  have hq := P₂.pos.trans P₂.high
  have hc : 1 ≤ MassTime.ceiling f :=
    le_trans (by norm_num : (1:ℝ) ≤ 1024) (le_max_left _ _)
  have hd := MassTime.index_gt P₂
  refine ⟨hl.density _ ht,?_,?_⟩
  · have h₀ : R^(A-ν₀) ≤ MassTime.ceiling f * (K*R^P₂.p)^P₂.q := by
      refine (Real.rpow_le_rpow_of_exponent_ge hR hu hd.le).trans ?_
      rw [Real.rpow_mul hR.le]
      exact (Real.rpow_le_rpow (by positivity) (le_mul_of_one_le_left (by positivity) hK)
        hq.le).trans (le_mul_of_one_le_left (by positivity) hc)
    rw [scale,Real.rpow_neg hR.le,← div_eq_mul_inv,one_le_div (by positivity)]
    exact h₀
  intro ρ hρ w
  have hρ' := hR.trans_le hρ
  have hc' := MassTime.ceiling_pos f
  refine (cap_to_ball hl ht hf P₂ hr hK hg hs hρ w).trans ?_
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    ((one_le_div hR).mpr hρ) hd.le) (by positivity)).trans_eq ?_
  rw [scale,Real.div_rpow hρ'.le hR.le,Real.rpow_add hρ',Real.rpow_two,Real.rpow_neg hR.le]
  ring

end Left
end MassTime
end FengWangKac.Boltzmann.Continuation.Viscosity
