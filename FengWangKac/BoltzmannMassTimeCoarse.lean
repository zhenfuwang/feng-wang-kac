import FengWangKac.BoltzmannMassTimeExterior

/-! # Extending the cap inequality through one octave -/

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

theorem coarse (hf : Density f) (hr : 0 < r) (hK : 1 ≤ K)
    (hp : p₁ ∈ Ioo (0:ℝ) 1) (hg : Growth f (2*r) K (2+p₁))
    (hR : r ≤ R) : CapMass.peak f R ≤ 8*K*R^(2+p₁) := by
  have h := hr.trans_le hR
  have hk := one_pos.trans_le hK
  have hd : 0 ≤ 2+p₁ := by linarith [hp.1]
  have h₂ : CapMass.peak f (2*R) ≤ K*(2*R)^(2+p₁) := by
    rcases le_total (2*R) 1 with h'|h'
    · exact hg _ (by positivity) (by linarith) h'
    exact peak_le fun x => (le_abs_self _).trans
      ((sample_unit hf (probe_cap (by positivity)) x).trans
        (one_le_mul_of_one_le_of_one_le hK (Real.one_le_rpow h' hd)))
  have h₃ : (2:ℝ)^(2+p₁) ≤ 8 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by linarith [hp.2] : 2+p₁ ≤ 3)).trans ?_
    norm_num
  refine ((peak_mono hf h (by linarith : R ≤ 2*R)).trans h₂).trans ?_
  rw [Real.mul_rpow (by norm_num) h.le,← mul_assoc,mul_comm K]
  gcongr

theorem coarse_scaled (P₂ : RightPeak.Powers γ ν₀ A) (hf : Density f)
    (hr : 0 < r) (hK : 1 ≤ K) (hg : Growth f (2*r) K (2+P₂.p))
    (hs : r ≤ R) (hR : R ≤ ρ) :
    CapMass.peak f ρ ≤ 8*(K*R^P₂.p)*ρ^2*(ρ/R)^P₂.p := by
  have h := hr.trans_le hs
  have h' := h.trans_le hR
  refine (coarse hf hr hK ⟨P₂.ppos,P₂.psub⟩ hg (hs.trans hR)).trans_eq ?_
  rw [Real.rpow_add h',Real.rpow_two,Real.div_rpow h'.le h.le]
  field_simp

theorem coarse_base (P₂ : RightPeak.Powers γ ν₀ A) (hf : Density f)
    (hr : 0 < r) (hK : 1 ≤ K) (hg : Growth f (2*r) K (2+P₂.p))
    (hs : r ≤ R) : CapMass.peak f R ≤ 8*(K*R^P₂.p)*R^2 := by
  simpa [div_self (hr.trans_le hs).ne'] using coarse_scaled P₂ hf hr hK hg hs (le_refl R)

end MassTime
end FengWangKac.Boltzmann.Continuation.Viscosity
