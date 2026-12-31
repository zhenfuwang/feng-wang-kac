import FengWangKac.BoltzmannRightCostPotential
import FengWangKac.BoltzmannHSEbcSplit

/-! # Uniformly bounded slices satisfy the one-sided potential test -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RightCost
open MassTime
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
variable {F₂ : ℝ → ℝ} {z₂ β₁' σ₁' γ₃ : ℝ}

open LocalMass.Interior

theorem bounded_slice (hf : Viscosity.Density f) (hm : ∀ᵐ v ∂volume, f v ≤ M) (hM : 0 ≤ M)
    (hδ : δ ∈ Ioo (0:ℝ) 1) (x : Velocity) :
    Expected volume (weightedMass f x δ) (CapMass.budget (max 1 (π*4/3*M)) 3 (2+δ)) := by
  have hh := CapMass.of_bounded hf hm hM (le_refl 3)
  have hg : Growth f 0 (max 1 (π*4/3*M)) 3 :=
    fun r hr ha hu => (hh _ hr ha hu).trans (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (by positivity))
  have h₁ := hg.ball hf (le_max_left _ _) (by norm_num) x
  have hp : 0 < 2+δ := by linarith only [hδ.1]
  have hi := h₁.inside hf (by positivity) hp (by linarith only [hδ.2]) zero_lt_one
  have hx : (∫ v in Set.univ, f v) ≤ 1 := by simpa using hf.mass.le
  simpa only [Measure.restrict_univ,Real.one_rpow,mul_one,CapMass.budget] using
    split_integral hf hp zero_lt_one hi hx

theorem from_bounds (hl : S.Limit φ u) (hs : 0 ≤ s) (ht : s < T)
    (ha : A ∈ Ioo (0:ℝ) 1) (hM : 0 < M)
    (hh : ∀ t ∈ Ioc s T, ∀ᵐ v, u t v ≤ M) (ν₀ : ℝ) :
    Test u A ν₀ s := by
  obtain ⟨δ,hδ,hu⟩ := exists_between ha.2
  have hd := ha.1.trans hδ
  refine ⟨δ,⟨hd,hu.le⟩,0,le_rfl,by simpa using hδ,T,ht,T-s,sub_pos.mpr ht,
    CapMass.budget (max 1 (π*4/3*M)) 3 (2+δ),
    CapMass.budget_pos (le_max_left _ _) (by linarith),fun _ => 1,
    ⟨integrableOn_const measure_Ioc_lt_top.ne,fun _ => zero_le_one,?_⟩,?_⟩
  · intro d h
    rw [setIntegral_const,Real.volume_real_Ioc_of_le (le_add_of_nonneg_right h.1.le),
      add_sub_cancel_left,smul_eq_mul,mul_one,Real.rpow_zero,mul_one]
    exact h.2
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
  intro x
  rw [one_mul]
  exact bounded_slice (hl.density _ (hs.trans ht'.1.le)) (hh t ht') hM.le ⟨hd,hu⟩ x

end RightCost
end FengWangKac.Boltzmann.Continuation.Viscosity
