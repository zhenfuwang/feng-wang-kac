import FengWangKac.BoltzmannMassScaleBudget

/-! # A lower limit of logarithmic truncation costs controls all intermediate times -/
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
namespace MorreyTest
open LogPeak
variable {c₁ c₂ d₃ t₁ r₁ N₁ B₁ P₄ Y₂ : ℝ}

def LogCost (s T A : ℝ) (Z : ℝ → ℝ) : Prop :=
  ∃ K > (0:ℝ), ∃ᶠ n in atTop, (∫ t in Ioc s T, trunc A Z n t) ≤ K*n

theorem few (hl : S.Limit φ u) (hs : 0 ≤ s)
    (ha : 0 < A) (hα : 0 < a) (hb : A < a*b₁)
    (hm : Measurable Z₁) (hz : ∀ t, 0 < Z₁ t)
    (hu : ∀ᵐ t ∂volume.restrict (Ioc s T), Concentration (u t) a C (Z₁ t))
    (h : LogCost s T A Z₁) : Left.Few u A b₁ s T := by
  let D₀ := max (LogPeak.size f) C
  have hD : LogPeak.size f ≤ D₀ := le_max_left _ _
  have hD' := (LogPeak.size_pos f).trans_le hD
  have h₀ : ∀ᵐ t ∂volume.restrict (Ioc s T), Concentration (u t) a D₀ (Z₁ t) := by
    filter_upwards [hu] with t ht R hR w
    have hr := hR.1
    have hz' := hz t
    exact (ht R hR w).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (sq_nonneg _))
  let F := D₀^b₁ * increasing A
  have hF : 0 < F := by unfold F increasing; positivity
  have hc := LogPeak.cost_pos (increasing_gt ha) (decreasing_mem hb).2
  obtain ⟨K,hK,hh⟩ := h
  refine ⟨_,mul_pos (mul_pos hF hc) hK,_,?_,MorreyTest.budget hl hs ha hα hb hD hm hz h₀,?_⟩
  · exact fun n => mul_nonneg hF.le (integral_nonneg (term_nn hz _ _ n))
  apply hh.mono
  intro n hn
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left ((integral_sum ha hb hm hz s T n).trans
    (mul_le_mul_of_nonneg_left hn hc.le)) hF.le).trans_eq ?_
  ring

theorem regular (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hs : 0 < s) (ht : s < T) (ha : -γ-2 < a)
    (hm : Measurable Z₁) (hz : ∀ t, 0 < Z₁ t)
    (hu : ∀ᵐ t ∂volume.restrict (Ioc s T), Concentration (u t) a C (Z₁ t))
    (h : LogCost s T (-γ-2) Z₁) :
    Icc s T ⊆ smoothTimes u := by
  have hA : 0 < -γ-2 := by linarith [hb.exponent.1]
  have ha' := hA.trans ha
  obtain ⟨b₁,hb₁,hb₂⟩ := exists_between ((div_lt_one ha').mpr ha)
  exact (few hl hs.le hA ha' ((div_lt_iff₀' ha').mp hb₁) hm hz hu h).closed hl hb hc hs ht hb₂

end MorreyTest
end MassTime
end FengWangKac.Boltzmann.Continuation.Viscosity
