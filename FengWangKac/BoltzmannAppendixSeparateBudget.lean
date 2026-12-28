import FengWangKac.BoltzmannAppendixFaintBudget

/-! # A single far-angle budget for the two relative-speed regimes -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
namespace Transport
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}
variable {V₁ V₂ V₃ X₀ : Velocity} {F₀ F₁ F₂ : Frame} {x₁ x₂ z₀ : Spin} {r₁ r₂ α₁ α₂ N : ℝ}
variable {a₁ a₂ b₁ b₂ : Velocity} {𝒜 𝒝 : Bilinear} {𝒢 ℋ : Covector}
variable {ζ ι D₀ D₁ D₂ G₀ G₁ G₂ A₀ A₁ A₂ : ℝ}

def smallPrice (c C s A ζ M N : ℝ) :=
  (1+heightCost c C s A+2*M+N) * (16 * (faintPrice C s * (ζ^2)⁻¹))

def separatePrice (c C s A ζ M : ℝ) :=
  principalCost c C s A (threshold c C s A) ζ M + M * (faintPrice C s * (ζ^2)⁻¹)

def farPrice (c C s A ζ M N : ℝ) :=
  max (separatePrice c C s A ζ M) (smallPrice c C s A ζ M N)

theorem farPrice_nonneg (hs : 0 < s) (hm : 0 ≤ M) (c C A ζ N : ℝ) :
    0 ≤ farPrice c C s A ζ M N := by
  refine le_max_of_le_left (add_nonneg (principalCost_nonneg _ _ _ _ _ _ _) ?_)
  have hp := faintPrice_pos hs C
  positivity

theorem Site.far_bound (h : Site v z₀ θ) (hw : Weight f c C s A)
    (hz : 0 < ζ) (hr : Far ζ θ v) (hm : 0 ≤ M) (hn : 0 ≤ N)
    (hsep : Separated v z₀ K (threshold c C s A) → Dominated f C s M v z₀ θ α)
    (hsmall : ¬ Separated v z₀ K (threshold c C s A) →
      FaintRegion f C s v z₀ θ ∧ α ≤ (1+heightCost c C s A+N) * smallMass C s v z₀) :
    α ≤ farPrice c C s A ζ M N * allowance v θ z₀ := by
  have ha := allowance_nonneg v θ z₀
  have hs := hw.bounds.decay
  have hx := hw.cost
  have hb (hf : FaintRegion f C s v z₀ θ)
      (hh : α ≤ (1+heightCost c C s A+2*M+N)*smallMass C s v z₀) :
      α ≤ farPrice c C s A ζ M N * allowance v θ z₀ := by
    refine hh.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) ha))
    rw [smallPrice,mul_assoc (1+heightCost c C s A+2*M+N)]
    exact mul_le_mul_of_nonneg_left (hf.mass hs hz hr) (by positivity)
  have hp := smallMass_pos C s v z₀
  by_cases hd : Separated v z₀ K (threshold c C s A)
  · have he := hsep hd
    rcases le_total (spanSize v z₀) (threshold c C s A * bracket v) with hw'|hw'
    · obtain ⟨H,h₀,h₁⟩ := he
      refine h₁.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) ha))
      rw [separatePrice,add_mul,mul_assoc M]
      refine add_le_add (h.principal hw hz hr hw' M h₀) (mul_le_mul_of_nonneg_left ?_ hm)
      exact (below_faint hw _).trans ((le_mul_of_one_le_right (faint_pos _ _ _).le
        (one_le_pow₀ (bracket_ge_one _) (n := 2))).trans (far_faint hs hz hr C z₀))
    have hf := h.outside hw hw'
    exact hb hf ((he.small h hw hf hm).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hn) hp.le))
  obtain ⟨hf,hf'⟩ := hsmall hd
  exact hb hf (hf'.trans (mul_le_mul_of_nonneg_right (by linarith only [hm]) hp.le))

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
