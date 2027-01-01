import FengWangKac.BoltzmannMassLeftClosed

/-! # Divergence of mean concentration costs around each singular time -/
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
open LocalMass.Kato LocalMass.Kato.InteriorTrace
open LocalMass.Kato.InteriorTrace.CriticalBand
variable {c₁ c₂ d₃ t₁ r₁ N₁ B₁ P₄ Y₂ : ℝ}

theorem mean_diverges (h : ¬ Few u A b₁ s T)
    (hp : ∀ i, 0 ≤ P₃ i)
    (hB : ∀ i, Budget u A b₁ s T (radius (i+1)) (P₃ i)) :
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, P₃ i)/(n:ℝ)) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro M
  have hn : ¬ ∃ᶠ n in atTop, ∑ i ∈ Finset.range n, P₃ i ≤ max 1 M*n :=
    fun h' => h ⟨max 1 M,lt_max_of_lt_left one_pos,P₃,hp,hB,h'⟩
  rw [not_frequently] at hn
  filter_upwards [hn,eventually_gt_atTop 0] with n hn' hn₀
  have h₀ : (0:ℝ) < n := by exact_mod_cast hn₀
  exact (le_max_right (1:ℝ) M).trans ((le_div_iff₀ h₀).mpr (le_of_not_ge hn'))

theorem singular (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hs : 0 < s) (ht : s < T) (hb' : b₁ < 1)
    (ht' : t ∈ Icc s T) (hn : ¬ LocallyBounded u t)
    (hp : ∀ i, 0 ≤ P₃ i)
    (hB : ∀ i, Budget u (-γ-2) b₁ s T (radius (i+1)) (P₃ i)) :
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, P₃ i)/(n:ℝ)) atTop atTop := by
  apply mean_diverges _ hp hB
  exact fun h => hn ((Superlevel.regular_def (hs.trans_le ht'.1)).mp
    (h.closed hl hb hc hs ht hb' ht'))

end Left
end MassTime
end FengWangKac.Boltzmann.Continuation.Viscosity
