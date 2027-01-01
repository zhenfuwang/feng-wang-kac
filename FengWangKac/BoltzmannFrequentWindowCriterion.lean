import FengWangKac.BoltzmannFrequentWindowCount

/-! # A sparse test of logarithmic density for slice regularity -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace FrequentWindow
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap
open Comparison hiding remainder
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial hiding frequency
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open BalanceTail
variable {z₃ E₀ W₁ N₀ G₁ P₃ P₄ : ℝ}
open CriticalTail
open HighTail (index index_mem)
variable {F₁ : ℝ → ℝ} {e W₂ D₂ a₃ X₁ H₃ ζ₀ : ℝ}
variable {J₀ J₁ H₄ H₅ M₀ ε₀ : ℝ}
open LossWindow CriticalWindow
variable {p₁ q₁ w₀ ε₁ ε₂ κ₀ η₀ η₁ : ℝ}
open MixedWindow
variable {X₀ X₂ Y₂ M₁ M₂ D₃ N₂ N₃ a₄ b₂ : ℝ} {b₃ : ℕ} {F₂ : ℕ → ℝ}
variable {g₂ : ℕ → ℕ} {m₂ : ℕ}

def Thin (u : ℝ → Velocity → ℝ) (T p₁ q₁ w₀ A K c D : ℝ) (m : ℕ) :=
  ∃ C > (0:ℝ), ∃ᶠ n : ℕ in atTop,
    2*m*(indices (fun j => good u T p₁ q₁ w₀ A C K c D (2^j)) n).card ≤ n

theorem thin (hl : S.Limit φ u) (ht : 0 < T) (hs : LocallyBounded u T)
    (ha : 0 < A) (hp : 0 < p₁) (hq : 0 ≤ q₁) (hk : 0 < K) (hc : 0 < c)
    (w₀ D : ℝ) (m₂ : ℕ) : Thin u T p₁ q₁ w₀ A K c D m₂ := by
  obtain ⟨U,hu,C,hC,hh⟩ := MixedWindow.regular hl ht hs ha hp hq w₀ hk hc
  refine ⟨C,hC,Eventually.frequently (bounded ?_)⟩
  have he := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  filter_upwards [he.eventually hh,he.eventually (eventually_ge_atTop (D/(T-U)))] with j hj hD
  have hb : 0 < (2:ℝ)^j := by positivity
  have h₀ : D/(2:ℝ)^j ≤ T-U := (div_le_iff₀ hb).mpr
    (((div_le_iff₀ (sub_pos.mpr hu.2)).mp hD).trans_eq (mul_comm _ _))
  have hi : MixedWindow.large u (T-D/(2:ℝ)^j) T p₁ q₁ w₀ A C K (2^j) ⊆
      MixedWindow.large u U T p₁ q₁ w₀ A C K (2^j) :=
    fun _ h => ⟨⟨lt_of_le_of_lt (by linarith only [h₀]) h.1.1,h.1.2⟩,h.2⟩
  exact not_lt_of_ge ((mul_le_mul_of_nonneg_left (measureReal_mono hi
    (measure_ne_top_of_subset inter_subset_left measure_Ioc_lt_top.ne)) hb.le).trans hj)

theorem criterion (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2)
    (hP : 0 < P) (he : P*(3+γ+ν₀) = 3)
    (hq₁ : 0 ≤ q₁) (hp : 2 ≤ p₁) (hscale : q₁*ν₀ = p₁*(3+γ+ν₀)-3) (hstop : q₁*index γ ≤ 1) :
    ∃ m₂ : ℕ, 0 < m₂ ∧ ∃ D₁ > (0:ℝ), ∃ c > (0:ℝ), ∃ K > (0:ℝ), ∀ T > (0:ℝ),
      Thin u T p₁ q₁ (MixedWindow.weight γ P q₁) (-γ-2) K c D₁ m₂ ↔ LocallyBounded u T := by
  obtain ⟨m₂,hm,D₁,hD,c,hc',k,hk,hh⟩ := common hl hb hc hP he
  have ha : 0 < -γ-2 := by linarith only [hc,hb.exponent.1]
  refine ⟨m₂,hm,D₁,hD,c,hc',_,hk q₁,fun T ht => ⟨?_,fun h => thin hl ht h ha
    (by linarith only [hp]) hq₁ (hk q₁) hc' _ _ _⟩⟩
  rintro ⟨C,hC,h⟩
  by_contra hs
  obtain ⟨g₂,hg,hf⟩ := hh T ht hs
  have hv := counting (P := fun j => good u T p₁ q₁ (MixedWindow.weight γ P q₁)
    (-γ-2) C (k q₁) c D₁ (2^j)) hm hg (hf p₁ q₁ hq₁ hp hscale hstop C hC)
  obtain ⟨n,h₁,h₂⟩ := (h.and_eventually hv).exists
  exact h₂.not_ge h₁

end FrequentWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
