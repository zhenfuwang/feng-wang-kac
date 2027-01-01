import FengWangKac.BoltzmannWeakNeighborhoodPowers

/-! # Choosing the moment and tail threshold uniformly in the kinetic exponent -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail.Neighborhood
open ThermalTail
open HighTail (index index_mem)
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open Relaxation
variable {u₀ : ℝ → Velocity → ℝ} {a₃ C₃ a₄ B₀ B₁ M₀ M₁ T₂ L₂ U₁ χ₀ : ℝ}
variable {γ₁ γ₂ γ₃ C₄ a₅ B₄ L₄ A₄ H₃ H₄ e₃ D₂ d₃ τ₃ K₃ : ℝ}
variable {q₀ q₁ q₂ : ℝ → Velocity → ℝ}
open LongTime

theorem soften (h : BalanceTail.Dominates b ν₀ l R B K P X M n)
    (hr : 0 < R) (he : K₀ ≤ K) :
    BalanceTail.Dominates b ν₀ l R B K₀ P X M n := by
  obtain ⟨r,hr',U,hU,he₁,he₂,he₃,he₄⟩ := h
  refine ⟨r,hr',U,hU,he₁,he₂,he₃,lt_of_le_of_lt ?_ he₄⟩
  have hβ := b.second_pos
  have hu := zero_lt_one.trans_le hU
  unfold retention
  gcongr

theorem common (h₀ : VerySoft γ₀) (h₂ : VerySoft γ₂) (hle : γ₀ ≤ γ₂)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hc : γ₀+ν₀ < -2)
    (hp : 3 < P*(3+γ₀+ν₀)) (hq : P*(3+γ₂) < 3) :
    ∃ n : ℕ, ∀ X ≥ (1:ℝ), ∀ N₀ : ℝ, ∃ R B K V₀, 1 ≤ V₀ ∧
      ∀ γ ∈ Icc γ₀ γ₂, Guard b γ ν₀ l R B K P X V₀ N₀ n := by
  have hq₀ : P*(3+γ₀) < 3 := by
    have hh : 0 < P := pos_of_mul_pos_left (by linarith only [hp] : 0 < P*(3+γ₀+ν₀))
      (by linarith only [h₀.1,hb.exponent.1])
    exact (mul_le_mul_of_nonneg_left (by linarith only [hle]) hh.le).trans_lt hq
  obtain ⟨G,h⟩ := ThermalTail.range h₀ hb hc hp hq₀
  obtain ⟨k,ε,n,ho⟩ := h.orders h₀ hb.exponent.1
  have hP : 0 < P := by linarith only [h.high]
  have hh : 0 < exponent γ₂ P := by unfold exponent index; linarith only [hq]
  obtain ⟨K,hK,hk⟩ := prices_common h₀ h.high hh
  refine ⟨n,fun X hX N₀ => ?_⟩
  obtain ⟨J,_,hj⟩ := Uniform.from_cubic h₀ n (cube P X+1) N₀
  let B := N₀+J
  let R := max (4*(B+(cube P X+1))) 1
  have hr : 1 ≤ R := le_max_right _ _
  have hR := zero_lt_one.trans_le hr
  have hx := zero_lt_one.trans_le hX
  obtain ⟨W,hW⟩ := eventually_atTop.mp
    ((ho.eventually h₀ (mul_pos hK hx) hR hb.lower_pos b B).and
      ((tendsto_rpow_atTop h.growth).eventually (eventually_ge_atTop X)))
  refine ⟨R,B,K,max W 1,le_max_right _ _,fun γ he => ?_⟩
  have hγ : VerySoft γ := ⟨h₀.1.trans_le he.1,he.2.trans h₂.2⟩
  refine ⟨⟨h.high,hX,hh.trans_le (power_mono he.2 hP),hk γ he hγ,?_⟩,
    ho.order,hR,(le_max_left _ _).trans (le_self_pow₀ hr (by decide)),?_⟩
  · intro M hM
    have hw := hW M ((le_max_left _ _).trans hM)
    exact soften (hw.1 X ⟨hX,hw.2⟩) hR
      (rate_uniform h₀ hγ he.1 hP hK hX ((le_max_right _ _).trans hM))
  intro T c C a A L q hu hn hc' t ht
  have ht' := (Uniform.moment_le hu.initial (by omega : 0 < 2*(n+6))
    (by omega : 2 ≤ 2*(n+6))).trans hn
  exact (hj hb.folded ⟨he.1,hγ.2⟩ hu ht' hc' _ ht).trans (add_le_add_right hn _)

end BalanceTail.Neighborhood
end FengWangKac.Boltzmann.Continuation.Viscosity
