import FengWangKac.BoltzmannThermalTailBootstrap

/-! # Choosing constants before the datum in the strictly supercritical range -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail.ThermalTail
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

theorem range (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hp : 3 < P*(3+γ+ν₀)) (hq : P*(3+γ) < 3) :
    ∃ G₀, Range γ ν₀ P G₀ := by
  have h₀ : 0 < 3+γ+ν₀ := by linarith only [hγ.1,hb.exponent.1]
  have ht := (div_lt_iff₀ h₀).mpr hp
  have hP : 3 < P := (show 3 ≤ 3/(3+γ+ν₀) by
    rw [le_div_iff₀ h₀]
    linarith only [hc]).trans_lt ht
  obtain ⟨z,hz,hz'⟩ := exists_between ht
  refine ⟨P-z,hP,?_,sub_pos.mpr hz',?_⟩
  · unfold exponent index
    linarith only [hq]
  rw [sub_sub_cancel]
  exact (div_lt_iff₀ h₀).mp hz

/-- One even moment order suffices. All the remaining constants can depend on its
initial bound and the initial distribution bound, independently of Gaussian constants. -/
theorem choose (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hp : 3 < P*(3+γ+ν₀)) (hq : P*(3+γ) < 3) :
    ∃ n : ℕ, ∀ X ≥ (1:ℝ), ∀ N₀ : ℝ, ∃ R B K V₀, 1 ≤ V₀ ∧
      Guard b γ ν₀ l R B K P X V₀ N₀ n := by
  obtain ⟨G,h⟩ := range hγ hb hc hp hq
  obtain ⟨k,ε,n,ho⟩ := h.orders hγ hb.exponent.1
  obtain ⟨K,hk⟩ := prices γ P (Morrey.price γ+2) h.below
  refine ⟨n,fun X hX N₀ => ?_⟩
  obtain ⟨J,_,hj⟩ := Uniform.from_cubic hγ n (cube P X+1) N₀
  let B := N₀+J
  let R := max (4*(B+(cube P X+1))) 1
  have hr : 1 ≤ R := le_max_right _ _
  have hR := zero_lt_one.trans_le hr
  obtain ⟨W,hW⟩ := eventually_atTop.mp ((ho.eventually hγ hk.positive hR hb.lower_pos b B).and
    ((tendsto_rpow_atTop h.growth).eventually (eventually_ge_atTop X)))
  refine ⟨R,B,K,max W 1,le_max_right _ _,⟨h.high,hX,h.below,hk,?_⟩,
    ho.order,hR,(le_max_left _ _).trans (le_self_pow₀ hr (by decide)),?_⟩
  · intro M hM
    have hw := hW M ((le_max_left _ _).trans hM)
    exact hw.1 X ⟨hX,hw.2⟩
  intro T c C a A L q hu hn hc' t ht
  have he := (Uniform.moment_le hu.initial (by omega : 0 < 2*(n+6))
    (by omega : 2 ≤ 2*(n+6))).trans hn
  exact (hj hb.folded ⟨le_rfl,hγ.2⟩ hu he hc' _ ht).trans (add_le_add_right hn _)

end BalanceTail.ThermalTail
end FengWangKac.Boltzmann.Continuation.Viscosity
