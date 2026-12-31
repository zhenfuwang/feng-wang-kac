import FengWangKac.BoltzmannMorreyAbsorption
import FengWangKac.BoltzmannCriticalExtension

/-! # A small-mass criterion restricted to rapidly growing maxima -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}
variable {t ρ η κ μ₀ χ ζ τ₀ θ₀ θ₁ a₁ δ₀ δ₁ e₀ e₁ : ℝ}
namespace Morrey

/-- Below a common radius it suffices to test large maxima with large
relative growth. Both thresholds may depend on the finite horizon. -/
def Dispersed (b : Angular) (γ κ : ℝ) (f : Velocity → ℝ) (T ε : ℝ) : Prop :=
  ∃ s₀ N : ℝ, 0 < s₀ ∧
  ∀ ⦃τ c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
    τ ≤ T → u 0 = f → LogSolution b γ u τ c C a A L →
    ∀ t ∈ Icc 0 τ, ∀ v, (∀ w, u t w ≤ u t v) → N ≤ u t v →
      N*u t v ≤ softQ b γ (u t) v →
      ∀ s, 0 < s → s ≤ s₀ → mass v s (u t) ≤ ε/bracket v^6 * s^κ

theorem control (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hκ : 0 < κ) (he : γ + κ = -ν₀) (f : Velocity → ℝ) :
    ∃ ε, 0 < ε ∧ ∀ T, Dispersed b γ κ f T ε →
      ∃ m d, 0 < d ∧ Critical.Controlled b γ f T m d := by
  have hκ' : κ < 3 := by linarith [hb.exponent.1,hγ.1]
  obtain ⟨R,U,h⟩ := cuts (moment 2 f) (Fisher.cubicCap f)
  obtain ⟨d,ε,hd',hε,hp,hc⟩ := parameters hb.exponent.1 hb.lower_pos h.radius b γ κ
  refine ⟨ε,hε,fun T hh => ?_⟩
  obtain ⟨s₀,N,hs,hl⟩ := hh
  obtain ⟨m,hscale⟩ := scale hκ hκ' hd' hs h.radius
  let S := 2*(s₀/2)^γ*b.betaTwo
  have hb' := b.second_pos
  have hs' : 0 < S := by unfold S; positivity
  have hx : 0 < max N S + 1 := by linarith [le_max_right N S]
  refine ⟨max N m,max N S + 1,hx,?_⟩
  intro τ c C a A L u hT h0 hu t ht v hv hv'
  have hf := hu.slice t ht
  have hvp := hf.density.pos v
  have hu' := Fisher.Center.diss_nonneg b γ hf.density
  refine lt_of_le_of_lt (b := max N S * u t v) ?_
    (mul_lt_mul_of_pos_right (lt_of_lt_of_le (by linarith : max N S < max N S + 1)
      (le_mul_of_one_le_right hx.le (le_add_of_nonneg_right hu'))) hvp)
  rcases le_total (softQ b γ (u t) v) (N*u t v) with hq|hq
  · exact hq.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hvp.le)
  obtain ⟨hN,hm⟩ := max_le_iff.mp hv'
  obtain ⟨r,hr,ha,ht',he'⟩ := hscale _ _ (bracket_ge_one v) hvp hm
  have hk : Expected volume (Relaxation.weight 2 (u t)) (moment 2 f) := by
    rw [← h0]
    exact ⟨Relaxation.weight_int hf (by decide : 0 < 2),
      (energy_conserved hf hu.initial (LongTime.moments hu hb.folded hγ ht)).le⟩
  have hB := Fisher.regular_cubic hu hb hγ hg hd ht
  rw [h0] at hB
  have hh := peak h hγ hb hf hv hk hB hκ'.le he hε hp hc hs
    (hl hT h0 hu t ht v hv hN hq) hr ha ht' he'
  exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right N S) hvp.le)

end Morrey
end Continuation
end FengWangKac.Boltzmann
