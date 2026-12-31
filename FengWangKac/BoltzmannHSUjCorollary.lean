import FengWangKac.BoltzmannHSUjTheorem
import FengWangKac.BoltzmannCriticalCorollary

/-! # A datum-dependent continuation interval past the critical line -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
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
namespace ISV

/-- For every admissible fixed folded angular law and datum, the full
classical conclusion extends past the critical line by some positive
amount. Exponents remain subject to the sphere criterion. -/
theorem across_critical (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D) :
    ∃ d > (0:ℝ), ∀ ⦃γ Λ : ℝ⦄ (hγ : VerySoft γ),
      Criterion (unfolded b) γ ν₀ Λ → -2-d ≤ γ + ν₀ →
      let Z := particles hf.slice hb.folded hγ
      ∃ u, Conclusions b γ f C a u Z ∧ Relaxes u (equilibriumDensity f) ∧
        UniformFloor u ∧ UniformChaos Z u := by
  let γ₁ := -2-ν₀
  have he : γ₁ + ν₀ = -2 := by unfold γ₁; ring
  by_cases hex : ∃ Λ, VerySoft γ₁ ∧ Fisher.SphereGap (unfolded b) Λ ∧ γ₁^2 < 4*Λ
  · obtain ⟨Λ,h₁,hg,hd⟩ := hex
    obtain ⟨q,_,M,_,hh⟩ := Continuation.Stability.global_crossing hf hb h₁ hg hd he
    obtain ⟨d,hd,_,hi⟩ := hh 1 one_pos
    refine ⟨d,hd,?_⟩
    intro γ Λ hγ hg' hc
    rcases le_total γ₁ γ with hl|hl
    · exact through_critical hf hb hγ hg' (by linarith only [he,hl])
    obtain ⟨_,u,hs,hu,_⟩ := hi γ ⟨by linarith only [hc,he],hl⟩
    exact ⟨u,⟨hu.initial,hs,hu.unique,hu.estimates,hu.fisher,hu.short⟩,
      hu.entropy,hu.lower,hu.chaos⟩
  refine ⟨1,one_pos,?_⟩
  intro γ Λ hγ hg _
  refine through_critical hf hb hγ hg ?_
  by_contra! hc
  have hl : γ < γ₁ := by linarith only [he,hc]
  have h₁ : VerySoft γ₁ := ⟨hγ.1.trans hl,by linarith only [hb.exponent.1,he]⟩
  apply hex
  refine ⟨Λ,h₁,hg.gap,lt_of_lt_of_le ?_ hg.square⟩
  nlinarith only [mul_neg_of_pos_of_neg (sub_pos.mpr hl)
    (by linarith only [h₁.2,hl] : γ₁+γ < 0)]

end ISV

end FengWangKac.Boltzmann
