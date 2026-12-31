import FengWangKac.BoltzmannHSUkCompact
import FengWangKac.BoltzmannCriticalCorollary

/-! # An interval of global continuation uniform over the initial class -/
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

/-- The width of the continuation interval depends only on the angular
law and the three constants of the initial class. -/
theorem uniform_crossing (hb : PowerAngles b β ν₀ (π/2) l D) (C a L : ℝ) :
    ∃ d > (0:ℝ), ∀ ⦃γ Λ : ℝ⦄ ⦃f : Velocity → ℝ⦄ (hf : Datum f C a L) (hγ : VerySoft γ),
      Criterion (unfolded b) γ ν₀ Λ → -2-d ≤ γ + ν₀ →
      let Z := particles hf.slice hb.folded hγ
      ∃ u, Conclusions b γ f C a u Z ∧ Relaxes u (equilibriumDensity f) ∧
        UniformFloor u ∧ UniformChaos Z u := by
  let γ₁ := -2-ν₀
  have he : γ₁ + ν₀ = -2 := by unfold γ₁; ring
  by_cases hex : ∃ Λ, VerySoft γ₁ ∧ Fisher.SphereGap (unfolded b) Λ ∧ γ₁^2 < 4*Λ
  · obtain ⟨Λ,h₁,hg,hd⟩ := hex
    obtain ⟨d,hd,_,_,hi⟩ := Continuation.Late.uniform_terminal hb h₁ hg hd.le he C a L
    refine ⟨d,hd,?_⟩
    intro γ Λ f hf hγ hg' hc
    rcases le_total γ₁ γ with hl|hl
    · exact through_critical hf hb hγ hg' (by linarith only [he,hl])
    have hm := hi hf hγ (by rw [abs_of_nonpos (sub_nonpos.mpr hl)]; linarith only [hc,he]) ⟨Λ,hg'.gap,hg'.square⟩
    obtain ⟨u,hs,hu,_⟩ := hm.global hf hb hγ hg'.gap hg'.square
    exact ⟨u,⟨hu.initial,hs,hu.unique,hu.estimates,hu.fisher,hu.short⟩,
      hu.entropy,hu.lower,hu.chaos⟩
  refine ⟨1,one_pos,?_⟩
  intro γ Λ f hf hγ hg _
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
