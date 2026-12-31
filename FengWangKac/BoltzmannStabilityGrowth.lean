import FengWangKac.BoltzmannStabilityBarrier
import FengWangKac.BoltzmannStabilityLoss

/-! # Stability of the peak bound in a uniform L1 neighborhood -/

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
namespace Stability

variable {γ₀ γ₁ γ₂ : ℝ}

def rate (b : Angular) (γ₀ C : ℝ) := 2*b.betaTwo * base γ₀ C + 1

theorem rate_pos (b : Angular) (γ₀ : ℝ) (hc : 0 ≤ C) : 0 < rate b γ₀ C := by
  have ht := b.second_pos
  have hh := one_pos.trans_le (base_ge γ₀ hc)
  unfold rate
  positivity

theorem growth (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hγ₀ : VerySoft γ₀) (he : γ₀ ≤ γ)
    (hN : 0 < K) (hδ : 0 ≤ δ) (hs : Expected volume (surplus γ₀ K) δ)
    (hf : LogSlice f c C a A L) (hg : Integrable g)
    (hp : ∀ y, 0 ≤ g y) (hB : ∀ y, g y ≤ B)
    (hl : velocityL1 f g ≤ 1/K) (hm : ∀ y, f y ≤ f v) :
    softQ b γ f v < rate b γ₀ B * f v * (1+δ*f v) := by
  have hv := hf.density.pos v
  have h₁ := b.second_pos
  have h₂ := base_ge γ₀ ((hp 0).trans (hB 0))
  have ha := loss_bound hγ hγ₀ he hN hs hf.density hf.continuous hg hp hB hm hl v
  refine (Critical.peak_drift hγ hb hf hm).trans_lt
    ((mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 2*b.betaTwo*f v)).trans_lt ?_)
  have hj := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2*b.betaTwo*δ*(f v)^2 by positivity)
  unfold rate
  linarith only [hv,hj,mul_nonneg hδ (sq_nonneg (f v))]

/-- For a fixed horizon the tolerance is independent of the logarithmic
constants of the stopped solution and of the derivatives of the reference. -/
theorem peak_bound (hγ₀ : VerySoft γ₀) (hb : PowerAngles b β ν₀ (π/2) l D)
    (T : ℝ) (hB : 0 ≤ B) (hU : 0 < U) :
    ∃ ε > 0, ∀ ⦃γ c C a A L τ : ℝ⦄ ⦃u q : ℝ → Velocity → ℝ⦄,
      VerySoft γ → γ₀ ≤ γ → LogSolution b γ u τ c C a A L →
      τ ≤ T → (∀ v, u 0 v ≤ U) →
      (∀ t ∈ Icc 0 τ, Integrable (q t) ∧ (∀ v, 0 ≤ q t v) ∧
        (∀ v, q t v ≤ B) ∧ velocityL1 (u t) (q t) ≤ ε) →
      ∀ t ∈ Icc 0 τ, ∀ v, u t v ≤ 2*(exp (rate b γ₀ B*T)*U) := by
  let V := exp (rate b γ₀ B*T)*U
  have hV : 0 < V := by unfold V; positivity
  let d := 1/2 / V
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨N,hN,hs⟩ := small_surplus hγ₀ hd
  refine ⟨1/N,by positivity,?_⟩
  intro γ c C a A L τ u q hγ he hu hτ hi hc t ht v
  have hk := rate_pos b γ₀ hB
  refine undo hd.le ((hu.slice _ ht).density.pos v).le
    (le_of_eq (div_mul_cancel₀ _ hV.ne')) ?_
  refine (barrier hb.folded hγ hu hk.le hd.le ?_ hU.le hi ht v).trans
    (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht.2.trans hτ) hk.le)) hU.le)
  intro r hr w hm
  obtain ⟨hg,hp,hb',hl⟩ := hc r hr
  exact growth hb hγ hγ₀ he hN hd.le hs (hu.slice r hr) hg hp hb' hl hm

end Stability
end Continuation
end FengWangKac.Boltzmann
