import FengWangKac.BoltzmannCriticalThreshold
import FengWangKac.BoltzmannCriticalTail

/-! # A continuation criterion at the critical Lebesgue exponent -/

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
namespace Critical

theorem peaks (h : Balance γ ν₀ ρ) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hh : Tight b γ f T (order γ) ρ) :
    ∃ m : ℝ, 0 < m ∧ PeakBound b γ f T m := by
  have ho := order_pos h.soft
  have hp : 0 < ρ := lt_trans zero_lt_one h.power
  obtain ⟨B,hB⟩ := hh.power ho.le h.power
  obtain ⟨R,U,hu⟩ := cuts (moment 2 f) (max (Fisher.cubicCap f) B)
  have he := mul_pos (bandCost_pos hb.lower_pos hu.angular ν₀) (damping_pos hu.radius)
  obtain ⟨d,hd',hd₀⟩ := choose_radius h.soft he b.betaTwo (∫ z, kernel γ ρ z)
  obtain ⟨L,hL,hl⟩ := hh (d^3 / 2^order γ) (by positivity)
  obtain ⟨m,hm,ha⟩ := choose_peak he hp h.angular U _ _ (8*L*(∫ z, localPower γ z)) hd₀
  refine ⟨m,hm,?_⟩
  intro τ c C a A L' u hT h0 hs t ht v hv hx
  obtain ⟨ha',ha₀⟩ := ha _ hx
  have hf := hs.slice t ht
  have hk : Expected volume (Relaxation.weight 2 (u t)) (moment 2 f) := by
    rw [← h0]
    exact ⟨Relaxation.weight_int hf (by decide : 0 < 2),
      (energy_conserved hf hs.initial (LongTime.moments hs hb.folded h.soft ht)).le⟩
  have hc := Fisher.regular_cubic hs hb h.soft hg hd ht
  rw [h0] at hc
  have hq := collision hp hu h.soft hb hf hv hk (hc.trans (le_max_left _ _))
    ((hB hT h0 hs t ht).trans (le_max_right _ _)) ha'
  have hV := bracket_pos v
  have hM := hf.density.pos v
  have hy := h.loss (radius_pos hd' hM hV γ ρ) ho.le hL.le
    hf.density hf.continuous hv (hl hT h0 hs t ht) v
  rw [h.compress hd' hM hV] at hy
  exact absorb hM (pow_pos hV 3) b.second_pos.le ha₀ hy hq

/-- Uniform integrability of the weighted critical power precludes
finite-time breakdown. The hypothesis quantifies over finite solutions. -/
theorem rates (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hs : γ + ν₀ ≤ -2)
    (hh : ∀ T > 0, Tight b γ f T (order γ) (3 / (3+γ+ν₀))) :
    ∃ u, Conclusions b γ f C a L u (particles hf.slice hb.folded hγ) := by
  have hi (T : ℝ) (hT : 0 < T) := peaks (balance hγ hb.exponent.1 hs) hb hg hd (hh T hT)
  have he (T : ℝ) (hT : 0 < T) := interval_of_peak hf hb hγ hT (hi T hT).choose_spec.2
  obtain ⟨u,h0,hu⟩ := glue hb.folded hγ he
  exact ⟨u,reference hu h0 hf hb hγ hg hd⟩

end Critical
end Continuation
end FengWangKac.Boltzmann
