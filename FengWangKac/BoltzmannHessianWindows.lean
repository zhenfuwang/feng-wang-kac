import FengWangKac.BoltzmannAppendixWindows
import FengWangKac.BoltzmannMorreyCriterion

/-! # Keeping the smooth cutoff orbits in the stopped construction -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Fisher.Hessian
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation
open Appendix.Regularized Appendix.Regularized.Transport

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
variable {p' q' : ℝ} {ξ ξ' ξ₀ ξ₁ ζ₀ η₀ η₁ : Velocity} {i j₀ : Fin 3}
variable {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate} {stops : ℕ → ℝ} {φ : ℕ → ℕ}

def SmoothWindows (b : Angular) (γ : ℝ) (f : Velocity → ℝ)
    (hν : 0 < ν₀) (T B s c C a A L : ℝ) : Prop :=
  ∃ ε₀ > 0, ∃ δ₀ ∈ Ioc (0:ℝ) (1/2), ∀ ε, ∀ he : ε ∈ Ioc 0 ε₀, ∀ δ ∈ Ioc 0 δ₀,
    ∃ (u : ℝ → Velocity → ℝ) (t : ℝ), t ≤ T ∧ u 0 = approximation f s δ ∧
      Orbit (tilted b (π/2) hν he.1) γ u t s ∧
      Window (full (tilted b (π/2) hν he.1) γ) u t c C a A L ∧
      (t < T → Reaches (u t) B)

theorem to_smooth (h : GaussianWindows b γ f T B s c C A)
    (hb : PowerAngles b β ν₀ (π/2) l D') (hf : Datum f C' a L) (hT : 0 ≤ T)
    (hs : s ∈ Ioc (0:ℝ) 1) (ha : s ≤ a)
    (hg : SlopePrinciple b γ hb.exponent.1 c C s A)
    (hh : BendPrinciple b γ hb.exponent.1 c C s A) :
    ∃ L', SmoothWindows b γ f hb.exponent.1 T B s c C s A L' := by
  obtain ⟨δ₀,hδ,hu⟩ := h
  obtain ⟨M,hm,h₁⟩ := hg
  have hk := (jetStart_pos hs.1 (initialCost L)).le.trans (slopeBudget_lower hs.1 hm hT _)
  obtain ⟨N,hn,h₂⟩ := hh _ hk
  refine ⟨Appendix.Regularized.jetCost c C s A (bendBudget s (initialCost L) T M N),1,zero_lt_one,
    δ₀,⟨hδ.1,hδ.2.trans (min_le_left _ _)⟩,fun ε he δ hd => ?_⟩
  have hc := hb.tilted_cutoff he.1
  have hfold := tilt_folded hb.folded hb.exponent.1 he.1 (π/2)
  have hdom : angleMeasure (tilted b (π/2) hb.exponent.1 he.1) ≤ angleMeasure b := by
    rw [tilted_angles]
    exact regularAngles_le hb.exponent.1 he.1 b (π/2)
  obtain ⟨u,t,hi,hw,hf'⟩ := hu _ hc hfold hdom _ hd
  have hj := initial_datum hf hs ha
    (show δ ∈ Icc (0:ℝ) (1/2) from ⟨hd.1.le,hd.2.trans (hδ.2.trans (min_le_left _ _))⟩)
  rw [← hi] at hj
  obtain ⟨C₀,L₀,hd₀⟩ := hw.orbit.rough
  exact ⟨u,t,hw.time.2,hi,hw.orbit,hw.orbit.uniform_window hfold hw.time.2 hj hf' hm hn
    (fun r hr => h₁ ε he.1 (u r) (hf' r hr) C₀ L₀ (hd₀ r hr))
    (fun r hr => h₂ ε he.1 (u r) (hf' r hr) C₀ L₀ (hd₀ r hr)),hw.reaches⟩

theorem smooth_windows (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hB : C < B) (hT : 0 < T) (hd : 0 < d) :
    ∃ s ∈ Ioc (0:ℝ) (min d (min 1 (a/2))), ∃ c > 0, ∃ K > 0, ∃ L',
      SmoothWindows b γ f hb.exponent.1 T B s c K s (L+1) L' := by
  obtain ⟨s,hs,c,hc,K,hK,hw⟩ := gaussian_windows b hγ hf hB hT hd
  have hh := le_min_iff.mp (le_min_iff.mp hs.2).2
  exact ⟨s,hs,c,hc,K,hK,to_smooth hw hb hf hT.le ⟨hs.1,hh.1⟩
    (hh.2.trans (half_le_self hf.decay.le)) (slope_principle hb hγ _ _ _ _)
    (bend_principle hb hγ _ _ _ _)⟩

end Fisher.Hessian
end FengWangKac.Boltzmann
