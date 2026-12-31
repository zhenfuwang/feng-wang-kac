import FengWangKac.BoltzmannMorreyControl

/-! # Global continuation or concentration at rapidly growing maxima -/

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

/-- The constant in the small-mass hypothesis is independent of the
stopping time and the horizon. No global reference trajectory is assumed. -/
theorem rates (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hs : γ + ν₀ < -2) :
    ∃ ε, 0 < ε ∧ ((∀ T, 0 < T → Dispersed b γ (-(γ+ν₀)) f T ε) →
      ∃ u, Conclusions b γ f C a L u (particles hf.slice hb.folded hγ)) := by
  obtain ⟨ε,hε,he⟩ := control hb hγ hg hd (by linarith : 0 < -(γ+ν₀)) (by ring) f
  refine ⟨ε,hε,fun hh => ?_⟩
  have hi (T : ℝ) (hT : 0 < T) :
      ∃ u c K s L', u 0 = f ∧ LogSolution b γ u T c K s (L+1) L' := by
    obtain ⟨m,d,hp,hm⟩ := he T (hh T hT)
    exact hm.interval hf hb hγ hg hd hp hT
  obtain ⟨u,h0,hu⟩ := glue hb.folded hγ hi
  exact ⟨u,reference hu h0 hf hb hγ hg hd⟩

/-- If the global theorem fails, on a fixed finite horizon there must be
arbitrarily high, rapidly growing maxima accompanied by a critical mass
concentration at arbitrarily small scales. -/
theorem concentration (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hs : γ + ν₀ < -2)
    (hfail : ¬∃ u, Conclusions b γ f C a L u (particles hf.slice hb.folded hγ)) :
    ∃ ε T, 0 < ε ∧ 0 < T ∧ ∀ s₀ N : ℝ, 0 < s₀ →
      ∃ τ c C' a' A L' u, τ ≤ T ∧ u 0 = f ∧ LogSolution b γ u τ c C' a' A L' ∧
        ∃ t ∈ Icc 0 τ, ∃ v, (∀ w, u t w ≤ u t v) ∧ N ≤ u t v ∧
          N*u t v ≤ softQ b γ (u t) v ∧
          ∃ s, 0 < s ∧ s ≤ s₀ ∧ ε/bracket v^6 * s^(-(γ+ν₀)) < mass v s (u t) := by
  obtain ⟨ε,hε,he⟩ := rates hf hb hγ hg hd hs
  have hh := mt he hfail
  unfold Dispersed at hh
  push_neg at hh
  obtain ⟨T,hT,ht⟩ := hh
  exact ⟨ε,T,hε,hT,ht⟩

end Morrey
end Continuation
end FengWangKac.Boltzmann
