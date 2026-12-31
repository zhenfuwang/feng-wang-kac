import FengWangKac.BoltzmannStabilityNeighborhood
import FengWangKac.BoltzmannCriticalTheorem

/-! # Crossing the critical line on an arbitrary prescribed time interval -/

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

/-- The same datum works throughout a one-sided interval of kinetic
exponents. The width is chosen after the time horizon and tolerance. -/
theorem crossing (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ₁ : VerySoft γ₁) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ₁^2 ≤ 4*Λ) (hc : γ₁ + ν₀ = -2) :
    ∃ q, Conclusions b γ₁ f C a L q (particles hf.slice hb.folded hγ₁) ∧
      ∀ T > 0, ∀ ε > 0, ∃ d > 0, ∃ V > 0, -3 < γ₁-d ∧
        ∀ γ ∈ Icc (γ₁-d) γ₁, ∃ u c' K s M,
          u 0 = f ∧ LogSolution b γ u T c' K s (L+1) M ∧
          Classical b γ u T ∧ VerySoftRates b γ u T K s (L+1) ∧
          ∀ t ∈ Icc 0 T, velocityL1 (u t) (q t) ≤ ε ∧ ∀ v, u t v ≤ V := by
  obtain ⟨q,hq⟩ := critical hf hb hγ₁ hg hd hc
  refine ⟨q,hq,?_⟩
  intro T hT ε hε
  obtain ⟨c',K,s,A',M,ht⟩ := hq.solution.regular T hT.le
  obtain ⟨δ,hδ,V,hV,hh⟩ := neighborhood hb hγ₁ ht hT hf.amplitude hε
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhdsWithin_iff.mp hh
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min hr (show 0 < γ₁+3 by linarith [hγ₁.1]))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hd'
  have hl : -3 < γ₁-d := by linarith
  refine ⟨d,hd,V,hV,hl,?_⟩
  intro γ hγ
  have hm : γ ∈ Metric.ball γ₁ r ∩ Ioc (-3:ℝ) (-2) := by
    refine ⟨?_,hl.trans_le hγ.1,hγ.2.trans hγ₁.2⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hγ.2)]
    linarith only [hγ.1,h₁]
  have hi : velocityL1 f (q 0) ≤ δ := by simpa [hq.initial,velocityL1] using hδ.le
  exact hs hm hf le_rfl hi

end Stability
end Continuation
end FengWangKac.Boltzmann
