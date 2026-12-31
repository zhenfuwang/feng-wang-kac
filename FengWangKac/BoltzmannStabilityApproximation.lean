import FengWangKac.BoltzmannStabilityDistance
import FengWangKac.BoltzmannStabilityGrowth
import FengWangKac.BoltzmannContinuationInterval

/-! # Finite-horizon solvability by comparison with one regular reference solution -/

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

/-- A reference path with small equation residual gives an actual
solution up to the reference horizon. Only the initial amplitude and
distance are restricted for the new datum. -/
theorem of_residual (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ₀ : VerySoft γ₀) (hγ₁ : VerySoft γ₁)
    (hq : LogSolution b γ₁ q T c B a A L) (hT : 0 < T)
    (hU : 0 < U) (hε : 0 < ε) :
    ∃ δ > 0, ∀ ⦃γ C' a' L' : ℝ⦄ ⦃f : Velocity → ℝ⦄,
      VerySoft γ → γ₀ ≤ γ → Residual b γ γ₁ q T δ →
      Datum f C' a' L' → C' ≤ U → velocityL1 f (q 0) ≤ δ →
      ∃ u c' K s M, u 0 = f ∧ LogSolution b γ u T c' K s (L'+1) M ∧
        ∀ t ∈ Icc 0 T, velocityL1 (u t) (q t) ≤ ε ∧
          ∀ v, u t v ≤ 2*(exp (rate b γ₀ B*T)*U) := by
  obtain ⟨η,hη,hm⟩ := peak_bound hγ₀ hb T hq.initial.bounds.upper_pos.le hU
  have hp := regular_path hq hb.folded hγ₁
  obtain ⟨δ,hδ,hd⟩ := distance hp hb.folded hγ₁ hγ₀ (lt_min hε hη)
  refine ⟨δ,hδ,?_⟩
  intro γ C' a' L' f hγ he hr hf hC hi
  let V := 2*(exp (rate b γ₀ B*T)*U)
  have hV : U ≤ V := by
    have hu := le_mul_of_one_le_left hU.le
      (one_le_exp_iff.mpr (mul_pos (rate_pos b γ₀ hq.initial.bounds.upper_pos.le) hT).le)
    unfold V
    linarith only [hu,hU]
  obtain ⟨τ,ht,u,c',K,s,M,hu₀,hu,hs⟩ := datum_stopped hf hb hγ
    ((hC.trans hV).trans_lt (lt_add_one V)) hT
  have hh := hd hγ he hr (regular_path hu hb.folded hγ) ht.2 (by rwa [hu₀])
  have hi' (v) : u 0 v ≤ U := by
    rw [hu₀]
    exact (hf.upper v).trans ((bell_cap hf.amplitude.le hf.decay.le v).trans hC)
  have ha : ∀ t ∈ Icc 0 τ, ∀ v, u t v ≤ V := by
    refine hm (q := q) hγ he hu ht.2 hi' ?_
    intro t ht'
    have ht₀ : t ∈ Icc 0 T := ⟨ht'.1,ht'.2.trans ht.2⟩
    exact ⟨hp.integrable ht₀,hp.nonneg _ ht₀,(hq.slice _ ht₀).bounds.upper_const,
      (hh _ ht').trans (min_le_right _ _)⟩
  have hτ : τ = T := ht.2.eq_or_lt.resolve_right fun ht' =>
    no_contact (lt_add_one V) (ha τ (right_mem_Icc.mpr hu.time)) (hs ht')
  subst τ
  exact ⟨u,c',K,s,M,hu₀,hu,fun t ht => ⟨(hh t ht).trans (min_le_left _ _),ha t ht⟩⟩

end Stability
end Continuation
end FengWangKac.Boltzmann
