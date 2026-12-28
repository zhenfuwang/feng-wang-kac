import FengWangKac.BoltzmannContinuationBarrier
import FengWangKac.BoltzmannAppendixWindows
import FengWangKac.BoltzmannAppendixContinuation

/-! # Elimination of the stopping time for every finite horizon -/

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

theorem interval_of_peak (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hT : 0 < T) (hp : PeakBound b γ f T m) :
    ∃ u c K s L', u 0 = f ∧ LogSolution b γ u T c K s (L+1) L' := by
  let U := max C m
  let B := exp (growth b*T) * U + 1
  have hC : C ≤ U := le_max_left _ _
  have hU := hf.amplitude.le.trans hC
  have hm : m ≤ U := le_max_right _ _
  have hi (v) : f v ≤ U :=
    (hf.upper v).trans ((bell_cap hf.amplitude.le hf.decay.le v).trans hC)
  have hB : C < B := by
    have hh := le_mul_of_one_le_left hU (one_le_exp_iff.mpr (mul_pos (growth_pos b) hT).le)
    unfold B
    linarith only [hC,hh]
  obtain ⟨τ,ht,u,c,K,s,L',he,hu,hs⟩ := datum_stopped hf hb hγ hB hT
  have hh (v) : u τ v ≤ exp (growth b*T) * U := by
    refine (hp.barrier hb.folded hγ hu ht.2 he hU hm hi (right_mem_Icc.mpr hu.time) v).trans ?_
    exact mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (growth_pos b).le)) hU
  have hτ : τ = T := ht.2.eq_or_lt.resolve_right fun h =>
    no_contact (by unfold B; linarith : exp (growth b*T) * U < B) hh (hs h)
  subst τ
  exact ⟨u,c,K,s,L',he,hu⟩

theorem interval (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hs : -2 < γ + ν₀) (hT : 0 < T) :
    ∃ u c K s L', u 0 = f ∧ LogSolution b γ u T c K s (L+1) L' := by
  obtain ⟨m,_,hp⟩ := peaks hb hγ hg hd hs f T
  exact interval_of_peak hf hb hγ hT hp

end Continuation

end FengWangKac.Boltzmann
