import FengWangKac.BoltzmannHSUkScheme
import FengWangKac.BoltzmannHSUjTheorem

/-! # Global critical solutions for the closure of a bounded initial class -/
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
namespace Late
open Critical
variable {γ₀ γ₁ γ₂ : ℝ}

variable {I N : ℝ}
theorem Cluster.interval_of_bound (hf : Cluster f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hT : 0 < T)
    (hp : ∃ M : ℝ, ∀ ⦃τ c K s R⦄ ⦃u : ℝ → Velocity → ℝ⦄, τ ≤ T → u 0 = f →
      LogSolution b γ u τ c K s (L+1) R → ∀ v, u τ v ≤ M) :
    ∃ u c K s R, u 0 = f ∧ LogSolution b γ u T c K s (L+1) R := by
  obtain ⟨M,hm⟩ := hp
  obtain ⟨τ,ht,u,c,K,s,R,hi,hu,hs⟩ := hf.stopped hb hγ
    ((le_max_left C M).trans_lt (lt_add_one _)) hT
  have hτ : τ = T := ht.2.eq_or_lt.resolve_right fun h =>
    no_contact ((le_max_right C M).trans_lt (lt_add_one _)) (hm ht.2 hi hu) (hs h)
  subst τ
  exact ⟨u,c,K,s,R,hi,hu⟩

theorem Cluster.through_critical (hf : Cluster f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc : -2 ≤ γ+ν₀) :
    ∃ u, u 0 = f ∧ GlobalLog b γ u (L+1) := by
  obtain ⟨_,hs⟩ := hf.slice
  refine glue hb.folded hγ (fun T hT => hf.interval_of_bound hb hγ hT ?_)
  have hcap (m : ℝ) (v : Velocity) : f v ≤ max C m :=
    (hs.bounds.upper_const v).trans (le_max_left _ _)
  rcases hc.eq_or_lt with h|h
  · obtain ⟨m,d,hp,hm⟩ := Critical.controlled hb hγ hg hd h.symm
      (Fisher.LocalCap.local_fisher hγ hb) f T
    have hU := hs.bounds.upper_pos.le.trans (le_max_left C m)
    exact ⟨_,fun _ _ _ _ _ _ ht hi hu =>
      hm.estimate hp hb hγ hg hd hu ht hi hU (le_max_right _ _) (hcap m)⟩
  obtain ⟨m,_,hp⟩ := peaks hb hγ hg hd h f T
  have hU := hs.bounds.upper_pos.le.trans (le_max_left C m)
  refine ⟨exp (growth b*T) * max C m,?_⟩
  intro τ c K s R u ht hi hu v
  refine (hp.barrier hb.folded hγ hu ht hi hU (le_max_right _ _) (hcap m)
    (right_mem_Icc.mpr hu.time) v).trans ?_
  exact mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht (growth_pos b).le)) hU

theorem Cluster.critical_reference (hf : Cluster f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc : γ+ν₀ = -2) :
    ∃ u, u 0 = f ∧ Regular b γ u ∧ Bounded u ∧ Relaxes u (equilibriumDensity (u 0)) := by
  obtain ⟨u,hi,hu⟩ := hf.through_critical hb hγ hg hd hc.ge
  obtain ⟨_,hs⟩ := hf.slice
  rw [← hi] at hs
  obtain ⟨_,he,_⟩ := Fisher.regular_uniform hu.regular hs hb hγ hg hd
  exact ⟨u,hi,hu.regular,
    bounded hu.regular he hb hγ hc (Critical.moderate_peak hb hγ hc) hg hd,he⟩

end Late
end Continuation
end FengWangKac.Boltzmann
