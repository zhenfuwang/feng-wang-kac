import FengWangKac.BoltzmannContinuationInterval
import FengWangKac.BoltzmannAppendixTrace

/-! # Global logarithmic solutions in the subcritical very soft regime -/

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

/-- The exponent of the lower Gaussian can be held fixed on all finite intervals. -/
def GlobalLog (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (A : ℝ) : Prop :=
  ∀ T ≥ 0, ∃ c C a L, LogSolution b γ u T c C a A L

theorem GlobalLog.regular (hu : GlobalLog b γ u A) : Regular b γ u := by
  intro T hT
  obtain ⟨c,C,a,L,h⟩ := hu T hT
  exact ⟨c,C,a,A,L,h⟩

theorem GlobalLog.unique (hu : GlobalLog b γ u A) (hb : b.Folded) (hγ : VerySoft γ)
    (hi : q 0 = u 0) (hq : ∀ T > 0, Interior b γ q T) : EqOn q u (Ici 0) := by
  intro t ht
  have ht' := mem_Ici.mp ht
  obtain ⟨_,_,_,_,h⟩ := hu (t+1) (by positivity)
  exact compare_regular (hq _ (by positivity)) h hb hγ hi ⟨ht',(lt_add_one _).le⟩

theorem glue (hb : b.Folded) (hγ : VerySoft γ)
    (h : ∀ T > 0, ∃ u c K s L', u 0 = f ∧ LogSolution b γ u T c K s A L') :
    ∃ u, u 0 = f ∧ GlobalLog b γ u A := by
  let S := fun t : ℝ => max t 0 + 1
  have hs (t) : 0 < S t := by unfold S; linarith [le_max_right t (0:ℝ)]
  have ht (t) : t ≤ S t := by unfold S; linarith [le_max_left t (0:ℝ)]
  choose u c K s L' he hu using fun t => h (S t) (hs t)
  refine ⟨fun t => u t t,he 0,?_⟩
  intro T hT
  have hq := restrict_solution (hu T) (show T ∈ Icc 0 (S T) from ⟨hT,ht T⟩)
  refine ⟨c T,K T,s T,L' T,solution_congr hq ?_⟩
  intro r hr
  exact regular_unique (restrict_solution hq hr) (restrict_solution (hu r) ⟨hr.1,ht r⟩)
    hb hγ ((he T).trans (he r).symm) (right_mem_Icc.mpr hr.1)

theorem global (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hs : -2 < γ + ν₀) :
    ∃ u, u 0 = f ∧ GlobalLog b γ u (L+1) :=
  glue hb.folded hγ fun _ hT => interval hf hb hγ hg hd hs hT

end Continuation

end FengWangKac.Boltzmann
