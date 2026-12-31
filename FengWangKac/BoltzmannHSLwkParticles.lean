import FengWangKac.BoltzmannHSLwkInitial

/-! # Uniform Fisher estimates on the physical particle family -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {α β₀ : ℝ} {π₀ : Equiv.Perm (Fin n)}

open LongTime

variable {C₀ A₀ : ℝ} {f₀ : Velocity → ℝ}

/-- A direct bound on every particle-coordinate score, simultaneously in the
particle count and the time. -/
theorem particles_bound (hf : LogSlice f₀ c C₀ a A₀ L) (hb : First b) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap b Λ) (hd : γ^2 ≤ 4*Λ) (n : ℕ) (ht : 0 ≤ t) :
    ParticleFisherBound (particles hf hb.folded hγ n t) (√(Fisher.information f₀)) := by
  refine later hf hb hγ hg hd (sqrt_nonneg _) le_rfl ht ?_
  apply fisher_congr _ (tensor_bound hf n)
  symm
  by_cases hn : 2 ≤ n
  · simp only [particles,dif_pos hn]
    exact hf.datum.solution_zero hn hb.folded hγ.nonpos
  · simpa only [particles,dif_neg hn] using hf.datum.initial_ae n

theorem physical (hf : LogSlice f₀ c C₀ a A₀ L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) (n : ℕ) (ht : 0 ≤ t) :
    ParticleFisherBound (particles hf hb.folded hγ n t) (√(Fisher.information f₀)) :=
  particles_bound hf (first_of_power hb hν) hγ hg.fold hd n ht

theorem scores (hf : LogSlice f₀ c C₀ a A₀ L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) (hn : 2 ≤ n) (ht : 0 ≤ t) :
    ∃ B, HasWeakScore (particles hf hb.folded hγ n t) B ∧
      ∀ i, Integrable (fun V => ‖B V i‖^2 * particles hf hb.folded hγ n t V) ∧
        (∫ V, ‖B V i‖^2 * particles hf hb.folded hγ n t V) ≤ Fisher.information f₀ := by
  have h := physical hf hb hν hγ hg hd n ht
  simp only [particles,dif_pos hn] at h ⊢
  have hl := hf.datum.law hn hb.folded hγ.nonpos ht
  have hI : 0 ≤ Fisher.information f₀ := by
    rw [← Fisher.LocalCap.fisherAt_integral hf]
    exact integral_nonneg (Fisher.LocalCap.fisherAt_pos hf.density)
  simpa only [Real.sq_sqrt hI] using h.exists_weakScore (sqrt_nonneg _)
    hl.integrable (hl.bounds.mono fun _ hw => hw.1)

end ParticleFI
end FengWangKac.Boltzmann
