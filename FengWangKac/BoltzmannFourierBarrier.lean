import FengWangKac.BoltzmannNormComparison
import FengWangKac.BoltzmannGainComparison

/-! # Propagation of Fourier inequalities by comparison with an approximate solution -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open Sums
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}

theorem MeasureEquation.fourier_continuousOn (h : MeasureEquation b m) (hb : b.Cutoff)
    (ξ : Velocity) : ContinuousOn (fun t => fourier (m t) ξ) (Icc (0:ℝ) T) :=
  fun _ ht => (h.bobylev hb ht.1 ξ).continuousWithinAt.mono Icc_subset_Ici_self

/-- A frequency-dependent barrier and a residual in the Bobylev equation.
The reference profile need not itself be a characteristic function. -/
theorem MeasureEquation.fourier_barrier (h : MeasureEquation b m) (hb : b.Cutoff)
    (hT : 0 ≤ T) {G : ℝ → Velocity → ℂ} {P : ℝ → Velocity → ℝ}
    (hc : ∀ ξ, ContinuousOn (fun t => G t ξ) (Icc 0 T))
    (hp : ∀ ξ, ContinuousOn (fun t => P t ξ) (Icc 0 T))
    (hn : ∀ t ∈ Icc (0:ℝ) T, ∀ ξ, ‖G t ξ‖ ≤ 1 ∧ 0 ≤ P t ξ)
    (h0 : ∀ ξ, ‖fourier (m 0) ξ - G 0 ξ‖ ≤ P 0 ξ)
    (hd : ∀ t ∈ Ioo (0:ℝ) T, ∀ M, (∀ ξ, ‖fourier (m t) ξ - G t ξ‖ ≤ P t ξ + M) →
      ∀ ξ, ∃ (R : ℂ) (d : ℝ),
        HasDerivAt (fun s => G s ξ)
          (b.mass • (transformedGain b (G t) (G t) ξ - G t ξ) - R) t ∧
        HasDerivAt (fun s => P s ξ) d t ∧
        b.mass * ‖transformedGain b (fourier (m t)) (fourier (m t)) ξ -
          transformedGain b (G t) (G t) ξ‖ + ‖R‖ ≤ d + b.mass*P t ξ + 2*b.mass*M)
    (ξ : Velocity) : ‖fourier (m T) ξ - G T ξ‖ ≤ P T ξ := by
  refine norm_comparison (Z := fun t ξ => fourier (m t) ξ - G t ξ) (D := 2)
    hb.mass_pos.le hT (fun ξ => (h.fourier_continuousOn hb ξ).sub (hc ξ)) hp h0 ?_ ?_ ξ
  · intro t ht η
    haveI := h.prob t ht.1
    obtain ⟨hg,hp'⟩ := hn t ht η
    exact ⟨(norm_sub_le _ _).trans ((add_le_add (fourier_norm η) hg).trans_eq (by norm_num)),hp'⟩
  intro t ht M hm η
  obtain ⟨R,d,hg,hp',he⟩ := hd t ht M hm η
  let V := b.mass • (transformedGain b (fourier (m t)) (fourier (m t)) η -
    transformedGain b (G t) (G t) η) + R
  refine ⟨V,d,?_,hp',?_⟩
  · convert ((h.bobylev hb ht.1.le η).hasDerivAt (Ici_mem_nhds ht.1)).sub hg using 1
    simp only [V,smul_sub]
    abel
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg hb.mass_pos.le]
  exact he

end FengWangKac.Boltzmann
