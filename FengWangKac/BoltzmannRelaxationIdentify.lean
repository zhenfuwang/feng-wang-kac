import FengWangKac.BoltzmannRelaxationTesting

/-! # Uniqueness of the limiting collision equilibrium from the conserved tests -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Relaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}
variable {x₀ y₀ x₁ y₁ x₂ y₂ X₀ Y₀ G₁ K₂ a₀ b₀ d₀' δ₀ : ℝ} {i₁ j₁ : ℕ}
variable {seq : ℕ → Velocity → ℝ} {times : ℕ → ℝ}
variable {U₀ : Orthogonal} {κ : Velocity → ℝ} {φ₀ : ℕ → ℕ} {p₀ : Pair} {a₁ a₂ s₁ s₂ : ℝ}

theorem strict_gap (hx : 0 < x₀) (hy : 0 < y₀) (he : x₀ ≠ y₀) :
    0 < (log x₀-log y₀)*(x₀-y₀) := by
  rcases lt_or_gt_of_ne he with h | h
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr (log_lt_log hx h)) (sub_neg.mpr h)
  exact mul_pos (sub_pos.mpr (log_lt_log hy h)) (sub_pos.mpr h)

theorem identify (hc : Continuous f) (hd : Continuous g)
    (hf : ∀ v, 0 < f v) (hg : ∀ v, 0 < g v)
    (ht : ψ = logDensity f - logDensity g)
    (hi : Integrable (fun v => ψ v * f v)) (hj : Integrable (fun v => ψ v * g v))
    (he : (∫ v, ψ v * f v) = ∫ v, ψ v * g v) : f = g := by
  have hs : Continuous ψ := ht.symm ▸
    (hc.log (fun v => (hf v).ne')).sub (hd.log (fun v => (hg v).ne'))
  let H := fun v => ψ v * f v - ψ v * g v
  have hp (v) (h : f v ≠ g v) : 0 < H v := by
    rw [show H v = ψ v * (f v - g v) by unfold H; ring,ht]
    exact strict_gap (hf v) (hg v) h
  have hn : 0 ≤ H := by
    intro v
    by_cases h : f v = g v
    · simp [H,h]
    exact (hp v h).le
  funext v
  by_contra h
  have hh := integral_pos_of_integrable_nonneg_nonzero
    ((hs.mul hc).sub (hs.mul hd)) (hi.sub hj) hn (hp v h).ne'
  change 0 < ∫ v, ψ v * f v - ψ v * g v at hh
  rw [integral_sub hi hj,he,sub_self] at hh
  exact lt_irrefl _ hh

theorem Limit.unique (hl : Limit seq a f) (hs : Samples b γ seq g B M) (hg : Third g)
    (he : Equilibrium g) (ha : 0 < a) : f = blur a g := by
  have hq := (hg.convolution ha).1
  have ht := hl.tight hs ha
  have hc := blur_continuous hg.density ha
  obtain ⟨c,z,d,hp⟩ := comparison hl.continuous hl.positive hl.equilibrium hc
    hq.density.pos (blur_equilibrium hg.density he ha)
  have h := polynomial_test c z d
  exact identify hl.continuous hc hl.positive hq.density.pos hp.symm
    (test_int h ht.expected.integrable ht.measurable)
    (test_int h hq.integrable hc.aestronglyMeasurable) (hl.mean hs hg ha c z d)

end Relaxation

end FengWangKac.Boltzmann
