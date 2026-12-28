import FengWangKac.BoltzmannLongTruncation

/-! # Explicit relative entropy bound in terms of velocity L¹ distance and a cubic moment -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace LongTime
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}

def entropyCost (g : Velocity → ℝ) (B : ℝ) :=
  max 1 (2*(1+B) + ∫ v, (log (g v))^2*g v)

theorem entropyCost_pos (g : Velocity → ℝ) (B : ℝ) : 0 < entropyCost g B :=
  lt_max_of_lt_left zero_lt_one

theorem entropy_budget (hf : PositiveDensity f) (hg : PositiveDensity g)
    (hb : TwoGaussians f c C a A) (hu : TwoGaussians g d M l D)
    (he : (∫ v, log (g v) * f v) = ∫ v, log (g v) * g v)
    (hB : Expected volume (fun v => f v^3) B) (hδ : 0 ≤ δ) :
    2*δ*velocityEntropy f g ≤ velocityL1 f g + δ^2*entropyCost g B := by
  have hi : Expected volume f 1 := ⟨hf.integrable,hf.mass.le⟩
  have hj : Expected volume (fun v => (log (g v))^2*g v) (∫ v, (log (g v))^2*g v) :=
    ⟨log_int hg hu hg hu (by decide),le_rfl⟩
  have hl : Expected volume (fun v => |f v - g v|) (velocityL1 f g) :=
    ⟨(hf.integrable.sub hg.integrable).abs,le_rfl⟩
  have hx := hl.add (((((hi.add hB).scale zero_le_two).add hj).trans
    (le_max_right 1 _)).scale (sq_nonneg δ))
  rw [entropy_difference hf hg hb hu he,← integral_const_mul]
  have hc : Integrable (fun v => log (f v)*f v - log (g v)*g v) :=
    (log_cross hf hb hf hb).sub (log_cross hg hu hg hu)
  exact (integral_mono (hc.const_mul _) hx.integrable
    (fun v => entropy_scalar (hf.pos v) (hg.pos v) hδ)).trans hx.le

theorem entropy_by_distance (hf : PositiveDensity f) (hg : PositiveDensity g)
    (hb : TwoGaussians f c C a A) (hu : TwoGaussians g d M l D)
    (he : (∫ v, log (g v) * f v) = ∫ v, log (g v) * g v)
    (hB : Expected volume (fun v => f v^3) B) :
    velocityEntropy f g ≤ √(entropyCost g B * velocityL1 f g) := by
  have hk := entropyCost_pos g B
  rcases le_total (velocityEntropy f g) 0 with h | h
  · exact h.trans (sqrt_nonneg _)
  have hi := entropy_budget hf hg hb hu he hB (div_nonneg h hk.le)
  apply le_sqrt_of_sq_le
  field_simp at hi
  linarith only [hi]

end LongTime

end FengWangKac.Boltzmann
