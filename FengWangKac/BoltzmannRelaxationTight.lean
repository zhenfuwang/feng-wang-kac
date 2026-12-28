import FengWangKac.BoltzmannRelaxationTests
import FengWangKac.KacDiagonalFatou

/-! # Passing a uniform third moment bound through a pointwise limit -/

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

structure Tight (seq : ℕ → Velocity → ℝ) (f : Velocity → ℝ) (C K : ℝ) : Prop where
  continuous : ∀ n, Continuous (seq n)
  nonneg : ∀ n v, 0 ≤ seq n v
  bounded : ∀ n v, |seq n v| ≤ C
  third : ∀ n, Expected volume (weight 3 (seq n)) K
  limit : ∀ v, Tendsto (fun n => seq n v) atTop (𝓝 (f v))

theorem Limit.tight (hl : Limit seq a f) (hs : Samples b γ seq g B M) (ha : 0 < a) :
    Tight (fun n => blur a (seq n)) f (thermalScale a) (8 * (moment 3 (thermal a 0) * M)) :=
  ⟨fun n => blur_continuous (hs.density n) ha,
    fun n v => ((blur_density (hs.density n) ha).pos v).le,
    fun n => blur_bound (hs.density n) ha,hs.blur_third ha,hl.pointwise⟩

theorem Tight.pos (h : Tight seq f C K) (v : Velocity) : 0 ≤ f v :=
  ge_of_tendsto' (h.limit v) (fun n => h.nonneg n v)

theorem Tight.bound (h : Tight seq f C K) (v : Velocity) : |f v| ≤ C :=
  le_of_tendsto' (h.limit v).abs (fun n => h.bounded n v)

theorem Tight.expected (h : Tight seq f C K) : Expected volume (weight 3 f) K := by
  have hp (n : ℕ) (v : Velocity) : 0 ≤ weight 3 (seq n) v :=
    mul_nonneg (pow_nonneg (bracket_pos _).le _) (h.nonneg n v)
  have hk := (integral_nonneg (hp 0)).trans (h.third 0).le
  have ht : liminf (fun n => ENNReal.ofReal (∫ v, weight 3 (seq n) v)) atTop ≤ ENNReal.ofReal K :=
    liminf_le_of_frequently_le (Eventually.frequently
      (Eventually.of_forall fun n => ENNReal.ofReal_le_ofReal (h.third n).le))
  obtain ⟨hi,he⟩ := KacDiagonal.fatou_limit (Y := weight 3 f)
    (fun n => (h.third n).integrable) (fun n => ae_of_all _ (hp n))
    (ae_of_all _ fun v => (h.limit v).const_mul _) (ht.trans_lt ENNReal.ofReal_lt_top)
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff hk).mp (he.trans ht)⟩

end Relaxation

end FengWangKac.Boltzmann
