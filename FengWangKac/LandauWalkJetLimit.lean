import FengWangKac.LandauWalkSpatialLimit

/-! # Smooth limiting slices and all their spatial derivatives -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Walk

variable {W : Field} {F G : Params → ℝ} {θ : Params}
variable {μ : Measure Velocity} {g₀ g₁ : Velocity → Velocity → ℝ}
variable {𝓜 : Model R}
variable {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ} {Z : Limit 𝓜 B T f}

namespace Limit

variable (Z : Limit 𝓜 B T f)

theorem controlled (φ : ℕ → ℕ) (s : ℕ → ℝ) :
    Controlled (fun n => (Z.p (φ n)).curve (s n)) where
  regular n := ((Z.p _).curve_data _).smooth
  bounds k _ := by
    obtain ⟨K,hK,hk⟩ := uniform_bounds 𝓜 Z.start k
    exact ⟨K,hK,Eventually.of_forall fun n I hi y _ =>
      hk (Z.p (φ n)) _ ((Z.p (φ n)).index_le (s n)) I hi y⟩

theorem words (ht : t ∈ Icc 0 T) (I : Word) (x : Velocity) :
    Tendsto (fun n => partialD I ((Z.p n).curve t) x) atTop (𝓝 (partialD I (Z.u t) x)) :=
  (Z.controlled id (fun _ => t)).word_limit (Z.value t ht) I x

theorem jets_moving {s : ℕ → ℝ} {y : ℕ → Velocity}
    (hφ : Tendsto φ atTop atTop) (ht : t ∈ Icc 0 T) (hs : ∀ n, s n ∈ Icc 0 T)
    (hs' : Tendsto s atTop (𝓝 t)) (hy : Tendsto y atTop (𝓝 x)) (I : Word) :
    Tendsto (fun n => partialD I ((Z.p (φ n)).curve (s n)) (y n)) atTop
      (𝓝 (partialD I (Z.u t) x)) :=
  (Z.controlled φ s).moving (fun _ => Z.moving hφ ht hs hs' tendsto_const_nhds) I hy

theorem regular (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ (Z.u t) :=
  (Z.controlled id (fun _ => t)).smooth_limit (Z.value t ht)

theorem data (ht : t ∈ Icc 0 T) : Data R B (Z.u t) :=
  ⟨Z.regular ht,Z.support ht,Z.range ht⟩

theorem bounds (k : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ t ∈ Icc 0 T, Bounds k (Z.u t) K := by
  obtain ⟨K,hK,hk⟩ := uniform_bounds 𝓜 Z.start k
  refine ⟨K,hK,?_⟩
  intro t ht I hi y
  exact le_of_tendsto (Z.words ht I y).abs (Eventually.of_forall fun n =>
    hk (Z.p n) _ ((Z.p n).index_le t) I hi y)

end Limit

end Walk

end Landau

end FengWangKac
