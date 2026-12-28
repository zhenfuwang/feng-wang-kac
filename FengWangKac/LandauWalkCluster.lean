import FengWangKac.LandauWalkExit
import FengWangKac.SharpSobolevTaylor

/-! # Identification of spatial derivative limits from local bounds -/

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

open InnerProductSpace

/-- Higher derivatives may have bounds only eventually, on each fixed ball. -/
structure Controlled (seq : ℕ → Velocity → ℝ) : Prop where
  regular : ∀ n, ContDiff ℝ ∞ (seq n)
  bounds : ∀ (k : ℕ) (x : Velocity), ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
    ∀ I : Word, I.length ≤ k → ∀ y ∈ closedBall x 1, |partialD I (seq n) y| ≤ K

theorem Controlled.tail (h : Controlled seq) (I : Word) :
    Controlled (fun n => partialD I (seq n)) where
  regular n := smooth (h.regular n) I
  bounds k x := by
    obtain ⟨K,hK,hk⟩ := h.bounds (k+I.length) x
    refine ⟨K,hK,?_⟩
    filter_upwards [hk] with n hn J hj y hy
    rw [← Ordered.derivative_append]
    exact hn _ (by simp;omega) _ hy

theorem Controlled.cluster (h : Controlled seq)
    (ht : ∀ y, Tendsto (fun n => seq n y) atTop (𝓝 (f y))) (x : Velocity)
    (hφ : Tendsto φ atTop atTop) :
    ∃ v, HasFDerivAt f (toDual ℝ Velocity v) x ∧ ∃ ι : ℕ → ℕ,
      Tendsto (fun n => gradient (seq (φ (ι n))) x) atTop (𝓝 v) := by
  obtain ⟨K,hK,hk⟩ := h.bounds 2 x
  have hm : ∀ᶠ n in atTop, gradient (seq (φ n)) x ∈ closedBall (0:Velocity) (3*K) := by
    filter_upwards [hφ.eventually hk] with n hn
    rw [mem_closedBall,dist_zero_right]
    refine OrderedInitial.coordinate_bound fun j => ?_
    rw [gradient_inner]
    exact hn [j] (by simp) x (mem_closedBall_self zero_le_one)
  obtain ⟨v,_,ι,hι,hv⟩ := (isCompact_closedBall _ _).tendsto_subseq' hm.frequently
  refine ⟨v,?_,ι,hv⟩
  apply Sharp.Sobolev.derivative_of_remainder (B := 9*K)
  intro y hy
  have he := hφ.comp hι.tendsto_atTop
  have hp := hv.inner (𝕜 := ℝ) (tendsto_const_nhds (x := y))
  refine le_of_tendsto ((((ht (x+y)).comp he).sub ((ht x).comp he)).sub hp).abs ?_
  filter_upwards [he.eventually hk] with n hn
  have hs := h.regular (φ (ι n))
  exact Sharp.Sobolev.remainder hs (fun z hz => OrderedInitial.hessian_bound
    ((smooth_gradient hs).differentiable (by simp)) z
      (fun i j => hn [i,j] (by simp) z hz)) hy

end Walk

end Landau

end FengWangKac
