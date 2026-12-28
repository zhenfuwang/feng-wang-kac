import FengWangKac.LandauWalkEquation

/-! # Existence for the regularized nonlinear diffusion through first passage -/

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

/-- The coefficient can vanish on the entire exterior of the cutoff ball.
Spatial regularity of every order holds through both endpoints. -/
structure Flow (𝓜 : Model R) (B T : ℝ) (f : Velocity → ℝ) (u : ℝ → Velocity → ℝ)
    (τ : ℝ) : Prop where
  start : Start R B T f
  time : τ ∈ Ioc 0 T
  initial : u 0 = f
  data : ∀ t ∈ Icc 0 τ, Data R B (u t)
  joint : ∀ I : Word, ContinuousOn (fun z : ℝ × Velocity => partialD I (u z.1) z.2)
    (Icc 0 τ ×ˢ univ)
  bounds : ∀ k, ∃ K : ℝ, 0 < K ∧ ∀ t ∈ Icc 0 τ, Bounds k (u t) K
  integral : ∀ t ∈ Icc 0 τ, ∀ x, u t x = f x + ∫ r in (0:ℝ)..t, generator 𝓜 (u r) x
  equation : ∀ t ∈ Icc 0 τ, ∀ x,
    HasDerivWithinAt (fun r => u r x) (generator 𝓜 (u t) x) (Icc 0 τ) t
  hit : τ < T → ∃ x, ‖x‖ ≤ R ∧ u τ x = B

theorem Limit.flow (Z : Limit 𝓜 B T f) : Flow 𝓜 B T f Z.u Z.τ := by
  have hs : Icc 0 Z.τ ⊆ Icc 0 T := Icc_subset_Icc_right Z.time.2
  refine ⟨Z.start,⟨Z.positive,Z.time.2⟩,Z.initial,fun _ ht => Z.data (hs ht),
    fun I => (Z.joint I).mono (prod_mono hs Subset.rfl),?_,fun _ => Z.integral,?_,Z.hit⟩
  · intro k
    obtain ⟨K,hK,hk⟩ := Z.bounds k
    exact ⟨K,hK,fun t ht => hk t (hs ht)⟩
  intro t ht x
  have hc := (Z.generator_continuous x).mono hs
  have hi : IntervalIntegrable (fun r => generator 𝓜 (Z.u r) x) volume 0 t :=
    (hc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hm : StronglyMeasurableAtFilter (fun r => generator 𝓜 (Z.u r) x) (𝓝[Icc 0 Z.τ] t) :=
    ⟨Icc 0 Z.τ,self_mem_nhdsWithin,hc.aestronglyMeasurable measurableSet_Icc⟩
  letI : Fact (t ∈ Icc 0 Z.τ) := ⟨ht⟩
  have hd := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 Z.τ) hi hm (hc _ ht)
  exact (hd.const_add (f x)).congr (fun r hr => Z.integral hr x) (Z.integral ht x)

theorem existence (𝓜 : Model R) (h : Start R B T f) :
    ∃ τ u, Flow 𝓜 B T f u τ := by
  obtain ⟨Z⟩ := compactness 𝓜 h
  exact ⟨Z.τ,Z.u,Z.flow⟩

end Walk

end Landau

end FengWangKac
